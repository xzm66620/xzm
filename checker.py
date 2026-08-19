#!/usr/bin/env python3
"""Checker for service mesh routing configuration verification."""
import sys
import yaml
from z3 import *
from model import create_model, header_var, match_condition, KNOWN_HEADERS


def _format_headers(model, hvars):
    """Extract a human-readable header dict from a Z3 model.

    Uses model_completion=True so that every variable gets a concrete
    value even if Z3 left it unassigned (meaning "don't care").
    """
    headers = {}
    for h in KNOWN_HEADERS:
        v = hvars[h]
        val = model.eval(v, model_completion=True)
        headers[h] = "true" if is_true(val) else "false"
    return headers


def _find_gap_counterexample(route, hvars):
    """Return the concrete headers that fall through all rules (route_gap)."""
    conds = [match_condition(rule, hvars) for rule in route['rules']]
    if len(conds) == 0:
        return {h: "any" for h in KNOWN_HEADERS}
    gap_exists = And([Not(c) for c in conds])
    gap_solver = Solver()
    gap_solver.add(gap_exists)
    if gap_solver.check() == sat:
        return _format_headers(gap_solver.model(), hvars)
    return None


def _find_isolation_counterexample(mesh, policy_entry, hvars):
    """Return concrete headers that route traffic to the forbidden service."""
    svc_ids = {s['name']: i for i, s in enumerate(mesh['services'])}
    to_service = policy_entry['deny']['to']

    route = None
    for r in mesh['routes']:
        if r['host'] == to_service:
            route = r
            break
    if route is None or len(route['rules']) == 0:
        return None

    rules = route['rules']
    dest_expr = IntVal(svc_ids[rules[-1]['destination']['service']])
    for rule in reversed(rules[:-1]):
        cond = match_condition(rule, hvars)
        d = svc_ids[rule['destination']['service']]
        dest_expr = If(cond, IntVal(d), dest_expr)

    vio_solver = Solver()
    vio_solver.add(dest_expr == svc_ids[to_service])
    if vio_solver.check() == sat:
        return _format_headers(vio_solver.model(), hvars)
    return None


def check_config(mesh_path, policy_path):
    """
    Check whether a service mesh routing config satisfies all constraints.

    Args:
        mesh_path:   path to mesh.yaml
        policy_path: path to policy.yaml

    Returns:
        (result, message)
        result:  'PASS' or 'FAIL'
        message: human-readable explanation.
                 On PASS: confirm which constraints were checked.
                 On FAIL: name the specific constraint(s) that are violated,
                          using solver.unsat_core() -- don't just say "invalid config".
    """
    with open(mesh_path, encoding='utf-8') as f:
        mesh = yaml.safe_load(f)
    with open(policy_path, encoding='utf-8') as f:
        policy = yaml.safe_load(f)

    solver = create_model(mesh, policy)

    if solver.check() == sat:
        return ('PASS',
                'PASS: All constraints satisfied.\n'
                '  - No route gaps (every request matches at least one rule)\n'
                '  - No shadowed rules (all rules are reachable)\n'
                '  - Isolation policies hold (no forbidden destination reachable)')

    # UNSAT: identify which constraints are violated via unsat_core
    core = solver.unsat_core()
    failed_names = [str(c) for c in core]

    hvars = {h: header_var(h) for h in KNOWN_HEADERS}

    lines = ['FAIL: Configuration verification failed.']
    lines.append(f'Violated constraints: {", ".join(failed_names)}')
    lines.append('')

    # Categorize and enrich each violation with details
    route_gaps = []
    shadowed_rules = []
    isolation_violations = []

    for c in core:
        name = str(c)

        if name.startswith('route_gap:'):
            host = name.split(':', 1)[1]
            route = None
            for r in mesh['routes']:
                if r['host'] == host:
                    route = r
                    break
            if route is not None:
                ce = _find_gap_counterexample(route, hvars)
                if ce:
                    lines.append(f'  [{name}] Route gap on host "{host}": '
                                 f'request with headers {ce} matches no rule '
                                 f'and would receive a 503.')
                else:
                    lines.append(f'  [{name}] Route gap on host "{host}".')
            route_gaps.append(name)

        elif name.startswith('rule_shadowed:'):
            parts = name.split(':')
            host = parts[1]
            rule_idx = int(parts[2].replace('rule', ''))
            lines.append(f'  [{name}] Rule {rule_idx} on host "{host}" is '
                         f'permanently shadowed by an earlier rule and can '
                         f'never fire (dead code).')
            shadowed_rules.append(name)

        elif name.startswith('isolation:'):
            policy_name = name.split(':', 1)[1]
            isolation_entries = policy.get('isolation', []) or []
            for pe in isolation_entries:
                if pe['name'] == policy_name:
                    from_svc = pe['deny']['from']
                    to_svc = pe['deny']['to']
                    ce = _find_isolation_counterexample(mesh, pe, hvars)
                    if ce:
                        lines.append(f'  [{name}] Isolation policy '
                                     f'"{policy_name}" violated: traffic from '
                                     f'{from_svc} can reach {to_svc} with '
                                     f'headers {ce}.')
                    else:
                        lines.append(f'  [{name}] Isolation policy '
                                     f'"{policy_name}" violated: traffic from '
                                     f'{from_svc} can reach {to_svc}.')
                    break
            isolation_violations.append(name)

    lines.append('')
    lines.append(f'Summary: {len(route_gaps)} route gap(s), '
                 f'{len(shadowed_rules)} shadowed rule(s), '
                 f'{len(isolation_violations)} isolation violation(s).')

    return ('FAIL', '\n'.join(lines))


def main():
    if len(sys.argv) != 3:
        print("Usage: python checker.py <mesh.yaml> <policy.yaml>")
        sys.exit(1)

    result, message = check_config(sys.argv[1], sys.argv[2])
    print(message)
    sys.exit(0 if result == 'PASS' else 1)


if __name__ == '__main__':
    main()
