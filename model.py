"""Z3 model for service mesh routing verification."""
from z3 import *


# The known request headers in the model. Each is a Z3 Bool: True means the
# header is present with the specified value ("true"), False means absent or
# set to any other value ("false").
KNOWN_HEADERS = ["x-beta", "x-internal", "x-canary"]


def header_var(name):
    """Return a Z3 Bool variable for the given header name."""
    return Bool(name.replace("-", "_"))


def match_condition(rule, hvars):
    """
    Translate a rule's 'match' block into a Z3 boolean expression.

    A rule with no 'match' block is a catch-all: returns BoolVal(True).
    A rule with headers: {x-beta: "true"} returns hvars['x-beta'].
    A rule with headers: {x-beta: "false"} returns Not(hvars['x-beta']).
    Multiple headers in one match block are ANDed together.

    Args:
        rule:  one rule dict from mesh.yaml
        hvars: dict mapping header name -> Z3 Bool variable

    Returns:
        Z3 boolean expression representing when this rule matches
    """
    if 'match' not in rule:
        return BoolVal(True)  # catch-all

    clauses = []
    for header, value in rule['match'].get('headers', {}).items():
        var = hvars[header]
        clauses.append(var if value == "true" else Not(var))

    if len(clauses) == 0:
        return BoolVal(True)   # match block with no headers = catch-all
    elif len(clauses) == 1:
        return clauses[0]
    else:
        return And(clauses)


def create_model(mesh, policy):
    """
    Verify that a service mesh routing config satisfies three constraint families.

    Args:
        mesh:   dict from mesh.yaml -- has:
                  'services': list of {name: str, subsets: [str]}
                  'routes':   list of VirtualService-style entries:
                              {host: str,
                               rules: [{match?: {headers: {k: "true"|"false"}},
                                        destination: {service: str, subset: str}}]}
        policy: dict from policy.yaml -- has:
                  'isolation': list of {name: str, deny: {from: str, to: str}}

    Returns:
        solver: Z3 Solver with all constraints added via assert_and_track
                so unsat_core() returns the names of violated constraints.

    -------------------------------------------------------------------------
    The three constraint families
    -------------------------------------------------------------------------

    CONSTRAINT 1 -- route_gap
        A VirtualService has a "gap" if there exists a request (a specific
        assignment of header values) that no rule matches.  Requests that
        fall into the gap have no destination and return 503 silently.

        A structural check (look for a rule with no 'match' block) gives
        false positives: two rules matching x-beta="true" and x-beta="false"
        together cover all requests despite having no explicit catch-all.
        Only symbolic reasoning can determine whether the union of all match
        conditions is exhaustive.

        Encoding: use a separate solver to check whether gap_exists is
        satisfiable.  If SAT, a gap truly exists -- assert BoolVal(False)
        into the main solver so the constraint name appears in the unsat
        core.  If UNSAT, no gap -- assert BoolVal(True).

            conds = [match_condition(rule, hvars) for rule in rules]
            gap_exists = And([Not(c) for c in conds])
            gap_solver = Solver(); gap_solver.add(gap_exists)
            has_gap = (gap_solver.check() == sat)
            solver.assert_and_track(BoolVal(not has_gap), f"route_gap:{host}")

    CONSTRAINT 2 -- rule_shadowed
        A routing rule is "shadowed" if it can never fire: every request
        that satisfies its match condition also satisfies an earlier rule's
        condition, so the earlier rule always preempts it.

        Encoding: for rule j, ask whether there is ANY request that matches
        rule j but does NOT match any rule before it.  If UNSAT, rule j is
        permanently shadowed.  We use a separate fire_solver to check
        satisfiability, then assert BoolVal accordingly into the main
        solver so that the constraint name appears in the unsat core.

            can_fire = And(cond_j, And([Not(c) for c in earlier_conds]))
            fire_solver = Solver()
            fire_solver.add(can_fire)
            shadowed = (fire_solver.check() == unsat)
            solver.assert_and_track(BoolVal(not shadowed), name)

    CONSTRAINT 3 -- isolation
        For each policy `deny: {from: A, to: B}`, no combination of request
        headers should route traffic to service B via the VirtualService for
        host B.  Encode routing as a nested If-then-else over header
        variables, then assert the forbidden destination is avoidable.

        This is an existential constraint: the solver must find at least one
        header assignment where dest_expr != to_id.  If every possible
        request routes to `to`, the constraint is unsatisfiable and appears
        in the unsat core.

            dest_expr = IntVal(svc_ids[last_dest])
            for rule in reversed(rules[:-1]):
                dest_expr = If(cond, IntVal(d), dest_expr)
            solver.assert_and_track(dest_expr != to_id, name)
    """
    svc_ids = {s['name']: i for i, s in enumerate(mesh['services'])}
    hvars   = {h: header_var(h) for h in KNOWN_HEADERS}

    solver = Solver()

    # ---- Constraints 1 & 2: route_gap and rule_shadowed ----
    for route in mesh['routes']:
        rules = route['rules']
        conds = [match_condition(rule, hvars) for rule in rules]

        # Constraint 1: route_gap -- no request should fall through all rules
        if len(conds) == 0:
            # No rules at all => every request is a gap
            solver.assert_and_track(BoolVal(False), f"route_gap:{route['host']}")
        else:
            gap_exists = And([Not(c) for c in conds])
            # Check independently whether a gap exists
            gap_solver = Solver()
            gap_solver.add(gap_exists)
            has_gap = (gap_solver.check() == sat)
            # BoolVal(False) if gap exists (in unsat core), BoolVal(True) if not
            solver.assert_and_track(
                BoolVal(not has_gap),
                f"route_gap:{route['host']}"
            )

        # Constraint 2: rule_shadowed -- each rule (except first) must be
        # reachable, i.e. there exists a request matching it but no earlier rule
        for j in range(1, len(rules)):
            cond_j = conds[j]
            earlier_conds = conds[:j]

            # Can rule j fire? It must match AND no earlier rule matches
            if len(earlier_conds) == 1:
                can_fire = And(cond_j, Not(earlier_conds[0]))
            else:
                can_fire = And(cond_j, And([Not(c) for c in earlier_conds]))

            # Check independently whether rule j can ever fire
            fire_solver = Solver()
            fire_solver.add(can_fire)
            shadowed = (fire_solver.check() == unsat)

            # Assert into main solver: BoolVal(False) if shadowed (will be
            # in unsat core), BoolVal(True) if reachable (always satisfied)
            solver.assert_and_track(
                BoolVal(not shadowed),
                f"rule_shadowed:{route['host']}:rule{j}"
            )

    # ---- Constraint 3: isolation ----
    isolation_entries = policy.get('isolation', []) or []
    for policy_entry in isolation_entries:
        to_service = policy_entry['deny']['to']

        # Find the VirtualService route for the 'to' service
        route = None
        for r in mesh['routes']:
            if r['host'] == to_service:
                route = r
                break

        if route is None:
            # No route for this service -- cannot be reached, skip
            continue

        rules = route['rules']

        # Build routing expression: nested If from last rule backwards
        # dest = If(cond_0, dest_0, If(cond_1, dest_1, ... last_dest))
        if len(rules) == 0:
            # No rules: dest_expr is undefined, treat as a gap (no routing)
            solver.assert_and_track(
                BoolVal(False),
                f"isolation:{policy_entry['name']}"
            )
            continue

        dest_expr = IntVal(svc_ids[rules[-1]['destination']['service']])
        for rule in reversed(rules[:-1]):
            cond = match_condition(rule, hvars)
            d = svc_ids[rule['destination']['service']]
            dest_expr = If(cond, IntVal(d), dest_expr)

        # Assert: the forbidden destination must be avoidable.
        # This is an existential constraint: the solver must find at least
        # one header assignment where dest_expr != to_id.  If no such
        # assignment exists (all requests route to `to`), the solver is
        # UNSAT and this constraint appears in the unsat core.
        #
        # Intuition: the policy denies traffic from `from` to `to`.  If
        # every possible request routes to `to`, then traffic from `from`
        # certainly reaches `to` -- isolation violated.  If at least one
        # request avoids `to`, the routing can respect the policy (e.g.
        # unauthenticated traffic is redirected to `auth` instead).
        solver.assert_and_track(
            dest_expr != svc_ids[to_service],
            f"isolation:{policy_entry['name']}"
        )

    return solver
