"""B3 attack: is the propagation problem of each block literally the same (up to order-preserving relabelling) at every position?
For each block instance we collect the ACTIVE hypothesis set: relations (restricted to the label sets), non-sink clauses, input units,
goal units, and those full-column sink units whose 4-set occurs in some relation/clause/input/goal (other units are inert: propagation
only reads a sign through a relation or clause).  Labels are normalised by rank (0 -> 0, rows by rank among the rows that occur,
column vertices kept).  Two instances with the same fingerprint have isomorphic propagation runs, so a check of one instance
per fingerprint is a proof for every instance with that fingerprint.  The script prints the fingerprint classes found for
R = 6..20 and the rows whose sink facts are active (to confirm the 'distance 1' claim and list the order types)."""
import sys, os, itertools, json, hashlib
sys.path.insert(0, os.path.dirname(__file__))
from myprop import *
from partB import order_patterns, ab_specs, mirror_spec, K

def active_set(R, order, spec, allrels):
    labelsets, fact_rows, s2, n2, inputs, goals = spec
    pats = order_patterns(R, order)
    cols = set(range(R + 2, R + 2 + K + 1))
    rels = set()
    for L in labelsets:
        Ls = sorted(L)
        for k in range(K):
            c = R + 2 + k
            for n in (4, 5, 6):
                for rowsub in itertools.combinations(Ls, n):
                    for colsub in itertools.combinations((c, c + 1), 6 - n):
                        six = rowsub + colsub
                        if in_system(R, K, six):
                            sx = sorted(six)
                            for sig in itertools.combinations(sx, 2):
                                rels.add((sig, tuple(x for x in sx if x not in sig)))
    rels = sorted(rels)
    clauses = []
    for k in (0, 1):
        for r in fact_rows:
            if 1 <= r <= R and r not in pats[k]:
                clauses.append(not_sink_clause(R, r, k, -1)); clauses.append(not_sink_clause(R, r, k, 1))
    for r in n2:
        clauses.append(not_sink_clause(R, r, 2, -1))
    used4 = set()
    for sig, rest in rels:
        for x, y, _ in relation_terms(sig, rest):
            used4.add(tuple(sorted(x))); used4.add(tuple(sorted(y)))
    for cl in clauses:
        for t, s in cl:
            used4.add(tuple(sorted(t)))
    units = []
    active_rows = set()
    for k in (0, 1):
        for r in pats[k]:
            for t, s in sink_units(R, r, k, 1):
                if tuple(sorted(t)) in used4:
                    units.append((t, s)); active_rows.add((k, r))
    for r in s2:
        units += sink_units(R, r, 2, 1)
    units += list(inputs)
    goal = list(goals) if goals else []
    # normalise
    rows = set()
    for t, s in units + goal:
        rows |= {v for v in t if 1 <= v <= R + 1}
    for sig, rest in rels:
        rows |= {v for v in sig + rest if 1 <= v <= R + 1}
    for cl in clauses:
        for t, s in cl:
            rows |= {v for v in t if 1 <= v <= R + 1}
    rows = sorted(rows)
    rk = {r: n + 1 for n, r in enumerate(rows)}
    def nv(v):
        if v == 0: return 0
        if v >= R + 2: return 1000 + (v - R - 2)
        return rk[v]
    def nt(t): return tuple(nv(v) for v in t)
    def nunit(t, s):
        k = tuple(sorted(t)); return (nt(k), s * psign(t))
    fp = {
        'rels': sorted((nt(sig), nt(rest)) for sig, rest in rels),
        'clauses': sorted(sorted(nunit(t, s) for t, s in cl) for cl in clauses),
        'units': sorted(set(nunit(t, s) for t, s in units)),
        'goals': sorted(nunit(t, s) for t, s in goal),
        'row_parity_of_rank': [(rk[r], r % 2) for r in rows],
        'adjacent_in_rows': [rows[n + 1] - rows[n] == 1 for n in range(len(rows) - 1)],
    }
    h = hashlib.sha256(json.dumps(fp, sort_keys=True).encode()).hexdigest()[:12]
    return h, fp, sorted(active_rows), rows

if __name__ == "__main__":
    Rs = [int(a) for a in sys.argv[1:]] or [6, 8, 10, 12, 14, 16, 18, 20]
    classes = {}
    for R in Rs:
        allrels = None
        for order in ('AB', 'BA'):
            for i in range(2, R - 3, 2):
                for name, spec in ab_specs(R, i).items():
                    sp = spec if order == 'AB' else mirror_spec(R, spec)
                    h, fp, act, rows = active_set(R, order, sp, allrels)
                    kind = name if not name.startswith('WALK') else ('WALK first (b = x)' if int(name[4:]) == i + 2 else 'WALK later (b < x)')
                    if name == 'BOTTOM':
                        kind = 'BOTTOM (b = p-1)' if i + 2 == R - 2 else 'BOTTOM (b < p-1)'
                    classes.setdefault((order, kind), {}).setdefault(h, []).append((R, i, name, act, rows))
    for (order, kind), hs in sorted(classes.items()):
        print(f"{order} {kind}: {len(hs)} fingerprint class(es)")
        for h, inst in hs.items():
            R, i, name, act, rows = inst[0]
            print(f"   class {h}: {len(inst)} instances, e.g. R={R} i={i} {name}; labels used {rows}; active full-column sink rows (col,row) {act}")
