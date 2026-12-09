# P288: human-readable derivation of "222 is impossible in rows 1-4" (rung-2 lock word) from the 9-relation core,
# as a 4-case split on chi(0,2,7,8), chi(0,4,7,8) with explicit unit-propagation traces (implication chains).
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p230_single_vertex as P
from p226_cyclic_colouring import cyclic_facets, orient
from p229_edge_king import chi_factory
from p241_243 import rel_clauses
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22
R, J, word = 4, 7, '222'
core = [((0,2,3,4,7,8),(2,3)), ((0,2,3,4,7,8),(3,4)), ((0,2,3,4,7,8),(3,7)), ((0,2,3,4,7,8),(3,8)),
        ((0,2,3,4,8,9),(2,3)), ((0,2,3,4,8,9),(3,4)), ((0,2,3,4,8,9),(3,8)), ((0,2,3,4,9,10),(0,3)), ((0,2,3,4,9,10),(3,9))]
V = J + len(word) + 4
eps = orient(cyclic_facets(V)); var, chi = chi_factory(range(V)); top = len(var) + 10
names = {}
for X in itertools.combinations(range(V), 4): names[abs(chi(X))] = "chi" + "".join(f"{x}" if x < 10 else f"({x})" for x in X)
tagged = []   # (clause, tag)
for S, sig in core:
    q = tuple(x for x in S if x not in sig)
    for c in rel_clauses(chi, sig, q): tagged.append((c, f"GP sigma={sig} on {S}"))
cl0 = []
for t, ch in enumerate(word):
    c = J + t; cells = [(i, c) for i in range(1, R + 1)]
    cl = []; lits, top = P.sink_vars(cells, chi, eps, top, cl)
    for (i, j), k in zip(cells, range(0, 8, 2)): names[lits[k]] = f"P({i},{j})"; names[abs(lits[k+1])] = f"N({i},{j})"
    for x in cl: tagged.append((x, f"sink definition, column {c}"))
    # exact converse clauses for readability (positive sink -> P, N -> negative sink)
    for (i, j), k in zip(cells, range(0, 8, 2)):
        G = tuple(sorted((i, i + 1, j, j + 1))); e = eps[G]; H = [chi(G[:a] + (0,) + G[a + 1:]) for a in range(4)]
        p, n = lits[k], -lits[k + 1]
        tagged.append(([p, -chi(G) * e] + [e * h for h in H], f"sink definition (converse), column {c}"))
        tagged.append(([-n, -chi(G) * e], f"N -> negative sink, column {c}"))
        for h in H: tagged.append(([-n, e * h], f"N -> negative sink, column {c}"))
    enc = CardEnc.atleast(lits=lits, bound=int(ch) + len(cells), top_id=top, encoding=EncType.seqcounter); top = max(top, enc.nv)
    for x in enc.clauses: tagged.append((x, f"gain >= 2 in column {c} (cardinality encoding)"))
clauses = [c for c, _ in tagged]
assert not Minisat22(bootstrap_with=clauses).solve()
def nm(l):
    a = abs(l); s = names.get(a, f"v{a}"); return s if l > 0 else "-" + s
def propagate(assumps):
    val = {}; reason = {}; order = []
    for l in assumps: val[abs(l)] = (l > 0); reason[abs(l)] = "assumption"; order.append(l)
    changed = True
    while changed:
        changed = False
        for c, tag in tagged:
            unassigned = [l for l in c if abs(l) not in val]
            sat = any((l > 0) == val[abs(l)] for l in c if abs(l) in val)
            if sat: continue
            if not unassigned: return order, (c, tag)   # conflict
            if len(unassigned) == 1:
                l = unassigned[0]; val[abs(l)] = (l > 0); reason[abs(l)] = (tag, [x for x in c if x != l]); order.append(l); changed = True
    return order, None
a, b = chi((0, 2, 7, 8)), chi((0, 4, 7, 8))
for sa in (1, -1):
    for sb in (1, -1):
        order, conflict = propagate([sa * a, sb * b])
        print(f"\n=== Case chi(0,2,7,8) = {sa:+d}, chi(0,4,7,8) = {sb:+d}: {'CONFLICT' if conflict else 'no conflict (!)'}")
        # print only non-auxiliary derived literals
        shown = [l for l in order if abs(l) in names]
        print("  derived:", ", ".join(nm(l) for l in shown))
        if conflict:
            c, tag = conflict; print(f"  conflict clause [{tag}]: " + " v ".join(nm(l) for l in c))

print("\n\n===== REASON CHAINS for the chi literals in the two checkerboard cases =====")
def propagate_reasons(assumps):
    val = {}; reason = {}; order = []
    for l in assumps: val[abs(l)] = (l > 0); reason[abs(l)] = ("assumption", []); order.append(l)
    changed = True
    while changed:
        changed = False
        for c, tag in tagged:
            if any((l > 0) == val[abs(l)] for l in c if abs(l) in val): continue
            un = [l for l in c if abs(l) not in val]
            if not un: return order, reason, (c, tag)
            if len(un) == 1:
                l = un[0]; val[abs(l)] = (l > 0); reason[abs(l)] = (tag, [x for x in c if x != l]); order.append(l); changed = True
    return order, reason, None
for sa, sb in ((1, 1), (-1, -1)):
    order, reason, conflict = propagate_reasons([sa * a, sb * b])
    print(f"\n--- case chi(0,2,7,8) = {sa:+d}, chi(0,4,7,8) = {sb:+d}")
    for l in order:
        if abs(l) in names and names[abs(l)].startswith("chi"):
            tag, rest = reason[abs(l)]
            if tag.startswith("GP"): print(f"  {nm(l):12s} <= {tag}: from " + ", ".join(nm(-x) for x in rest))
            elif tag != "assumption": print(f"  {nm(l):12s} <= {tag.split(',')[0]}")
    c, tag = conflict; print(f"  CONFLICT [{tag}]: " + " v ".join(nm(x) for x in c))
