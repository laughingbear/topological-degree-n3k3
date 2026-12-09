# P229 reproduction (2026-12-06): GP vs the P226 colouring; the edge lemma; king-graph alpha on the D_v staircase.
# Needs: python-sat, networkx, numpy, and p226_cyclic_colouring.py in the same folder.
# Run: python p229_edge_king.py   (about 10-30 s)
# GP clauses: copied from the gp=True block of fold.py (Fold.__init__), i.e. all 3-term Grassmann-Pluecker relations.
import itertools, sys, os
import networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p226_cyclic_colouring import cyclic_facets, orient, gaps, perm_sign
from pysat.solvers import Cadical153

def chi_factory(points):
    var = {S: i + 1 for i, S in enumerate(itertools.combinations(sorted(points), 4))}
    return var, (lambda t: var[tuple(sorted(t))] * perm_sign(t))

def gp_clauses(points, chi):
    cl = []
    for sig in itertools.combinations(sorted(points), 2):
        rest = [x for x in sorted(points) if x not in sig]
        for a, b, c, d in itertools.combinations(rest, 4):
            L = [chi(sig+(a, b)), chi(sig+(c, d)), chi(sig+(a, c)), chi(sig+(b, d)), chi(sig+(a, d)), chi(sig+(b, c))]
            for bits in itertools.product((0, 1), repeat=6):
                t1 = 1 if bits[0] == bits[1] else -1; t2 = -(1 if bits[2] == bits[3] else -1); t3 = 1 if bits[4] == bits[5] else -1
                if t1 == t2 == t3: cl.append([(-l if bt else l) for l, bt in zip(L, bits)])
    return cl

def sink_lits(G, v, chi, eps):
    """s_G = +1 (chi(G) = eps_G) and all four coordinates of C_v in basis G negative (chi(H_i) = -chi(G))."""
    return [chi(G) * eps[G]] + [(-eps[G]) * chi(G[:i] + (v,) + G[i+1:]) for i in range(4)]

# ---------- Part 1 (P229, pre-registered): colour class + same-sign facets + all GP ----------
def part1(V):
    F = cyclic_facets(V); eps = orient(F); var, chi = chi_factory(range(V)); gp = gp_clauses(range(V), chi)
    facet_units = [[chi(G) * eps[G]] for G in F]
    with Cadical153(bootstrap_with=gp + facet_units) as so: ctrl = so.solve()
    out = [f"V={V}: facets+GP SAT={ctrl}"]
    for k in range(3):
        items = [(G, v) for v in range(V) for G in F if v not in G
                 and (g := gaps(V, G, v)) is not None and min(g) >= 1 and (g[1] - g[0]) % 3 == k]
        top = len(var); sel = {}; cl = []
        for it in items:
            top += 1; sel[top] = it
            for lit in sink_lits(it[0], it[1], chi, eps)[1:]: cl.append([-top, lit])
        with Cadical153(bootstrap_with=gp + facet_units + cl) as so:
            r = so.solve(assumptions=list(sel))
            core = None
            if not r:
                core = list(so.get_core()); i = 0
                while i < len(core):
                    t = core[:i] + core[i+1:]
                    if not so.solve(assumptions=t): core = t
                    else: i += 1
        out.append(f"   class {k}: {len(items)} items SAT={r}" + ("" if r else f"; minimal item core {[sel[s] for s in core]}"))
    return out

# ---------- Part 2: the edge lemma with GP on the 7 points only ----------
def block(V, a, b):
    A1, A2, B1, B2 = [tuple(x % V for x in t) for t in ((a, a+1), (a+1, a+2), (b, b+1), (b+1, b+2))]
    f = lambda A, B: tuple(sorted(A + B))
    return f(A1, B1), f(A1, B2), f(A2, B1), f(A2, B2)

def edge_case(V, a, b, v, diag):
    F = cyclic_facets(V); eps = orient(F)
    P11, P12, P21, P22 = block(V, a, b); assert all(P in set(F) for P in (P11, P12, P21, P22))
    pts = sorted(set(P11 + P12 + P21 + P22) | {v}); assert len(pts) == 7
    var, chi = chi_factory(pts); cl = gp_clauses(pts, chi)
    X, Y = (P11, P22) if diag else (P12, P21); O = [P for P in (P11, P12, P21, P22) if P not in (X, Y)]
    s = lambda G: chi(G) * eps[G]
    with Cadical153(bootstrap_with=cl) as so:
        res = {}
        for s1, s2 in itertools.product((1, -1), repeat=2):
            res[(s1, s2)] = so.solve(assumptions=sink_lits(X, v, chi, eps) + sink_lits(Y, v, chi, eps) + [s1 * s(O[0]), s2 * s(O[1])])
    return res

def part2():
    n = 0; bad = 0; others = {}
    for V in (11, 14, 17, 20):
        for (a, b) in [(2, 7), (3, V - 5), (1, 5)]:
            blk = {y % V for y in list(range(a, a + 3)) + list(range(b, b + 3))}
            for v in [x for x in range(V) if x not in blk]:
                for diag in (True, False):
                    r = edge_case(V, a, b, v, diag); n += 1
                    bad += r[(1, 1)]
                    for k, val in r.items(): others[k] = others.get(k, 0) + val
    return [f"edge lemma: {n} cases; two opposite sinks possible with all four block facets positive: {bad} (claim: 0)",
            f"   SAT counts by signs of the other two block facets: {others} (claim: (1,1) -> 0, others -> {n})"]

# ---------- Part 3: alpha of the king's graph on the D_v staircase ----------
def king_alpha(V):
    cells = [(i, j) for i in range(1, V) for j in range(i + 2, V - 1)]; S = set(cells)
    G = nx.Graph(); G.add_nodes_from(cells)
    for (i, j) in cells:
        for di, dj in ((1, 0), (0, 1), (1, 1), (1, -1)):
            if (i + di, j + dj) in S: G.add_edge((i, j), (i + di, j + dj))
    return max(len(c) for c in nx.find_cliques(nx.complement(G)))

if __name__ == "__main__":
    for V in (11, 13, 14):
        print("\n".join(part1(V)))
    print("\n".join(part2()))
    for V in range(7, 15):
        k = (V - 3) // 2
        print(f"V={V}: king alpha {king_alpha(V)}  T(floor((V-3)/2)) = {k*(k+1)//2}  cap {V*(V-3)//8}")
