# Independent verification of colouring examples: (1) the complex is a closed oriented 3-manifold with 2-sphere links and
# chi = 0; (2) the degree from a GEOMETRIC count: colour i -> vertex a_i of a 4-simplex around 0, perturbed by small random
# integers, degree = signed number of facet cones containing a random direction u (exact rational arithmetic), 3 directions;
# (3) the combinatorial degree on all five targets; (4) injectivity on every facet (facet-injective; with nonzero degree this
# means non-degenerate).  Exits with a nonzero status if (1) fails for any example, or the five combinatorial degrees and the
# three geometric degrees of an example are not all equal.  Self-contained (no project imports).
import json, sys, random, itertools
from fractions import Fraction
def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); d = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return Fraction(0)
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n): M[r][c] -= f * M[i][c]
    return d
def orientation(F):
    tri = {}
    for f in F:
        for i in range(4): tri.setdefault(f[:i] + f[i+1:], []).append((f, i))
    if any(len(v) != 2 for v in tri.values()): raise ValueError('not a pseudomanifold')
    eps = {F[0]: 1}; st = [F[0]]
    while st:
        f = st.pop()
        for i in range(4):
            for g, j in tri[f[:i] + f[i+1:]]:
                if g == f: continue
                e = -eps[f] * (-1) ** (i + j)
                if g in eps:
                    if eps[g] != e: raise ValueError('not orientable')
                else: eps[g] = e; st.append(g)
    if len(eps) != len(F): raise ValueError('not strongly connected')
    return eps
def sphere_checks(F, V):
    E = {e for f in F for e in itertools.combinations(f, 2)}; T = {t for f in F for t in itertools.combinations(f, 3)}
    chi = V - len(E) + len(T) - len(F)
    links = all((lambda lk: len({x for t in lk for x in t}) - len({e for t in lk for e in itertools.combinations(t, 2)}) + len(lk) == 2)(
        [tuple(x for x in f if x != v) for f in F if v in f]) for v in range(V))
    return chi == 0 and links
A = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, -1, -1, -1)]
def psign(s):
    r = 1
    for i in range(4):
        for j in range(i + 1, 4):
            if s[i] > s[j]: r = -r
    return r
failed = []
for e in json.load(open(sys.argv[1])):
    F = [tuple(sorted(f)) for f in e['facets']]; col = e['colouring']; V = e['V']
    eps = orientation(F); ok = sphere_checks(F, V)
    comb = []
    for m in range(5):
        comb.append((-1) ** m * sum(eps[f] * psign([col[v] for v in f]) for f in F if sorted(col[v] for v in f) == [x for x in range(5) if x != m]))
    rnd = random.Random(V * 1000 + len(F)); geo = []
    for trial in range(3):
        C = [tuple(1000 * a + rnd.randint(-3, 3) for a in A[col[v]]) for v in range(V)]
        u = [rnd.randint(-10**6, 10**6) for _ in range(4)]; d = 0
        for f in F:
            cols = [list(r) for r in zip(*[C[v] for v in f])]; D = det(cols)
            xs = []
            for k in range(4):
                Mk = [row[:] for row in cols]
                for r in range(4): Mk[r][k] = u[r]
                xs.append(det(Mk) / D)
            if all(x > 0 for x in xs): d += eps[f] * (1 if D > 0 else -1)
        geo.append(d)
    finj = all(len({col[v] for v in f}) == 4 for f in F)
    print(f"{e['name']:32s} V={V:2d} F={len(F):3d} manifold/links ok={ok} facet-injective={finj} combinatorial deg per target={comb} geometric deg={geo}")
    if not ok or len(set(comb) | set(geo)) != 1: failed.append(e['name'])
if failed:
    sys.exit(f'FAIL: link check or degree agreement failed for {failed}')
