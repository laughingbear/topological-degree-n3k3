# Referee's test of the generality claim in Theorem A1 ("any oriented simplicial sphere of any dimension"):
# boundary of the d-dimensional cross-polytope, d = 2..6, random integer vertex maps, exact rational arithmetic.
import itertools, random
from fractions import Fraction
rng = random.Random(99)
def solve(M, u):                       # coordinates of u in the basis given by the rows of M (exact); also det sign
    n = len(M); A = [[Fraction(M[r][c]) for r in range(n)] + [Fraction(u[c])] for c in range(n)]   # columns = basis vectors
    det = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return None, 0
        if p != c: A[c], A[p] = A[p], A[c]; det = -det
        det *= A[c][c]; piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[r][n] for r in range(n)], (1 if det > 0 else -1)
ok = bad = 0
for d in (2, 3, 4, 5, 6):
    for trial in range(6):
        verts = [(i, e) for i in range(d) for e in (1, -1)]
        C = {v: [rng.randint(-30, 30) for _ in range(d)] for v in verts}
        facets = [tuple((i, e[i]) for i in range(d)) for e in itertools.product((1, -1), repeat=d)]
        orient = {G: (1 if sum(1 for v in G if v[1] < 0) % 2 == 0 else -1) for G in facets}
        def data(Cm, u):
            out = []
            for G in facets:
                co, sg = solve([Cm[v] for v in G], u); assert sg != 0 and all(c != 0 for c in co)
                out.append((G, orient[G] * sg, frozenset(v for v, c in zip(G, co) if c < 0)))
            return out
        ru = lambda: [rng.randint(-999, 999) for _ in range(d)]
        deg = lambda Cm: sum(s for G, s, P in data(Cm, ru()) if not P)
        d0 = deg(C); assert d0 == deg(C)
        faces = {frozenset(T) for G in facets for r in range(1, d + 1) for T in itertools.combinations(G, r)}
        W = {}
        for T in faces:
            if len(T) == d: W[T] = next(s for G, s, P in data(C, ru()) if frozenset(G) == T)
            else:
                vals = {sum(s for G, s, P in data(C, ru()) if T <= frozenset(G) and P <= T) for _ in range(2)}
                assert len(vals) == 1; W[T] = vals.pop()
        for _ in range(12):
            U = frozenset(rng.sample(verts, rng.randint(1, 2 * d)))
            S = sum((-1) ** (len(T) - 1) * W[T] for T in faces if T <= U)
            C2 = {v: ([-x for x in C[v]] if v in U else C[v]) for v in verts}
            if S == d0 - deg(C2): ok += 1
            else: bad += 1; print('FAIL', d, sorted(U), S, d0)
        # A2 on this sphere
        for _ in range(12):
            l = [rng.randint(-9, 9) for _ in range(d)]
            if not any(l): continue
            U = frozenset(v for v in verts if sum(a * b for a, b in zip(l, C[v])) > 0)
            S = sum((-1) ** (len(T) - 1) * W[T] for T in faces if T <= U)
            if S == d0: ok += 1
            else: bad += 1; print('A2 FAIL', d, sorted(U), S, d0)
    print('cross-polytope boundary, dimension', d, 'cumulative OK', ok, 'FAIL', bad, flush=True)
