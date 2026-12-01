# Real maps: test Lemma X  ( w_y(C) + w_y(C^(X)) + |X| <= V-3 )  and Theorem P ( |deg C - deg C^(U)| <= h(V-2-h)/2 )
# exact integer arithmetic (Bareiss via fractions) on random integer maps and on structured near-extremal maps.
import itertools, random, sys
from fractions import Fraction
def facets(V): return [(i,(i+1)%V,j,(j+1)%V) for i in range(V) for j in range(i+2,V) if (j+1)%V!=i]
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def det(M):   # exact integer 4x4 determinant (cofactor expansion along the first column)
    a, b, c, d = M
    return a[0]*det3(b[1:], c[1:], d[1:]) - b[0]*det3(a[1:], c[1:], d[1:]) + c[0]*det3(a[1:], b[1:], d[1:]) - d[0]*det3(a[1:], b[1:], c[1:])
def coords(C, G, u):       # coordinates of u in basis C_G (Cramer)
    D = det([C[g] for g in G]); return D, [det([u if t == k else C[G[t]] for t in range(4)]) * D for k in range(4)]  # sign of coordinate = sign(num*D)
def degs(C, u, F):
    """deg C and all vertex link degrees w_v, from one generic test vector u"""
    V = len(C); dg = 0; w = [0] * V
    for G in F:
        D, lam = coords(C, G, u)
        if D == 0 or any(l == 0 for l in lam): raise ZeroDivisionError
        s = 1 if D > 0 else -1; neg = [G[k] for k in range(4) if lam[k] < 0]
        if not neg: dg += s
        for v in G:
            if all(x == v for x in neg): w[v] += s
    return dg, w
def flip(C, X): return [[-a for a in r] if i in X else r for i, r in enumerate(C)]
def sparse_sets(V, h, rng, avoid=()):
    while True:
        U = sorted(rng.sample(range(V), h))
        if all((U[(i + 1) % h] - U[i]) % V not in (0, 1) and (U[i] - U[(i + 1) % h]) % V != 1 for i in range(h)) and not set(U) & set(avoid): return U
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); nL = nT = 0; badL = badT = 0; tightL = tightT = 0; trials = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    for it in range(trials):
        V = rng.randint(7, 13); F = facets(V)
        mode = rng.random()
        if mode < 0.5: C = [[rng.randint(-30, 30) for _ in range(4)] for _ in range(V)]
        else:   # moment-curve-like with sign pattern: tends to give large link degrees
            ts = sorted(rng.sample(range(-40, 41), V)); C = [[(1 if rng.random() < 0.7 else -1) * (-1) ** i * t ** k + rng.randint(-1, 1) * (k == 0) for k in range(4)] for i, t in enumerate(ts)]
        u = [rng.randint(-50, 50) for _ in range(4)]
        try:
            d0, w0 = degs(C, u, F)
            u2 = [rng.randint(-50, 50) for _ in range(4)]; assert degs(C, u2, F) == (d0, w0), 'degree depends on test vector'
            for rep in range(6):
                h = rng.randint(1, V // 2); U = sparse_sets(V, h, rng)
                d1, w1 = degs(flip(C, U), u, F); nT += 1; S = d0 - d1; bound = h * (V - 2 - h) // 2
                if abs(S) > bound: badT += 1; print('THEOREM FAILS', V, U, S, bound, C)
                tightT += abs(S) == bound
                y = rng.randrange(V); k = rng.randint(1, (V - 3 + 1) // 2)
                try: X = sparse_sets(V, k, rng, avoid=(y, (y + 1) % V, (y - 1) % V))
                except RecursionError: continue
                d2, w2 = degs(flip(C, X), u, F); nL += 1; val = w0[y] + w2[y] + len(X)
                valm = -(w0[y] + w2[y]) + len(X)
                if val > V - 3 or valm > V - 3: badL += 1; print('LEMMA FAILS', V, y, X, w0[y], w2[y], C)
                tightL += max(val, valm) == V - 3
        except ZeroDivisionError: continue
    print(f'Theorem P: {nT} (map, sparse U) tests, failures {badT}, equality {tightT} | Lemma X: {nL} tests, failures {badL}, equality {tightL}')
