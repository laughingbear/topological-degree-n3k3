"""Exact checks of Lemma F, Lemma X and Theorem P (README section 2) on random integer maps.

For every map: every vertex y and every covering slot (Lemma F); every y and EVERY sparse X disjoint from {y-1, y, y+1}
(Lemma X); EVERY sparse vertex set U (Theorem P).  "Sparse" = no two vertices cyclically adjacent.  Degrees and link
degrees are computed at one generic u and recomputed at a second one (they must agree).
Usage:  python3 -I check_sparse.py [maps per V] [seed]        (default 40 maps for each V = 6..12, seed 1)
"""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact import Map, det4, sgn

def sparse_sets(V, avoid=()):
    out = []
    for h in range(1, V // 2 + 1):
        for U in itertools.combinations(range(V), h):
            if set(U) & set(avoid): continue
            if all((U[(i + 1) % h] - U[i]) % V != 1 for i in range(h)) and (h == 1 or all((U[i] - U[(i + 1) % h]) % V != 1 for i in range(h))):
                out.append(U)
    return out

def degw(M, P):
    deg = sum(sgn(D) for D, p in zip(M.D, P) if not p)
    w = [sum(sgn(D) for G, D, p in zip(M.F, M.D, P) if v in G and p <= {v}) for v in range(M.V)]
    return deg, w

def random_map(V, rng):
    while True:
        if rng.random() < 0.5:
            C = [[rng.randint(-40, 40) for _ in range(4)] for _ in range(V)]
        else:   # moment-curve-like vectors with random sign twists: large link degrees occur
            ts = sorted(rng.sample(range(-30, 31), V)); s = [rng.choice((1, 1, -1)) for _ in range(V)]
            C = [[s[i] * (-1) ** i * t ** k + (rng.randint(-2, 2) if k == 0 else 0) for k in range(4)] for i, t in enumerate(ts)]
        try:
            M = Map(C)
        except ValueError:
            continue
        if M.all_minors_nonzero(): return M

def main():
    per_V = int(sys.argv[1]) if len(sys.argv) > 1 else 40; rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    tot = {k: 0 for k in ('maps', 'F', 'X', 'P', 'Xeq', 'Peq')}; bad = 0
    for V in range(6, 13):
        SP = sparse_sets(V)
        for _ in range(per_V):
            M = random_map(V, rng); tot['maps'] += 1
            u1, P1 = M.generic_u(rng); u2, P2 = M.generic_u(rng)
            d0, w0 = degw(M, P1)
            if (d0, w0) != degw(M, P2): print('DEPENDS ON u', M.C); bad += 1
            C = M.C
            for y in range(V):           # Lemma F
                a, q = (y - 1) % V, (y + 1) % V
                for i in range(2, V - 2):
                    j, j1 = (y + i) % V, (y + i + 1) % V
                    D = det4([C[a], C[y], C[j], C[j1]]); t = tuple(-x for x in C[q])
                    co = [det4([t, C[y], C[j], C[j1]]) * D, det4([C[a], C[y], t, C[j1]]) * D, det4([C[a], C[y], C[j], t]) * D]
                    if all(c > 0 for c in co):
                        tot['F'] += 1
                        tj, tj1 = det4([C[a], C[y], C[j], C[q]]), det4([C[a], C[y], C[j1], C[q]])
                        if not (sgn(tj) == -sgn(D) and sgn(tj1) == sgn(D)): print('LEMMA F FAILS', V, y, j, M.C); bad += 1
            cache = {}
            def dw(N):
                if N not in cache:
                    Mn = M.negate(set(N)); cache[N] = degw(Mn, Mn.negsets(u1))
                return cache[N]
            for y in range(V):           # Lemma X
                for X in sparse_sets(V, avoid=(y, (y + 1) % V, (y - 1) % V)):
                    tot['X'] += 1; v = abs(w0[y] + dw(X)[1][y]) + len(X)
                    tot['Xeq'] += v == V - 3
                    if v > V - 3: print('LEMMA X FAILS', V, y, X, M.C); bad += 1
            for U in SP:                 # Theorem P
                tot['P'] += 1; S = d0 - dw(U)[0]; h = len(U)
                tot['Peq'] += abs(S) == h * (V - 2 - h) // 2
                if 2 * abs(S) > h * (V - 2 - h): print('THEOREM P FAILS', V, U, S, M.C); bad += 1
        print(f'V={V} done: cumulative {tot}', flush=True)
    print(f"maps {tot['maps']} (V = 6..12); Lemma F: {tot['F']} covering slots; Lemma X: {tot['X']} (y, X) pairs, equality in "
          f"{tot['Xeq']}; Theorem P: {tot['P']} sparse sets, equality (|S| = floor(h(V-2-h)/2)) in {tot['Peq']}; failures: {bad}")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
