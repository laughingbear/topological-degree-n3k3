# Part T, longer searches for the neighbour step (V = 10) and the tetrahedron conditions of section 3 (V = 8, 10) -- same code as t_checks.py
# Part T: numerical tests of every intermediate statement (referee).  Usage: python3 t_checks.py <seconds per search>
# Searches use floating point; every example found is re-verified in exact integer arithmetic (myref.py) before it is counted.
import sys, time, itertools, random, collections
import numpy as np
from myref import *
TL = float(sys.argv[1]) if len(sys.argv) > 1 else 20
rng = random.Random(5); nrng = np.random.default_rng(5); st = collections.Counter()

def linkdegT(C, T, u, F):
    tot = 0
    for G in F:
        if set(T) <= set(G):
            lam, s = coords_signs(C, G, u)
            if all(lam[t] > 0 for t in range(4) if G[t] not in T): tot += s
    return tot

# ---------------- fast float tools for the searches
def ffan(C, v, side):
    V = len(C); a, q = (v - side) % V, (v + side) % V; e = (a, v) if side == 1 else (v, a)
    js = [(v + i) % V for i in range(2, V - 2)]
    M = np.array([[C[e[0]], C[e[1]], C[j], C[(j + 1) % V]] for j in js]); s = np.sign(np.linalg.det(M))
    lam = np.linalg.solve(M.transpose(0, 2, 1), np.broadcast_to(-C[q], (len(js), 4))[..., None])[..., 0]
    keep = [0, 2, 3] if side == 1 else [1, 2, 3]
    return (s * (lam[:, keep] > 0).all(1)).astype(int)
def tw(C, N): C2 = C.copy(); C2[list(N)] *= -1; return C2
def pattern_k(marks):
    """k of an extremal even-V pattern ('+' at 1,3,..,2k-1 and 2k+2,..,2b), or None"""
    n = len(marks); b = n // 2
    for k in range(b + 1):
        if list(marks) == [1 if (i % 2 == 1 and i <= 2 * k - 1) or (i % 2 == 0 and i >= 2 * k + 2) else 0 for i in range(1, n + 1)]: return k
    return None
def search(V, score, target, tl, affine=False, accept=None):
    """hill climb; yields integer maps (lists of 4-tuples) with score == target, verified by the caller"""
    t0 = time.time()
    while time.time() - t0 < tl:
        X = nrng.standard_normal((V, 3 if affine else 4)); mk = lambda X: np.hstack([X, np.ones((V, 1))]) if affine else X
        s = score(mk(X)); stall = 0
        while s < target and stall < 300 and time.time() - t0 < tl:
            X2 = X.copy(); X2[nrng.integers(V)] += nrng.choice([0.7, 0.25, 0.08]) * nrng.standard_normal(X.shape[1]); s2 = score(mk(X2))
            stall = 0 if s2 > s else stall + 1
            if s2 >= s: X, s = X2, s2
        if s == target:
            Xi = [tuple(int(round(x * 3000)) for x in r) for r in X]; Ci = lift(Xi) if affine else Xi
            if all(det4([Ci[k] for k in S]) != 0 for S in itertools.combinations(range(V), 4)): yield Ci

def exact_marks(C, v, N, side=1): return fan_geom(C, v, N, side)

# ---------------- Section 2, neighbour step: w_x(M) = w_x(M^(y)) = b, y = x + 1  => patterns k = 0 and k = b (disjoint supports)
for V in (10,):
    b = (V - 3) // 2; x = 0; y = 1
    sc = lambda C: abs(ffan(C, x, 1).sum() + ffan(tw(C, [y]), x, 1).sum())
    for C in search(V, sc, 2 * b, TL / 2):
        m1, m2 = exact_marks(C, x, ()), exact_marks(C, x, (y,)); s1 = sum(m1)
        if abs(s1) != b or sum(m2) != s1: continue
        k1, k2 = pattern_k([s1 // b * t for t in m1]), pattern_k([s1 // b * t for t in m2])
        st[(f'step "negating the neighbour y: patterns are k=0 and k=b": V={V}', {k1, k2} == {0, b})] += 1
# ---------------- Section 3: the four tetrahedron conditions on one-sided examples (affine picture)
def intetra(p, T):
    Lr = [tuple(t) + (1,) for t in T]; D = det4(Lr); out = []
    for i in range(4):
        r = list(Lr); r[i] = tuple(p) + (1,); out.append(sgn(det4(r)) * sgn(D))
    return all(o > 0 for o in out)
for V in (8, 10):
    b = (V - 3) // 2
    #  name: U, corner, side of the fan, the three twist sets N of L giving  C^(others), C^(third), C ;  tetrahedron (indices)
    cases = {
      'A at x: X in (Y,B,Z,A)': ((0, 1, 2), 0, 1, [(0,), (0, 1), (0, 1, 2)], (1, V - 1, 2, 3)),
      'A at z: Z in (Y,A,X,B)': ((0, 1, 2), 2, -1, [(2,), (2, 1), (0, 1, 2)], (1, 3, 0, V - 1)),
      'B at x: X in (Y,M,R,Z)': ((V - 2, 0, 1), 0, 1, [(0,), (0, 1), (V - 2, 0, 1)], (1, V - 1, V - 3, V - 2)),
      'B at z: Z in (M,R,X,Y)': ((V - 2, 0, 1), V - 2, 1, [(V - 2,), (V - 2, 1), (V - 2, 0, 1)], (V - 1, V - 3, 0, 1)),
    }
    for name, (U, c, side, Ns, T) in cases.items():
        sc = lambda C: abs(sum(ffan(tw(C, N), c, side).sum() for N in Ns))
        for C in search(V, sc, 3 * b, TL, affine=True):
            F = facets(V); ws = [linkdeg(twist(C, N), c, randu(rng), F) for N in Ns]
            if abs(sum(ws)) != 3 * b: continue
            P = [v[:3] for v in C]
            st[(f'section 3, V={V}: {name}: one-sided examples (w = +-b in the three maps, exact): corner inside the tetrahedron', intetra(P[c], [P[t] for t in T]))] += 1
for k, v in sorted(st.items(), key=str): print(v, k)
