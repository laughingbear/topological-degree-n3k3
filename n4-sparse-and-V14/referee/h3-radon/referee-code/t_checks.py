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

# ---------------- T0: exact, in the affine picture (every U is a half-space set of C = L^(U))
def table(L, U, F, b):
    C = twist(L, U); d0 = deg(C, randu(rng), F); sg = 1 if d0 >= 0 else -1; a = {}
    for u in U:
        oth = [k for k in U if k != u]
        for r in range(3):
            for R in itertools.combinations(oth, r):
                N = [k for k in oth if k not in R]            # C^(U-u-R): of the affine lift L, exactly u and R are twisted... (C^(N))
                a[(u, R)] = b - sg * linkdeg(twist(C, N), u, randu(rng), F)
    return 3 * b - abs(d0), a, sg, C

def t0_check(L, U, tag):
    V = len(L); F = facets(V); b = (V - 3) // 2; d, a, sg, C = table(L, U, F, b)
    for p in itertools.permutations(U):
        st[(tag, 'T0 six orderings sum to d', a[(p[0], ())] + a[(p[1], (p[0],))] + a[(p[2], tuple(sorted(p[:2])))] == d)] += 1
    f = {u: a[(u, tuple(k for k in U if k != u))] for u in U}; p_ = {u: a[(u, ())] for u in U}
    for u, v in itertools.permutations(U, 2):
        w = [k for k in U if k not in (u, v)][0]
        st[(tag, 'T0 a_v({u}) = d - p_u - f_w', a[(v, (u,))] == d - p_[u] - f[w])] += 1
        if u < v: st[(tag, 'T0 w_uv = d - p_w - f_u - f_v', sg * linkdegT(C, (u, v), randu(rng), F) == d - p_[w] - f[u] - f[v])] += 1
    wxyz = sg * linkdegT(C, U, randu(rng), F)       # = 0 automatically if U lies in no facet
    st[(tag, 'T0 w_xyz = 2d - sum p - sum f', wxyz == 2 * d - sum(p_.values()) - sum(f.values()))] += 1
    st[(tag, '(iii) |w_xyz| <= 1', abs(wxyz) <= 1)] += 1
    st[(tag, 'all a_u(R) >= 0 (Lemma W)', min(a.values()) >= 0)] += 1
    for u in U:
        st[(tag, '(i) f_u <= d - 1', f[u] <= d - 1)] += 1
        v, w = [k for k in U if k != u]
        trip = (sg * linkdeg(C, v, randu(rng), F), sg * linkdeg(C, w, randu(rng), F), sg * linkdegT(C, (v, w), randu(rng), F))
        st[(tag, '(ii) p_u <= d', p_[u] <= d)] += 1
        st[(tag, '(ii) [p_u = d] == [pair {v,w} has (b,b,0) in C]', (p_[u] == d) == (trip == (b, b, 0)))] += 1
        if p_[u] == d: st[(tag, '(ii) cases with p_u = d: V even and v-w even', V % 2 == 0 and (v - w) % 2 == 0)] += 1
    st[(tag, 'd value', d)] += 1
    return d

for V in (7, 8, 9, 10, 11, 12):
    for trial in range(12):
        L = lift(randpts(V, rng))
        for U in [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 1, V - 2)] + [tuple(sorted(rng.sample(range(V), 3))) for _ in range(4)]:
            t0_check(L, U, 'random pts')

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

# ---------------- Section 2, step used for "Sigma p = 2" and for "same k": w_z(M) = w_z(M^(x)) = b, x at even distance from z
for V in (8, 10):
    b = (V - 3) // 2; z = 0
    for x in range(2, V - 1, 2):
        for sgn_ in (1,):
            sc = lambda C: abs(ffan(C, z, 1).sum() + ffan(tw(C, [x]), z, 1).sum())
            for C in search(V, sc, 2 * b, TL / 6):
                m1, m2 = exact_marks(C, z, ()), exact_marks(C, z, (x,)); s1 = sum(m1)
                if abs(s1) != b or sum(m2) != s1: continue
                m1 = [s1 // b * t for t in m1]; m2 = [s1 // b * t for t in m2]        # mirror if -b
                k1, k2 = pattern_k(m1), pattern_k(m2)
                st[(f'step "two extremal patterns at z differing by negating x at even distance": V={V} x-z={x}: both extremal, same k, x = gap vertex z+2+2k', k1 is not None and k1 == k2 and (z + 2 + 2 * k1) % V == x)] += 1
    # odd distance (background Theorem 2 situation, as a control that the search also finds n = 1 cases)
    x = 3; sc = lambda C: abs(ffan(C, 0, 1).sum() + ffan(tw(C, [x]), 0, 1).sum())
    for C in search(V, sc, 2 * b, TL / 6):
        m1, m2 = exact_marks(C, 0, ()), exact_marks(C, 0, (x,)); s1 = sum(m1)
        if abs(s1) != b or sum(m2) != s1: continue
        k1, k2 = pattern_k([s1 // b * t for t in m1]), pattern_k([s1 // b * t for t in m2])
        st[(f'control, odd distance 3: V={V}: patterns k and k+-1', k1 is not None and k2 is not None and abs(k1 - k2) == 1)] += 1
# ---------------- Section 2, neighbour step: w_x(M) = w_x(M^(y)) = b, y = x + 1  => patterns k = 0 and k = b (disjoint supports)
for V in (8, 10):
    b = (V - 3) // 2; x = 0; y = 1
    sc = lambda C: abs(ffan(C, x, 1).sum() + ffan(tw(C, [y]), x, 1).sum())
    for C in search(V, sc, 2 * b, TL / 2):
        m1, m2 = exact_marks(C, x, ()), exact_marks(C, x, (y,)); s1 = sum(m1)
        if abs(s1) != b or sum(m2) != s1: continue
        k1, k2 = pattern_k([s1 // b * t for t in m1]), pattern_k([s1 // b * t for t in m2])
        st[(f'step "negating the neighbour y: patterns are k=0 and k=b": V={V}', {k1, k2} == {0, b})] += 1
# ---------------- Section 2, Sigma p = 1: w_x = b in M, M^(z), M^(yz), y = x+1, z at even distance: z = x +- 2 forced
for V in (8, 10, 12):
    b = (V - 3) // 2; x = 0; y = 1
    for z in range(2, V - 1, 2):
        sc = lambda C: abs(ffan(C, x, 1).sum() + ffan(tw(C, [z]), x, 1).sum() + ffan(tw(C, [y, z]), x, 1).sum())
        n = 0; best = 0
        for C in search(V, sc, 3 * b, TL / 3):
            ms = [exact_marks(C, x, N) for N in ((), (z,), (y, z))]; s1 = sum(ms[0])
            if abs(s1) != b or any(sum(m) != s1 for m in ms): continue
            n += 1; ks = [pattern_k([s1 // b * t for t in m]) for m in ms]
            want = [0, 0, b] if z == 2 else [b, b, 0]
            st[(f'Sigma p = 1 step: V={V}, z = x{"+2" if z == 2 else "-2" if z == V - 2 else "+%d" % z}: found three maps M, M^(z), M^(yz) with w_x = +-b; patterns k =', tuple(ks), 'as the record states' if ks == want else 'NOT as stated')] += 1
        if n == 0: st[(f'Sigma p = 1 step: V={V}, z = x+{z}{" (= x-2)" if z == V - 2 else ""}: NO example with w_x = +-b in M, M^(z), M^(yz) found' + (' (as the record predicts)' if z not in (2, V - 2) else ' (search failure, not a refutation)'),)] += 1
# ---------------- Section 3: the four tetrahedron conditions on one-sided examples (affine picture)
def intetra(p, T):
    Lr = [tuple(t) + (1,) for t in T]; D = det4(Lr); out = []
    for i in range(4):
        r = list(Lr); r[i] = tuple(p) + (1,); out.append(sgn(det4(r)) * sgn(D))
    return all(o > 0 for o in out)
for V in (8, 10, 12):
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
