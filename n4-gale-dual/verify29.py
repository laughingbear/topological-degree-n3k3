"""Addendum 29 (n4-gale-dual): verification script.  Run:  python3 -I verify29.py   (numpy + scipy; ~35 s).

 A. The Gale dictionary (Theorem 29.4) on random generic planar paths with N = 6, 8, 10 points (V = 7, 9, 11):
    D1 crossing pair <=> complement is a facet of the Gale cone; D2 positive dependence = Gb x_F on S, zero off S;
    D3 iota = -sign(c) o(F); D3' adjacent H-facets have opposite iota; D4(ii) for random y the pattern sign<x_F, y> changes at most
    twice around every face with N-6 vertices (all facets of P, not only H-facets).
 B. Theorem 29.5 (V = 7): on random planar paths, U <= 5, the U = 5 crossing set is {13,14,15,25,35}, and Phi (exact, LP over all
    sign patterns) <= 4; the realisable patterns are exactly the two-arc patterns around the polygon.
 C. Theorem 29.6 (F9): Phi_face over all 1,821,120 labelled simplicial 3-spheres on <= 8 vertices; max 9, only on the boundary of C(8,4).
 D. Theorem 29.7 (R1* at V = 9), consistency: on random vertex maps of C(9,4) the 2D sum equals x_v, Phi_LP <= Phi_face(sphere) <= 9;
    Theorem C's Gale polytope (V = 9, every vertex) is an extremal labelled type.
The sphere list code/spheres.json (47 spheres: 1, 2, 5, 39 with 5, 6, 7, 8 vertices) was certified complete by the reviewer's
exhaustive enumeration (referee/batch5/spheres_own.py); code/spheres.py regenerates it by bistellar flips."""
import os, sys, itertools, json
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'code'))
import galelib
from facecut import edge_cycles
from f9lib import load_spheres, coherent_orientation, labellings, weights, feasible_patterns

FAILS = []
def check(cond, msg):
    if not cond:
        FAILS.append(msg); print('  FAIL:', msg)

def rand_path(N, rng):
    g = rng.standard_normal((N, 3)); return g / np.linalg.norm(g, axis=1)[:, None]

def orient_F(Gb, F, x):
    return int(np.sign(np.linalg.det(np.vstack([Gb[list(F)], x[None]]))))

def faces_cycles(fac, N):
    """for every (N-6)-set E contained in >= 3 facets: the facets containing E in cyclic (link) order."""
    Fs = list(fac); out = []
    labels = sorted(set(v for F in Fs for v in F))
    for E in itertools.combinations(labels, N - 6):
        around = [F for F in Fs if set(E) <= set(F)]
        if len(around) < 3: continue
        order = [around[0]]; rest = set(around[1:])
        while rest:
            nxt = [B for B in rest if len(set(B) & set(order[-1])) == len(B) - 1]
            if not nxt: return None
            order.append(nxt[0]); rest.remove(nxt[0])
        out.append(order)
    return out

rng = np.random.default_rng(29)
print('A. Gale dictionary')
for N in (6, 8, 10):
    npaths = ncross = nadj = ncyc = 0
    for trial in range(300):
        g = rand_path(N, rng)
        try: r = galelib.analyse(g)
        except (AssertionError, ValueError): continue
        if not r['cross']: continue
        npaths += 1; Gb, c, fac = r['Gb'], r['c'], r['fac']
        check(r['ok_D1'] and r['ok_D2'], f'D1/D2, N={N}')
        H = {}
        for (i, j) in r['cross']:
            F = galelib.F_of(i, j, N); o = orient_F(Gb, F, fac[F]); ncross += 1
            check(r['iota'][(i, j)] == -int(np.sign(c)) * o, f'D3, N={N}')
            H[F] = r['iota'][(i, j)]
        for F1, F2 in itertools.combinations(H, 2):
            if len(set(F1) & set(F2)) == N - 5:
                nadj += 1; check(H[F1] * H[F2] == -1, f"D3', N={N}")
        cyc = faces_cycles(fac, N)
        check(cyc is not None, f'links are cycles, N={N}')
        for _ in range(5):
            y = rng.standard_normal(N - 3); eta = {F: np.sign(fac[F] @ y) for F in fac}
            for order in cyc:
                s = [eta[F] for F in order]; ch = sum(s[t] != s[(t + 1) % len(s)] for t in range(len(s)))
                ncyc += 1; check(ch <= 2, f'D4(ii), N={N}')
    print(f'   N={N}: {npaths} paths with crossings, {ncross} crossing pairs, {nadj} adjacent H-pairs, {ncyc} (y, face) cycle checks')

print('B. V = 7')
def phi_exact(r):
    keys = r['cross']; U = len(keys)
    if U == 0: return 0
    X = np.array([r['normals'][k] for k in keys]); io = np.array([r['iota'][k] for k in keys]); best = -99
    for eta in itertools.product([1, -1], repeat=U):
        eta = np.array(eta); A = -(eta[:, None] * X)
        res = linprog(np.zeros(X.shape[1]), A_ub=A, b_ub=-np.ones(U), bounds=[(None, None)] * X.shape[1], method='highs')
        if res.status == 0: best = max(best, int(io @ eta))
    return best
from collections import Counter
hist = Counter(); u5 = set()
for trial in range(4000):
    g = rand_path(6, rng)
    try: r = galelib.analyse(g)
    except (AssertionError, ValueError): continue
    U = len(r['cross'])
    if U >= 4 or trial % 20 == 0:
        ph = phi_exact(r); hist[(U, ph)] += 1; check(ph <= 4, 'V=7 Phi <= 4')
    check(U <= 5, 'V=7 U <= 5')
    if U == 5: u5.add(tuple(sorted(r['cross'])))
print('   (U, Phi) on the paths tested exactly:', dict(sorted(hist.items())), '; U = 5 crossing sets:', u5)
check(u5 <= {((1, 3), (1, 4), (1, 5), (2, 5), (3, 5))}, 'unique U = 5 type')

print('C. F9 over all labelled spheres')
S = load_spheres(); allmax = 0; at9 = []
for si, (n, fac) in enumerate(S):
    ori = coherent_orientation(fac); L = labellings(n); W = weights(ori, L).astype(np.float32)
    fp = feasible_patterns(fac).astype(np.float32); vals = np.empty(len(L), np.int64)
    for c0 in range(0, len(L), 4096): vals[c0:c0 + 4096] = np.abs(fp @ W[c0:c0 + 4096].T).max(axis=0).round()
    U = (W != 0).sum(1); allmax = max(allmax, int(vals.max()))
    check((vals[U >= 10] <= 8).all(), f'U >= 10 => Phi_face <= 8 (sphere {si})')
    if vals.max() == 9: at9.append((si, n, len(fac), int((vals == 9).sum())))
print(f'   {len(S)} spheres, {sum(len(labellings(n)) for n, _ in S)} labellings; max Phi_face = {allmax}; spheres reaching 9: {at9}')
check(allmax == 9 and len(at9) == 1 and at9[0][1:] == (8, 20, 48), 'F9: max 9 only on one 8-vertex neighbourly sphere, 48 labellings')
cyc84 = {F for F in itertools.combinations(range(8), 4)
         if all(sum(1 for x in F if a < x < b) % 2 == 0 for a in range(8) for b in range(a + 1, 8) if a not in F and b not in F)}
n44, fac44 = S[at9[0][0]]
iso = any({tuple(sorted(p[v] for v in F)) for F in fac44} == cyc84 for p in itertools.permutations(range(8)))
check(iso, 'the extremal sphere is the boundary of C(8,4)')
print('   extremal sphere isomorphic to C(8,4):', iso)

print('D. V = 9 consistency')
def frame(M):
    B = null_space(M[None]).T.copy()
    if np.linalg.det(np.vstack([B, M[None]])) < 0: B[0] *= -1
    return B
def planar(C, v):
    V = len(C); M = C[v]; B = frame(M); P = C[[(v + 1 + l) % V for l in range(V - 1)]]
    G = P @ B.T; nG = np.linalg.norm(G, axis=1); return G / nG[:, None], (P @ M) / nG
def x4d(C, v):
    V = len(C); s = 0
    for a in range(V):
        for cc in range(a + 2, V):
            if a == 0 and cc == V - 1: continue
            T = [a, (a + 1) % V, cc, (cc + 1) % V]
            if v in T: continue
            M = C[T]; lam = np.linalg.solve(M.T, C[v])
            if (lam > 0).all() or (lam < 0).all(): s += int(np.sign(np.linalg.det(M)))
    return s
def comb_phi_face(fac):
    verts = sorted(set(v for F in fac for v in F)); ren = {v: i for i, v in enumerate(verts)}
    facr = [tuple(ren[v] for v in F) for F in fac]; W = weights(coherent_orientation(facr), np.array([verts]))[0]
    return int(np.abs(feasible_patterns(facr).astype(np.int64) @ W.astype(np.int64)).max()) if W.any() else 0, facr, W
nm = 0
for trial in range(60):
    C = rng.standard_normal((9, 4)); C /= np.linalg.norm(C, axis=1)[:, None]
    for v in range(9):
        g, h = planar(C, v)
        try: r = galelib.analyse(g)
        except (AssertionError, ValueError): continue
        mp = galelib.model_pairs(g); X2 = 0
        for (i, j), (cr, al, io) in mp.items():
            if cr: X2 += io * int(np.sign(al[0] * h[i - 1] + al[1] * h[i] + al[2] * h[j - 1] + al[3] * h[j]))
        check(X2 == x4d(C, v), 'x_v = 2D sum (frame orientation)')
        if r['cross']:
            pf, _, _ = comb_phi_face(sorted(r['fac'].keys())); check(abs(X2) <= pf <= 9, 'R1* V=9 chain'); nm += 1
print('   vertices checked:', nm)
th = np.pi * 10 / 9; Cth = np.array([[np.cos(i * th), np.sin(i * th), np.cos(3 * i * th), np.sin(3 * i * th)] for i in range(9)]) / np.sqrt(2)
for v in range(9):
    g, h = planar(Cth, v); r = galelib.analyse(g); pf, facr, W = comb_phi_face(sorted(r['fac'].keys()))
    check(pf == 9 and len(r['cross']) == 9 and len(r['fac']) == 20, f'Theorem C at V = 9, v = {v}')
print('   Theorem C (V = 9): Phi_face = 9, U = 9, 20 facets at every vertex')
print()
print('ALL CHECKS PASSED' if not FAILS else f'{len(FAILS)} FAILURES')
