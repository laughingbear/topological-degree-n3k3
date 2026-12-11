"""Item 2: Theorem T7 (R1* at V = 7).
(a) exhaustive combinatorial check: over ALL cycles (polygons) on subsets of {0..5} with >= 3 vertices, |E(P) cap H| <= 5, and = 5 only for
    the hexagon 1-0-3-2-5-4 with crossing set {13,14,15,25,35}; also: on that hexagon the five H-edges are consecutive.
(b) numerics: random V = 7 paths: U histogram, U = 5 types and their iota (alternation), exact Phi (LP), and the two-arc
    characterisation of LP-realisable patterns (for all paths with U >= 3: all 2^U patterns).
(c) the (U, Phi) table, incl. that Phi = 4 occurs only with U = 4."""
import sys, collections, itertools, time, numpy as np
sys.path.insert(0, '/home/claude/ref5'); from ref5lib import *
N = 6
H = {F_of(i, j, N): (i, j) for (i, j) in pairs(N)}
print('H-edges (label pair -> arc pair):', {''.join(map(str, F)): p for F, p in H.items()})

# (a) exhaustive over polygons = cyclic orders of subsets
maxU = 0; U5 = []
for m in range(3, 7):
    for verts in itertools.combinations(range(6), m):
        v0 = verts[0]
        for perm in itertools.permutations(verts[1:]):
            cyc = (v0,) + perm
            if m > 2 and perm[0] > perm[-1]: continue      # each undirected cycle once
            edges = [tuple(sorted((cyc[t], cyc[(t + 1) % m]))) for t in range(m)]
            He = [e for e in edges if e in H]; U = len(He); maxU = max(maxU, U)
            if U >= 5:
                # consecutive? the H-edges form a path along the cycle iff the non-H edges are contiguous
                isH = [e in H for e in edges]; runs = changes_around(isH)
                U5.append((cyc, sorted(H[e] for e in He), 'consecutive' if runs <= 2 else 'not consecutive'))
print(f'(a) max |E(P) cap H| over all polygons on subsets of {{0..5}}: {maxU}; polygons with 5: {U5}')

# (b) numerics
rng = np.random.default_rng(777); t0 = time.time()
hist = collections.Counter(); types = collections.Counter(); arc = collections.Counter(); npaths = 0; U5paths = 0
while npaths < 6000:
    g = rand_path(N, rng, 'uniform' if npaths % 2 else 'walk', step=0.9)
    if min_minor(g) < 1e-7: continue
    npaths += 1; r = analyse(g); U = len(r['cross'])
    assert r['D1'] and r['D2'] and r['D3']
    phi, _ = phi_lp(r); hist[(U, phi)] += 1
    if U >= 5:
        U5paths += 1
        types[(tuple(r['cross']), tuple(r['iota'][p] for p in r['cross']))] += 1
    if U >= 3:
        # two-arc test: eta (on crossing edges) extends to a +-1 colouring of the polygon's edges with <= 2 changes around
        Fs = list(r['fac']); cyc = link_cycles(r['fac'], N); assert cyc is not None and len(cyc) == 1
        order = cyc[0][1]; pos = {F: t for t, F in enumerate(order)}; m = len(order)
        crossF = [F_of(*p, N) for p in r['cross']]; normals = [r['normals'][p] for p in r['cross']]
        for eta in itertools.product([1, -1], repeat=U):
            lp = realisable(normals, eta)
            two_arc = False
            for full in itertools.product([1, -1], repeat=m):
                if all(full[pos[F]] == e for F, e in zip(crossF, eta)) and changes_around(full) <= 2: two_arc = True; break
            arc[(lp, two_arc)] += 1
print(f'(b) {npaths} random paths ({time.time() - t0:.0f}s); (U, Phi) histogram: {dict(sorted(hist.items()))}')
print(f'    U >= 5 paths: {U5paths}; types (crossing set, iota): {dict(types)}')
print(f'    (LP-realisable, two-arc) counts over all patterns of paths with U >= 3: {dict(arc)}')
print(f'    max Phi = {max(p for (U, p) in hist)}; Phi = 4 only at U = {sorted(set(U for (U, p) in hist if p == 4))}; Phi at U = 5: {sorted(set(p for (U, p) in hist if U == 5))}')
# Theorem C control at V = 7
C = thmC(7); vals = []
for v in range(7):
    g, h = planar_data(C, v); r = analyse(g); vals.append((len(r['cross']), phi_lp(r)[0], x_v_4d(C, v)[0]))
print('    Theorem C V=7: (U, Phi_LP, x_v) per vertex:', vals)
