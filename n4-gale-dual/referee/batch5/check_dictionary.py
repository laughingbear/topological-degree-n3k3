"""Item 1: D1, D2, D3, D3', D4(ii) numerically with own code, >= 1000 random paths at V = 7, 9, 11.
Also: (0) convention check of the 2D model against the 4D definition of x_v; (A) combinatorial completeness of the D3' slide types."""
import sys, collections, itertools, time, numpy as np
sys.path.insert(0, '/home/claude/ref5'); from ref5lib import *

# (0) 2D model conventions vs 4D x_v on random maps (sanity of my own implementation of CLAIMS section 0)
rng = np.random.default_rng(5050); bad0 = 0; n0 = 0
for V in (7, 9):
    for t in range(60):
        C = unit(rng.standard_normal((V, 4)))
        for v in range(V):
            g, h = planar_data(C, v); tab = pair_table(g)
            X = 0
            for p, d in tab.items():
                if d['cross']:
                    i, j = p; ell = d['alpha'] @ h[[i - 1, i, j - 1, j]]; X += d['iota'] * int(np.sign(ell))
            xv, U4 = x_v_4d(C, v); n0 += 1
            U2 = sum(d['cross'] for d in tab.values())
            if xv != X or U4 != U2: bad0 += 1
print(f'(0) 2D model vs 4D x_v: {n0} vertices, mismatches {bad0}')

# (A) combinatorial: adjacency of H-sets, slide types and parity counts, all N = 6..16
for N in range(6, 17, 2):
    Hs = {F_of(i, j, N): (i, j) for (i, j) in pairs(N)}
    types = collections.Counter(); bad = 0
    for A, B in itertools.combinations(Hs, 2):
        R = set(A) & set(B)
        if len(R) != N - 5: continue
        pa, pb = Hs[A], Hs[B]; u = (set(A) - R).pop(); u2 = (set(B) - R).pop()
        di, dj = abs(pa[0] - pb[0]), abs(pa[1] - pb[1]); types[(di, dj)] += 1
        if (di, dj) == (1, 1) and not (pa[1] - pa[0] == 2 and pb[1] - pb[0] == 2): bad += 1   # block shift only for adjacent dominoes
        if (sum(1 for r in R if r > u) - sum(1 for r in R if r > u2)) % 2: bad += 1
    print(f'(A) N={N}: {len(Hs)} H-sets, adjacent H-pairs by type (|di|,|dj|) {dict(types)}, violations {bad}')

# (1) numerics
for V in (7, 9, 11):
    N = V - 1; rng = np.random.default_rng(100 + V); t0 = time.time()
    cnt = collections.Counter(); fails = collections.Counter(); nP = collections.Counter(); adjtypes = collections.Counter()
    worst_res = 0; worst_lam = 0; nfac_hist = collections.Counter(); npaths = 0; n_with_cross = 0
    d4_checked = 0; d4_bad = 0; nonpointed_with_cross = 0; nonconvex_links = 0
    genericity_bad = 0; ncyc = 0
    while npaths < 1000:
        g = rand_path(N, rng, ['uniform', 'walk', 'walk'][npaths % 3], step=[0.9, 0.6][npaths % 2])
        if min_minor(g) < 1e-6: continue
        npaths += 1
        r = analyse(g)
        worst_res = max(worst_res, r['identity_residual']); worst_lam = max(worst_lam, r['lam_ratio_err'])
        # genericity <=> all (N-3)-subsets of Gale rows are bases
        if min(abs(np.linalg.det(r['Gb'][list(T), :])) for T in itertools.combinations(range(N), N - 3)) < 1e-9: genericity_bad += 1
        for key in ('D1', 'D2', 'D3'):
            if not r[key]: fails[key] += 1
        U = len(r['cross']); cnt[U] += 1
        if U:
            n_with_cross += 1; nP[len(r['vertices_P'])] += 1; nfac_hist[len(r['fac'])] += 1
            # pointed & full-dimensional: there is x with <gb_l, x> > 0 for all l (LP) and Gb has rank N-3
            Gb = r['Gb']
            if not realisable([Gb[l] for l in range(N)], [1] * N) or np.linalg.matrix_rank(Gb) != N - 3: nonpointed_with_cross += 1
            for a in adjacent_H_pairs(r):
                adjtypes[(a['type'], a['prod'])] += 1
                if not a['parity_equal'] or a['o_prod'] != -1: fails["D3'"] += 1
            # D4(ii): visibility pattern of a random y on ALL facets has <= 2 changes around every (N-6)-face link
            cyc = link_cycles(r['fac'], N)
            if cyc is None: nonconvex_links += 1; continue
            ncyc += len(cyc)
            Fs = list(r['fac']); X = np.array([r['fac'][F] for F in Fs]); idx = {F: t for t, F in enumerate(Fs)}
            for _ in range(5):
                y = rng.standard_normal(N - 3); vals = X @ y
                if np.abs(vals).min() < 1e-9: continue
                eta = np.sign(vals); d4_checked += 1
                for E, c in cyc:
                    if changes_around([eta[idx[F]] for F in c]) > 2: d4_bad += 1; break
    print(f'\nV={V} (N={N}): {npaths} paths, {n_with_cross} with a crossing; U histogram {dict(sorted(cnt.items()))}')
    print(f'  Plucker identity worst residual {worst_res:.2e}; genericity<=>Gale bases failures {genericity_bad}')
    print(f'  D1 failures {fails["D1"]}, D2 failures {fails["D2"]} (worst lambda/alpha ratio spread {worst_lam:.1e}), D3 failures {fails["D3"]}')
    print(f'  cone not pointed/full-dim although a pair crosses: {nonpointed_with_cross}')
    print(f'  #vertices of P (paths with a crossing): {dict(sorted(nP.items()))};  #facets of P: {dict(sorted(nfac_hist.items()))}')
    print(f"  D3': adjacent H-facet pairs by ((|di|,|dj|), iota product): {dict(sorted(adjtypes.items()))}; failures {fails[chr(68)+'3'+chr(39)]}")
    print(f'  D4(ii): {d4_checked} random visibility patterns, {ncyc} link cycles total, patterns with >2 changes around some link: {d4_bad}; links not cycles: {nonconvex_links}')
    print(f'  time {time.time() - t0:.0f}s')
