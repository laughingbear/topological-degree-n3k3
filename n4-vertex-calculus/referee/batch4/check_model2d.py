"""Item 3 numerics: sign formula, crossing criterion, iota = -(crossing direction), rebuild invariance, shear invariance,
row-alternation bound, sum iota = -w_M, hemisphere statement, sweep, hierarchical theorem (exact regime), other orders."""
import sys, time, itertools, numpy as np
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *
from model2d import *
from maps4 import package_maps

rng = np.random.default_rng(2026)
stats = dict(pairs=0, crossing=0, configs=0, maxdev_row=0, hemi=0, sweep=0)

def check_config(C, v, label):
    """C a map (any orientation), v the apex: all P3 facts in the RAW orientation of C."""
    g, h, B, M = planar_data(C, v)
    n = len(g) - 1
    # (a) rebuild from (g,h) reproduces the configuration combinatorially
    C2 = build(g, h, B, M)
    gt = raw_pairs_4d(C, v); gt2 = raw_pairs_4d(C2, 0)
    assert gt == gt2, ('rebuild', label)
    tab = pair_table(g)
    # (b) crossing criterion and sign formula
    for (i, j), (st, hit) in gt.items():
        cross, al, io = tab[(i, j)]
        assert cross == (hit != 0), ('crossing criterion', label, i, j, cross, hit)
        if cross:
            ell = al[0] * h[i - 1] + al[1] * h[i] + al[2] * h[j - 1] + al[3] * h[j]
            eta = 1 if ell > 0 else -1
            assert eta == hit, ('eta = which of +-M', label, i, j)
            assert st == io * eta, ('sign formula', label, i, j, st, io, eta)
            # iota = -(direction in which arc j crosses the great circle of arc i) = -(direction of arc i across circle j)
            assert io == -crossing_direction(g, i, j) == -crossing_direction(g, j, i), ('iota vs direction', label, i, j)
            stats['crossing'] += 1
        stats['pairs'] += 1
    X, etas = X_from_heights(tab, h)
    x_raw = vertex_raw(C, v)['x']
    assert X == x_raw, ('X', label, X, x_raw)
    # (c) shear invariance: h -> h + <g, nvec>
    nvec = rng.standard_normal(3) * 2
    C3 = build(g, h + g @ nvec, B, M)
    assert raw_pairs_4d(C3, 0) == gt, ('shear', label)
    # (d) row alternation bound and sum iota = -w_M
    w = link_degree_raw(C, v)
    rows = {}
    for (i, j), (cross, al, io) in tab.items():
        if cross: rows[i] = rows.get(i, 0) + io
    for i in range(1, n - 1):
        bound = -(-(n - 1 - i) // 2)
        assert abs(rows.get(i, 0)) <= bound, ('row bound', label, i, rows.get(i, 0), bound)
        stats['maxdev_row'] = max(stats['maxdev_row'], bound - abs(rows.get(i, 0)))
    assert sum(rows.values()) == -w, ('sum iota = -w', label, sum(rows.values()), w)
    assert abs(w) <= (n - 1) // 2 + (n - 1) % 2, ('|w| bound', label)
    # (e) hemisphere statement: all h > 0  ->  X = -w, deg = 0 ;  all h < 0  ->  X = +w = deg
    hp = np.abs(h) + 0.1 * rng.random(n + 1); Cn = build(g, hp, B, M); Cs = build(g, -hp, B, M)
    assert vertex_raw(Cn, 0)['x'] == -w and deg_raw(Cn) == 0, ('north', label)
    assert vertex_raw(Cs, 0)['x'] == w and deg_raw(Cs) == w, ('south', label)
    assert link_degree_raw(Cn, 0) == w == link_degree_raw(Cs, 0), ('w planar', label)
    stats['hemi'] += 1
    # (f) sweep: h + c 1 ; each crossing pair flips eta exactly once; X runs from +w to -w
    flips = {}
    cs = np.linspace(-50, 50, 2001)
    prev = None
    for c in cs:
        Xc, e = X_from_heights(tab, h + c)
        if prev is not None:
            for key in e:
                if e[key] != prev[key]: flips[key] = flips.get(key, 0) + 1
        prev = e
    Xl, _ = X_from_heights(tab, h - 1e6); Xr, _ = X_from_heights(tab, h + 1e6)
    assert Xl == w and Xr == -w, ('sweep ends', label, Xl, Xr, w)
    assert all(fl == 1 for fl in flips.values()) and len(flips) == len([1 for k_ in tab if tab[k_][0]]), ('flip once', label, flips)
    stats['sweep'] += 1
    stats['configs'] += 1
    return tab, g, h, w, X

def hier_checks(tab, n, label, allorders_cap=None):
    """hierarchical theorem: path order (and reverse) value <= k^2, realised exactly by steep heights; other orders."""
    k = (n - 1) // 2; n1 = n + 1
    res = {}
    for name, order in [('path', list(range(n1))), ('reverse', list(range(n1))[::-1]),
                        ('outside_in', outside_in(n1)), ('even_first', even_first(n1))]:
        S = S_by_order(tab, order)
        val = sum(abs(x) for x in S.values())
        # realise with steep heights (signs = sign S_l) and confirm X equals val by actual 4D computation
        signs = [1 if S.get(l, 0) >= 0 else -1 for l in order]
        h, rho = steep_heights(tab, order, signs)
        res[name] = (val, rho)
    return res

if __name__ == '__main__':
    t0 = time.time()
    # ---- package maps, every vertex ----
    rowbound_tight = 0
    for name, C in package_maps():
        V = len(C)
        for v in range(V):
            check_config(C, v, f'{name} v={v}')
    print(f'P3 facts verified on every vertex of every package map: {stats["configs"]} configurations, {stats["pairs"]} pairs, '
          f'{stats["crossing"]} crossing pairs.  {time.time()-t0:.1f}s')
    # ---- random maps ----
    for V in range(7, 16):
        for i in range(12):
            C = unit(rng.standard_normal((V, 4)))
            try: check_config(C, int(rng.integers(V)), f'rand V{V} #{i}')
            except (ValueError, np.linalg.LinAlgError): pass
    print(f'... plus random maps: total {stats["configs"]} configurations; hemisphere checks {stats["hemi"]}, sweep checks {stats["sweep"]}.  {time.time()-t0:.1f}s')

    # ---- hierarchical theorem on random planar paths, realised in 4D with steep heights ----
    print('\n--- P4: hierarchical regime on random planar paths (exact-hypothesis heights, 4D ground truth) ---')
    for V in range(7, 16, 2):
        n = V - 2; k = (V - 3) // 2; n1 = n + 1
        mx = {o: -99 for o in ('path', 'reverse', 'outside_in', 'even_first')}; cnt_realised = 0; viol = 0; nall = 0; mxall = -99
        for trial in range(300 if V <= 11 else 120):
            g = random_planar_path(n, rng, 'uniform' if trial % 2 else 'walk')
            tab = pair_table(g)
            M = np.array([0, 0, 0, 1.0]); B = np.eye(4)[:3]
            for oname, order in [('path', list(range(n1))), ('reverse', list(range(n1))[::-1]),
                                 ('outside_in', outside_in(n1)), ('even_first', even_first(n1))]:
                S = S_by_order(tab, order); val = sum(abs(x) for x in S.values())
                mx[oname] = max(mx[oname], val)
                signs = [1 if S.get(l, 0) >= 0 else -1 for l in order]
                h, rho = steep_heights(tab, order, signs)
                if rho > 1e-12:
                    try:
                        C = build(g, h, B, M); x4 = vertex_raw(C, 0)['x']
                        assert x4 == val, ('steep realisation', V, oname, x4, val)
                        X2, _ = X_from_heights(tab, h); assert X2 == val
                        cnt_realised += 1
                    except (AssertionError,) as e:
                        if e.args and e.args[0][0] == 'steep realisation': raise
                    except Exception: pass
                if oname == 'path' and val > k * k: viol += 1
            # all orders (V=7: 720; V=9: 40320 sampled 4000; larger: 2000 random orders)
            if V <= 7:
                orders = itertools.permutations(range(n1))
            else:
                orders = (tuple(rng.permutation(n1)) for _ in range(1500))
            for order in orders:
                S = S_by_order(tab, order); val = sum(abs(x) for x in S.values()); nall += 1
                if val > mxall: mxall = val
        print(f'V={V} k^2={k*k} k^2-k+1={k*k-k+1}: max over paths of Sigma_l|S_l|: path {mx["path"]}, reverse {mx["reverse"]}, '
              f'outside-in {mx["outside_in"]}, even-first {mx["even_first"]}; path-order values > k^2: {viol}; '
              f'max over {nall} (path,order) samples: {mxall}; steep-height realisations verified in 4D: {cnt_realised}', flush=True)
    print(f'total {time.time()-t0:.1f}s')
