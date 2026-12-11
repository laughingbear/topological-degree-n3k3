"""Item 4: record 4 sections 1, 2, 5 reproduced with own code.
  section 1: max x_v by (V, r), r = number of equator crossings of pi w.r.t. C_v^perp.
  section 2: parity split X_even / X_odd / U_even / U_odd.
  section 5: height probes -- EXACT max over heights Phi(gamma) by LP over sign patterns (plus hierarchical values),
             and U, for the table rows and for every vertex of several V = 9 maps.
The 57-map set = package maps without the three p350redo maps (as in p351lib.all_maps)."""
import sys, time, itertools, numpy as np
from scipy.optimize import linprog
sys.path.insert(0, '/home/claude/ref')
from ref4lib import *
from model2d import *
from maps4 import package_maps

def equator_crossings(C, v):
    V = len(C); order = [(v + 1 + l) % V for l in range(V - 1)]
    h = C[order] @ C[v]; s = np.sign(h)
    runs = []; cur = 1
    for a in range(1, len(s)):
        if s[a] == s[a - 1]: cur += 1
        else: runs.append(cur); cur = 1
    runs.append(cur)
    return int((s[1:] != s[:-1]).sum()), runs

def realisable(tab, keys, eta):
    """is there h with eta_ij * ell_ij(h) > 0 for all crossing pairs?  (LP: eta*ell >= 1, homogeneous)"""
    n1 = max(max(k_) for k_ in keys) + 1
    A = [];
    for (i, j), e in zip(keys, eta):
        al = tab[(i, j)][1]; row = np.zeros(n1)
        row[i - 1] += al[0]; row[i] += al[1]; row[j - 1] += al[2]; row[j] += al[3]
        A.append(-e * row)                     # -e*ell <= -1
    A = np.array(A); b = -np.ones(len(A))
    res = linprog(np.zeros(n1), A_ub=A, b_ub=b, bounds=[(None, None)] * n1, method='highs')
    return res.status == 0, (res.x if res.status == 0 else None)

def Phi_exact(tab, max_flips=6):
    """max_h X = U - 2 m*, m* = min number of crossing pairs whose eta differs from iota in a realisable pattern.
    Returns (Phi, m*, h witness, U).  (Phi for the opposite sign: flip all -> same by symmetry h -> -h.)"""
    keys = [k_ for k_, t in tab.items() if t[0]]; iota = np.array([tab[k_][2] for k_ in keys]); U = len(keys)
    if U == 0: return 0, 0, np.zeros(max(max(k_) for k_ in tab) + 1), 0
    for m in range(0, min(max_flips, U) + 1):
        for flip in itertools.combinations(range(U), m):
            eta = iota.copy(); eta[list(flip)] *= -1
            ok, h = realisable(tab, keys, eta)
            if ok: return U - 2 * m, m, h, U
    return None, None, None, U

def hier_values(tab, n1, allorders=True, rng=None, cap=60000):
    path = sum(abs(x) for x in S_by_order(tab, list(range(n1))).values())
    if allorders and n1 <= 8:
        best = max(sum(abs(x) for x in S_by_order(tab, o).values()) for o in itertools.permutations(range(n1)))
    else:
        best = max(sum(abs(x) for x in S_by_order(tab, tuple(rng.permutation(n1))).values()) for _ in range(cap))
    return path, best

if __name__ == '__main__':
    t0 = time.time()
    maps = [(n, C) for n, C in package_maps() if not n.startswith('p350redo')]
    print('maps', len(maps))
    # ---------- section 1 and 2 tables ----------
    best_r = {}; par = {}; Umax = {}; nvert = 0
    rows_by_name = {}
    for name, C in maps:
        C, d = orient(C); V = len(C); k = (V - 3) // 2
        s, Minv, _ = signs_and_inv(C)
        for v in range(V):
            vr = vertex_raw(C, v, s, Minv); x = vr['x']; nvert += 1
            r, runs = equator_crossings(C, v)
            key = (V, r)
            if x > best_r.get(key, (-99,))[0]: best_r[key] = (x, name, d, runs)
            gt = raw_pairs_4d(C, v)
            Xe = sum(st for (i, j), (st, hit) in gt.items() if hit and (j - i) % 2 == 0)
            Xo = sum(st for (i, j), (st, hit) in gt.items() if hit and (j - i) % 2 == 1)
            Ue = sum(1 for (i, j), (st, hit) in gt.items() if hit and (j - i) % 2 == 0)
            Uo = sum(1 for (i, j), (st, hit) in gt.items() if hit and (j - i) % 2 == 1)
            assert Xe + Xo == x
            P = par.setdefault(V, dict(x=-99, Xe=-99, Xo=-99, Xe_min=99, Xo_min=99, Ue=-1, Uo=-1))
            P['x'] = max(P['x'], x); P['Xe'] = max(P['Xe'], Xe); P['Xo'] = max(P['Xo'], Xo)
            P['Xe_min'] = min(P['Xe_min'], Xe); P['Xo_min'] = min(P['Xo_min'], Xo); P['Ue'] = max(P['Ue'], Ue); P['Uo'] = max(P['Uo'], Uo)
            U = Ue + Uo
            if U > Umax.get(V, (-1,))[0]: Umax[V] = (U, name, v)
            rows_by_name[(name, v)] = dict(x=x, U=U, r=r, Xe=Xe, Xo=Xo)
    print('vertices', nvert)
    print('\n== section 1: max x by (V, r) [own code] ==')
    for (V, r) in sorted(best_r):
        k = (V - 3) // 2; x, name, d, runs = best_r[(V, r)]
        print(f'V={V:2d} r={r:2d} max_x={x:2d} k^2={k*k:2d} k+r(k-1)/2={k + r*(k-1)/2:5.1f}  ({name[:42]}, deg {d}, runs {runs})')
    print('\n  r = 2k-2 / 2k-1 / 2k / 2k+1 maxima per V:')
    for V in sorted(set(V for V, r in best_r)):
        k = (V - 3) // 2
        print(f'  V={V}: k^2={k*k}', {r: best_r.get((V, r), ('-',))[0] for r in (2 * k - 2, 2 * k - 1, 2 * k, 2 * k + 1)})
    print('\n== section 2: parity split [own code] ==')
    print('V k k^2 | max x  max Xeven  max Xodd  min Xeven  min Xodd | max Ueven  max Uodd')
    for V in sorted(par):
        k = (V - 3) // 2; P = par[V]
        print(V, k, k * k, '|', P['x'], P['Xe'], P['Xo'], P['Xe_min'], P['Xo_min'], '|', P['Ue'], P['Uo'])
    print('tight mixed maps:', {n: rows_by_name[(n, v)] for (n, v) in rows_by_name if n.startswith('run1/maxex') and rows_by_name[(n, v)]['x'] == ((len(dict(maps)[n]) - 3) // 2) ** 2})
    print('\n== ucount: max U per V [own code] ==')
    for V in sorted(Umax): print(V, 'k^2', ((V - 3) // 2) ** 2, 'max U', Umax[V])

    # ---------- section 5: exact height maxima ----------
    print('\n== section 5: EXACT max over heights (LP over sign patterns), U, hierarchical path / all-orders ==')
    M = dict(maps)
    rows = [('thmC9', [0]), ('run1/maxex_V9_atDsum_random_s347008.npy', [0, 3, 5]),
            ('batch3-review-2026-12-10__code__p339__flat_V9_random_s13.npy', [0, 4]),
            ('p343__V9_nearext_p339.npy', [5]), ('thmC11', [0]),
            ('batch3-review-2026-12-10__code__p339__flat_V11_random_s3.npy', [9]),
            ('run1/maxex_V11_atDsum_random_s347020.npy', [0, 2, 7])]
    rng = np.random.default_rng(7)
    print('claimed table: thmC9 v0: U9 max9 hier 9/9 | maxex_V9 v0/3/5: U 7/8/8, max 7/8/8, hier 7/7,8/8,6/8 | p339 flat_V9_s13 v0/4: U 9/5, max 7/5, hier 3/5,3/5 | p343 V9 nearext v5: U13 max7 | thmC11 v0: U16 max16 hier 16/16 | p339 flat_V11_s3 v9: U13 max11')
    for name, vs in rows:
        C = M[name]; V = len(C); k = (V - 3) // 2; n1 = V - 1
        for v in vs:
            g, h, B, Mv = planar_data(C, v); tab = pair_table(g)
            x0 = vertex_raw(C, v)['x']
            Phi, mstar, hw, U = Phi_exact(tab, max_flips=5)
            # verify the witness in 4D
            if hw is not None:
                Cw = build(g, hw, B, Mv); x4 = vertex_raw(Cw, 0)['x']; assert x4 == Phi, (x4, Phi)
            hp, hall = hier_values(tab, n1, allorders=True, rng=rng)
            print(f'{name[:44]:44s} v={v} V={V} k^2={k*k:2d} x0={x0:3d} U={U:2d}  EXACT max_h X = {Phi} (pairs flipped {mstar})  hier path {hp} / all-orders {hall}', flush=True)
    # every vertex of some V=9 maps: exact Phi, to see how often Phi = U and whether Phi ever exceeds k^2
    print('\n  exact Phi at every vertex of all V = 9 maps:')
    cnt = dict(total=0, PhiU=0, over=0)
    for name, C in maps:
        if len(C) != 9: continue
        V = 9; k = 3
        out = []
        for v in range(V):
            g, h, B, Mv = planar_data(C, v); tab = pair_table(g)
            Phi, mstar, hw, U = Phi_exact(tab, max_flips=4)
            out.append((U, Phi)); cnt['total'] += 1; cnt['PhiU'] += (Phi == U); cnt['over'] += (Phi is not None and Phi > 9)
        print(f'  {name[:50]:50s} (U, Phi) per vertex: {out}')
    print('  summary:', cnt, f'  {time.time()-t0:.0f}s')
