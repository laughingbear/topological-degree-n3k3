"""Core checks: L1 identity, L2 link-degree bound + crossing formula, L3 parity bounds, R1 arithmetic, N3 lune bound,
E5/E6/N2 fx vectors and Theorem C vertex structure.  Own implementation (mylib)."""
import sys, numpy as np, time
sys.path.insert(0, '/home/claude/ref'); from mylib import *
PK = '/home/claude/pkg/batch3-review-2026-12-10/code/'
MAPS17 = ['p339/flat_V9_random_s1_or', 'p339/flat_V11_random_s3_or', 'p339/flat_V13_random_s5_or', 'p339/flat_V15_anneal_s24_or',
          'p339/flat_V17_resume_s42_or', 'p339/flat_V19_resume_s61_or', 'p337/v3_V13_s31_dmin14', 'p337/v2_V13_s12_thmc',
          'p343/V11_nearext_p339_or', 'p344/V11_s601', 'p344/V11_s602', 'p344/V11_s603_fromCE', 'p344/V13_s604', 'p344/V13_s605',
          'p344/V15_s606', 'p344/V15_s607', 'p344/V17_s608', 'p341/adv_V19_s504']
rng = np.random.default_rng(31415)

def full_vertex_table(C):
    V = len(C); d = degree(C); s = signs(C); k = (V - 3) // 2; h = h_of(V)
    out = []
    for v in range(V):
        st = vertex_stats(C, v)
        w = link_degree(C, v, rng=rng); cc, dirs = crossing_count(C, v)
        # alternation of crossing directions along the path
        alt = all(dirs[i] != dirs[i + 1] for i in range(len(dirs) - 1))
        # L3 bounds per row
        viol3 = 0; lune_exc = []
        for a in range(V):
            i = position_in_row(V, a, v)
            if i is None: continue
            bnd = k if i % 2 == 0 else k - 1
            if V % 2 == 0: bnd = (h if i % 2 == 0 else h - 1)   # even V: not claimed; recorded for information
            if st['sig_m'][a] > bnd or st['sig_p'][a] > bnd: viol3 += 1
            lune_exc.append(st['sig_p'][a] + st['sig_m'][a] - bnd)
        out.append(dict(v=v, w=w, cc=cc, alt=alt, viol3=viol3, lune_max=max(lune_exc), lune_over=sum(x > 0 for x in lune_exc),
                        sum_sig_m=int(st['sig_m'].sum()), sum_sig_p=int(st['sig_p'].sum()), **st))
    return d, s, k, out

# ---------- L1/L2/L3 on random maps ----------
print("== random maps: L1 identity, |w_v| bound, crossing formula, alternation, L3")
tot_v = 0; bad1 = 0; badw = 0; badcc = 0; badalt = 0; bad3 = 0; badcor = 0; baddelta = 0; nmaps = 0
maxw = {}
for V in (7, 8, 9, 10, 11, 12, 13, 15):
    for _ in range(16 if V < 13 else 10):
        C = random_map(V, rng); nmaps += 1
        d, s, k, tab = full_vertex_table(C)
        bnd_w = (V - 3) // 2 if V % 2 else (V - 4) // 2
        for r in tab:
            tot_v += 1
            bad1 += (r['fixP'] - r['fixQ'] + r['w'] != 2 * d)
            badcor += (r['Pp'] - r['Qp'] != d - r['w'])
            badw += (abs(r['w']) > bnd_w); badcc += (abs(r['cc']) != abs(r['w'])); badalt += (not r['alt']); bad3 += r['viol3']
            maxw[V] = max(maxw.get(V, 0), abs(r['w']))
            if _ < 3:   # delta-independence: 8 random deltas
                ws = {link_degree(C, r['v'], rng=rng) for _ in range(8)}
                baddelta += (len(ws) != 1)
print(f"  maps {nmaps}, vertices {tot_v}: identity failures {bad1}; corollary P+-Q+ = deg-w_v failures {badcor};"
      f" |w_v| > bound failures {badw}; |cc| != |w_v| {badcc}; alternation failures {badalt}; L3 violations {bad3};"
      f" delta-dependence {baddelta}")
print(f"  max |w_v| seen per V (bound odd: k, even: (V-4)/2): {maxw}")

# ---------- package maps ----------
print("== package maps (17) + Theorem C")
agg = dict(vert=0, bad1=0, badcc=0, badalt=0, bad3=0, badw=0)
for name in MAPS17:
    C = orient(np.load(PK + name + '.npy')); V = len(C)
    d, s, k, tab = full_vertex_table(C)
    fx = [r['fx'] for r in tab]; w = [r['w'] for r in tab]; q = int((s < 0).sum())
    agg['vert'] += V
    agg['bad1'] += sum(r['fixP'] - r['fixQ'] + r['w'] != 2 * d for r in tab)
    agg['badcc'] += sum(abs(r['cc']) != abs(r['w']) for r in tab); agg['badalt'] += sum(not r['alt'] for r in tab)
    agg['bad3'] += sum(r['viol3'] for r in tab); agg['badw'] += sum(abs(r['w']) > k for r in tab)
    lune = max(r['lune_max'] for r in tab); lune_over = sum(r['lune_over'] for r in tab)
    s2 = all(r['sum_sig_m'] == 2 * d for r in tab)
    print(f"  {name:32s} V={V:2d} deg={d:2d} (D={D_of(V):2d}) q={q:3d} slack={V*k-4*d:2d} | fx={fx} min fx={min(fx)} sum fx={sum(fx)}"
          f" | w_v={w} max|w|={max(map(abs,w))} (k={k}) | lune excess max {lune:+d}, rows over {lune_over} | sum_e sig- = 2deg: {s2}"
          f" | fixP-fixQ max {max(r['fixP']-r['fixQ'] for r in tab)} vs k^2={k*k}")
print(f"  totals over {agg['vert']} vertices: identity fails {agg['bad1']}, |cc|!=|w| {agg['badcc']}, alternation fails {agg['badalt']},"
      f" L3 violations {agg['bad3']}, |w_v|>k {agg['badw']}")
for V in (9, 11, 13, 15, 17):
    C = unit(thmC(V)); d, s, k, tab = full_vertex_table(C)
    pat_ok = True
    for r in tab:
        v = r['v']
        for a in range(V):
            i = position_in_row(V, a, v)
            if i is None: continue
            sm, sp, wf = r['sig_m'][a], r['sig_p'][a], r['WfixP'][a]
            if i % 2 == 0: pat_ok &= (sm == k and sp == 0 and wf == k)
            else: pat_ok &= (sp == k - 1 and sm == 0 and wf == k - 1)
    print(f"  ThmC V={V}: deg={d}=D {d==D_of(V)}; w_v all = k: {all(r['w']==k for r in tab)}; fixQ all 0: {all(r['fixQ']==0 for r in tab)};"
          f" fx all 0: {all(r['fx']==0 for r in tab)}; deficit' all k: {all(r['deficit']==k for r in tab)}; parity pattern: {pat_ok};"
          f" fixP-fixQ = {set(r['fixP']-r['fixQ'] for r in tab)} (k^2+k-w = {k*k})"
          f" lune: equality in every row {all(r['lune_max']==0 and r['lune_over']==0 for r in tab)}")

# ---------- R1: is deg <= D equivalent to fixP - fixQ <= k^2 ? ----------
print("== R1: fixP - fixQ vs k^2 on maps with deg <= D")
for name in MAPS17:
    C = orient(np.load(PK + name + '.npy')); V = len(C); d, s, k, tab = full_vertex_table(C)
    over = [(r['v'], r['fixP'] - r['fixQ'], r['w']) for r in tab if r['fixP'] - r['fixQ'] > k * k]
    if over: print(f"  {name}: deg={d} <= D={D_of(V)} but fixP-fixQ > k^2={k*k} at vertices (v, fixP-fixQ, w_v): {over}")
