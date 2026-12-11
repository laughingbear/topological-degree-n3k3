"""Item 3: N1, N2 on the stored V = 9 maps (own loader of the package data, own projection, own Phi_LP / Phi_conn / Phi_face).
Also tallies the authors' climbed-path json files (data only) and recomputes their 'neq' examples with own code."""
import sys, os, json, glob, collections, time, numpy as np
sys.path.insert(0, '/home/claude/ref5'); from ref5lib import *
PKG = '/home/claude/pkg/batch5-review-2026-12-10/code'
B4 = os.path.join(PKG, 'batch4-review-2026-12-10', 'code')

def load_maps():
    maps = []; base = os.path.join(B4, 'p347')
    d = np.load(os.path.join(base, 'start_maps.npz'), allow_pickle=False)
    for k in d.keys(): maps.append((k, unit(d[k])))
    for fn in ['start_maps_selected.json', 'start_maps_V15_V17.json']:
        J = json.load(open(os.path.join(base, fn)))
        for key, lst in J.items():
            a = np.array(lst, float)
            if a.ndim == 3:
                for i, m in enumerate(a): maps.append((f'{fn}:{key}:{i}', unit(m)))
            else: maps.append((f'{fn}:{key}', unit(a)))
    for sub in ['run1', 'run2']:
        dd = os.path.join(base, sub)
        for fn in sorted(os.listdir(dd)):
            if fn.endswith('.npy'): maps.append((f'{sub}/{fn}', unit(np.load(os.path.join(dd, fn), allow_pickle=False))))
    for V in [7, 9, 11, 13, 15, 17]: maps.append((f'thmC{V}', thmC(V)))
    for V, sd in [(9, 3509), (11, 35011), (13, 35013)]:
        maps.append((f'p350redo_V{V}', unit(np.load(os.path.join(B4, 'p351', f'p350redo_V{V}_s{sd}.npy'), allow_pickle=False))))
    return maps

def phi_conn_fast(rep):
    Fs, idx, w = facet_weights(rep); f = len(Fs); nb = dual_adjacency(Fs); full = (1 << f) - 1
    S = np.arange(1 << (f - 1), dtype=np.int64) | (1 << (f - 1))
    bits = ((S[:, None] >> np.arange(f)) & 1)
    score = np.abs((2 * bits - 1) @ w).astype(np.int64)
    order = np.argsort(-score, kind='stable')
    for t in order:
        plus = int(S[t])
        if connected_mask(plus, nb) and connected_mask(full & ~plus, nb): return int(score[t])
    return None

maps9 = [(n, C) for n, C in load_maps() if len(C) == 9]
print('stored V = 9 maps:', len(maps9), [n for n, _ in maps9])
# duplicates among the stored maps (same point set up to sign/orientation)?
for a in range(len(maps9)):
    for b in range(a + 1, len(maps9)):
        Ca, Cb = maps9[a][1], maps9[b][1]
        if np.allclose(np.abs(Ca), np.abs(Cb), atol=1e-9): print('  duplicate maps:', maps9[a][0], '==', maps9[b][0])
t0 = time.time(); rows = []; hist_all = collections.Counter(); hist_face = collections.Counter(); hist_conn = collections.Counter()
for name, C in maps9:
    for v in range(9):
        g, h = planar_data(C, v); r = analyse(g); assert r['D1'] and r['D2'] and r['D3']
        U = len(r['cross']); pl = phi_lp(r)[0] if U else 0
        pf = phi_face(r)[0] if U else 0
        pc = phi_conn_fast(r) if U >= 8 else None
        xv = x_v_4d(C, v)[0]
        rows.append((name, v, U, pl, pf, pc, len(r['fac']), len(r['vertices_P']), xv))
        hist_all[(U, pl)] += 1
        if U >= 8: hist_face[(U, pl, pf)] += 1; hist_conn[(U, pl, pc)] += 1
        if pc is not None and pc != pl or pf != pl or U >= 10:
            print(f'  {name} v={v}: U={U} Phi_LP={pl} Phi_face={pf} Phi_conn={pc} f={len(r["fac"])} |V(P)|={len(r["vertices_P"])} x_v(4D)={xv}', flush=True)
print(f'{len(rows)} vertices in {time.time() - t0:.0f}s')
print('max Phi_LP over all 117 vertices:', max(r[3] for r in rows), '; max |x_v| (4D):', max(abs(r[8]) for r in rows))
print('(U, Phi_LP, Phi_face) histogram over U >= 8:', dict(sorted(hist_face.items())))
print('(U, Phi_LP, Phi_conn) histogram over U >= 8:', dict(sorted(hist_conn.items())))
print('vertices with Phi_face > Phi_LP:', sum(1 for r in rows if r[4] != r[3]), '; with Phi_conn > Phi_LP (U >= 8):', sum(1 for r in rows if r[5] is not None and r[5] != r[3]))
# all-U Phi_conn count (the record says 11 further vertices): compute Phi_conn for U < 8 too (cheap)
nconn_gt = []
for name, C in maps9:
    for v in range(9):
        g, h = planar_data(C, v); r = analyse(g); U = len(r['cross'])
        if 0 < U < 8:
            pl = phi_lp(r)[0]; pc = phi_conn_fast(r)
            if pc != pl: nconn_gt.append((name, v, U, pl, pc))
print('Phi_conn > Phi_LP at vertices with U < 8:', nconn_gt)
json.dump(rows, open('/home/claude/ref5/out/stored9_rows.json', 'w'))

# authors' climbed data (tally of their json files; then recompute their stored 'neq' examples with own code)
tally = collections.Counter(); npaths = 0; neq_items = []
for f in sorted(glob.glob(os.path.join(PKG, 'p353', 'climb9b_*.json'))):
    d = json.load(open(f))
    for k, c in d['hist'].items():
        U, lp, face = json.loads(k); tally[(U, lp, face)] += c; npaths += c
    neq_items += d.get('neq', [])
for f in sorted(glob.glob(os.path.join(PKG, 'p353', 'climbface_*.json'))):
    d = json.load(open(f))
    for U, lp, face in d['best']: tally[(U, lp, face)] += 1; npaths += 1
print(f'\nauthors climbed-path tallies (climb9b + climbface json): {npaths} entries; (U, Phi_LP, Phi_face) -> count:')
for k, c in sorted(tally.items()): print('   ', k, c)
print('  entries with Phi_LP != Phi_face (and both computed):', sum(c for (U, lp, fa), c in tally.items() if lp != -1 and lp != fa),
      '; max Phi_face:', max(fa for (U, lp, fa) in tally), '; max U:', max(U for (U, lp, fa) in tally),
      '; entries with U >= 9 and both computed:', sum(c for (U, lp, fa), c in tally.items() if U >= 9 and lp != -1))
rec = collections.Counter()
for it in neq_items:
    g = np.array(it['g'], float); r = analyse(g); U = len(r['cross']); pl = phi_lp(r)[0]; pf = phi_face(r)[0]
    rec[((it['U'], it['lp'], it['face']), (U, pl, pf))] += 1
print('  recomputation of their stored neq examples ((their U,lp,face), (mine)) -> count:', dict(rec))
