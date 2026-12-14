"""Item 1 (OWN): exact Phi_H by integer branch and bound (phiH.c) plus an own MILP cross-check, on the game paths, Theorem C,
and all 600 P407/P408 sample paths; Phi_G under two grid definitions; cell shapes and cyclic orders; the U > k^2 equality case.
usage: python3 item1_phiH.py RUN_DIR LOG_PREFIX"""
import sys, os, json, glob, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core17 import *
from milp17 import max_min_linear
RUN, PRE = sys.argv[1], sys.argv[2]
logf = open(PRE + '.log', 'w'); res_out = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); logf.write(s + '\n'); logf.flush()
INP = os.path.join(RUN, 'p406/ref15/referee-batch15-2026-12-12/inputs')

def analyse(G, k, name, exact=True, milp=True, grid=False, orders=None):
    t0 = time.time(); chi = Chi.from_G(G); H, arcs = crossing(chi); cells = H_cells(chi, H)
    out = dict(name=name, k=k, N=len(G), U=len(H), ncell=len(cells))
    if exact:
        v, eta, nodes = phiH_exact(H, cells); out['phiH'] = v; out['nodes'] = nodes
    if milp:
        mv, meta, st, db = max_min_linear(sorted(H), [c for T, c in cells], [], objective=H, tlim=120)
        # integer recheck of the MILP optimum
        assert all(changes([meta[S] for S in c]) <= 2 for T, c in cells)
        out['phiH_milp'] = int(round(mv)); out['milp_status'] = int(st)
    if grid:
        Ga = [(T, c) for T, c in cells if shape(T) == (3, 3)]                      # P412's definition: two separate runs of three
        Gb = []                                                                     # any cell whose crossing pairs are a 2x2 block
        for T, c in cells:
            if len(c) != 4: continue
            ij = sorted(next(a for a, S in arcs.items() if S == x) for x in c)
            i0, j0 = ij[0]
            if set(ij) == {(i0, j0), (i0 + 1, j0), (i0, j0 + 1), (i0 + 1, j0 + 1)}: Gb.append((T, c))
        out['phiG_P412'] = phiH_exact(H, Ga)[0]; out['phiG_block'] = phiH_exact(H, Gb)[0]
        out['nG_P412'] = len(Ga); out['nG_block'] = len(Gb)
    if orders is not None:
        for T, c in cells:
            sh = shape(T)
            key = (sh, tuple(sorted(tuple(T.index(x) for x in S) for S in c)))
            # canonical cyclic order up to rotation/reflection, in positions inside T
            seq = [tuple(T.index(x) for x in S) for S in c]
            cands = []
            for r in range(len(seq)):
                rot = seq[r:] + seq[:r]; cands.append(tuple(rot)); cands.append(tuple(rot[::-1]))
            orders.setdefault(key, set()).add(min(cands))
    out['sec'] = round(time.time() - t0, 2)
    return out

# ---------------------------------------------------------------- (a) game paths
P('# item 1(b): exact Phi_H (integer branch and bound, phiH.c) and own MILP')
games = [('K6', 'kill398_k6.json'), ('game2_k7', 'g2cert_k7.json'), ('game2_k8', 'g2cert_k8.json'), ('game3_k9', 'g3cert_k9.json'),
         ('K9c0', 'g1cert_K9c0.json'), ('s911', 'g1cert_s911.json'), ('s912', 'g1cert_s912.json'), ('s913', 'g1cert_s913.json'),
         ('s914', 'g1cert_s914.json')]
claimed = dict(K6=27, game2_k7=35, game2_k8=48, game3_k9=60, K9c0=62, s911=73, s912=83, s913=98, s914=96)
claimedG = dict(K6=27, game2_k7=35, game2_k8=48, game3_k9=60, K9c0=64, s911=73, s912=85, s913=100, s914=98)
orders = {}
res_out['game'] = []
for nm, f in games:
    d = json.load(open(os.path.join(INP, f))); G = parse_g(d['g']); k = d['k']
    o = analyse(G, k, nm, grid=True, orders=orders); res_out['game'].append(o)
    P('%-9s k %2d N %2d U %3d cells %2d | Phi_H exact %3d  MILP %3d  claimed %3d  k^2 %3d | Phi_G(P412 def) %3d (claimed %3d)  Phi_G(any 2x2) %3d | nodes %s  %.1f s'
      % (nm, k, len(G), o['U'], o['ncell'], o['phiH'], o['phiH_milp'], claimed[nm], k * k, o['phiG_P412'], claimedG[nm], o['phiG_block'], o['nodes'], o['sec']))

# ---------------------------------------------------------------- (b) Theorem C
res_out['thmC'] = []
for k in range(3, 9):
    G = thmC_G(k); o = analyse(G, k, 'thmC%d' % k, orders=orders); res_out['thmC'].append(o)
    P('thmC k %d: N %d U %d cells %d Phi_H exact %d MILP %d (k^2 %d)  %.1f s' % (k, len(G), o['U'], o['ncell'], o['phiH'], o['phiH_milp'], k * k, o['sec']))

# ---------------------------------------------------------------- (c) all 600 sample paths, with exact Phi_true from the stored files
def load_exact(pattern):
    ex = {}
    for f in sorted(glob.glob(pattern)):
        for r in json.load(open(f)):
            ex[r['n']] = r
    return ex
p412 = {}
for f in glob.glob(os.path.join(RUN, 'p412/out/famH412_set_*.json')) + glob.glob(os.path.join(RUN, 'p412/out/famH412_xcheck_p408k4.json')):
    for r in json.load(open(f)): p412[r['name']] = r.get('phi_H')
sets = [('p407', 4), ('p407', 5), ('p408', 4), ('p408', 5), ('p408', 6)]
res_out['samples'] = []
summary = {}
for src, k in sets:
    paths = load_list(os.path.join(RUN, '%s/out/samples%s_k%d.json' % (src, src[1:], k)))
    ex = load_exact(os.path.join(RUN, '%s/out/exact407_k%d_sh*.json' % (src, k)))
    if src == 'p408' and k == 6:
        ex.update(load_exact(os.path.join(RUN, 'p408/final/exact407_k6_sh*_final.json')))
    nover = neq = nmis = nmil = 0; gaps = {}; eqU = []
    for n, d in enumerate(paths):
        G = parse_g(d['g']); o = analyse(G, k, '%s_k%d_#%d' % (src, k, n), grid=(src, k, n) in {('p408', 4, 67), ('p408', 4, 86), ('p407', 4, 111)}, orders=orders)
        o['phi_true'] = ex[n]['phi'] if n in ex else None
        if o['phi_true'] is not None: assert ex[n]['U'] == o['U'], (src, k, n)
        res_out['samples'].append(o)
        nover += o['phiH'] > k * k; neq += o['phiH'] == k * k; nmil += o['phiH'] != o['phiH_milp']
        key = 'samples%s_k%d.json#%d' % (src[1:], k, n)
        if key in p412 and p412[key] != o['phiH']: nmis += 1
        if o['phi_true'] is not None:
            g = o['phiH'] - o['phi_true']; gaps[g] = gaps.get(g, 0) + 1
            assert o['phi_true'] <= o['phiH']
        if o['phiH'] == k * k and o['U'] > k * k: eqU.append(n)
        if 'phiG_P412' in o:
            P('  sharpness %s: U %d Phi_true %s Phi_H %d Phi_G(P412 def) %d Phi_G(any 2x2 block) %d [claimed P412: 17/18/17]'
              % (o['name'], o['U'], o['phi_true'], o['phiH'], o['phiG_P412'], o['phiG_block']))
    summary[(src, k)] = (len(paths), nover, neq, nmis, nmil, gaps, eqU)
    P('%s k %d: %d paths | Phi_H > k^2 on %d | = k^2 on %d | differs from P412 json on %d | exact != own MILP on %d | Phi_H - Phi_true histogram %s | = k^2 with U > k^2: %s'
      % (src, k, len(paths), nover, neq, nmis, nmil, dict(sorted(gaps.items())), eqU))
tot = sum(v[0] for v in summary.values()); P('TOTAL sample paths %d; Phi_H > k^2 on %d; = k^2 on %d' % (tot, sum(v[1] for v in summary.values()), sum(v[2] for v in summary.values())))

# ---------------------------------------------------------------- (d) the U > k^2 equality case
f = os.path.join(RUN, 'p412/out/famH412_climbfrom_p408k4_s4161.json')
P('# item 1(d): %s' % f)
res_out['eq'] = []
for q, d in enumerate(json.load(open(f))):
    G = parse_g(d['g']); o = analyse(G, 4, 'climb4161[%d]' % q, orders=orders); o['score'] = d.get('score'); res_out['eq'].append(o)
    P('  entry %d: stored score %s | U %d Phi_H exact %d MILP %d' % (q, d.get('score'), o['U'], o['phiH'], o['phiH_milp']))

# ---------------------------------------------------------------- (c') cell shapes and orders seen
P('# item 1(c): H-cells by shape; cyclic orders (positions inside T, up to rotation/reflection) per crossing subset')
byshape = {}
for (sh, sub), ords in sorted(orders.items()):
    byshape.setdefault(sh, []).append((sub, ords))
for sh, L in sorted(byshape.items()):
    multi = [x for x in L if len(x[1]) > 1]
    P('  shape %s: %d crossing subsets seen; subsets with more than one cyclic order: %d' % (sh, len(L), len(multi)))
    for sub, ords in L:
        P('     subset %s -> orders %s' % (sub, sorted(ords)))
json.dump(res_out, open(PRE + '.json', 'w'), default=str)
