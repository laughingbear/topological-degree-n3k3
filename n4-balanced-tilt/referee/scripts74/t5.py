"""T1-T6 on real even polygons: free spoke directions, both tip parities, exact integers. Usage: t5.py seed part nparts mode"""
import sys, json, random, time
sys.path.insert(0, '/home/claude/review74/work'); sys.path.insert(0, '/home/claude/arch/review73/work')
from lib74 import *
from r69 import rec, screw, randP
from dbl import doubled
from polys import stored

def half_tables(P, par, kpar, n0, rng, nsamp, checks):
    V = len(P); H, js, sph, ys = plane_table(P, par, n0, rng); n = len(H)
    KH = [P[k] for k in range(kpar, V, 2)]
    K = poly_edges(pertK([neg(p) for p in KH], rng))
    tab = []   # tab[k][(sa,sb,g)] = result
    for k in range(n):
        j = js[k]; v, w = H[k], H[(k+1) % n]; nj = sph[k]
        d = {}
        for sa in (1, -1):
            for sb in (1, -1):
                for g in (0, 1):
                    a = ys[k] if sa == 1 else neg(ys[k]); b = ys[(k+1) % n] if sb == 1 else neg(ys[(k+1) % n])
                    d[(sa, sb, g)] = analyse_plane(P, j, v, w, a, b, g, K, nj, rng, nsamp)
        tab.append(d)
    # identity check for 2 random assignments
    GE = poly_edges(P); lk = lk_fan(GE, K); idok = True
    for _ in range(2):
        s = [rng.choice((1, -1)) for _ in range(n)]; gs = [rng.choice((0, 1)) for _ in range(n)]
        Yp = []; Ts = 0
        for k in range(n):
            a = ys[k] if s[k] == 1 else neg(ys[k]); b = ys[(k+1) % n] if s[(k+1) % n] == 1 else neg(ys[(k+1) % n])
            _, pieces = chain_tris(H[k], H[(k+1) % n], a, b, gs[k]); Yp += pieces
            Ts += tab[k][(s[k], s[(k+1) % n], gs[k])]['T']
        o = prim(gcross(n0, (1, 2, 3, 5), (7, -1, 2, 3)))
        y0 = chain_int(K, [(o, c, dd) for (c, dd) in Yp])
        idok &= (Ts + y0 == lk)
    return H, js, sph, ys, K, tab, idok, lk

def cyc_dp(n, cost):
    """min over s in {+-1}^n of sum_k cost(k, s_k, s_{k+1}) (cyclic). returns (val, assignment)"""
    best = None
    for s0 in (1, -1):
        dp = {s0: (0, [s0])}
        for k in range(n - 1):
            nd = {}
            for s, (c, path) in dp.items():
                for t in (1, -1):
                    cc = c + cost(k, s, t)
                    if t not in nd or cc < nd[t][0]: nd[t] = (cc, path + [t])
            dp = nd
        for s, (c, path) in dp.items():
            cc = c + cost(n - 1, s, s0)
            if best is None or cc < best[0]: best = (cc, path)
    return best

def run(lab, P, rng, nsamp=40):
    V = len(P); A, B = AB(P); mu = [min(x, y) for x, y in zip(A, B)]
    out = {'lab': lab, 'V': V, 'b': sum(B)/2, 'Smu': sum(mu), 'mumin': min(mu)}
    chk = {'T1a': 0, 'T1b': 0, 'T2': 0, 'T3': 0, 'T3b': 0, 'T4r': 0, 'T4l': 0, 'T4d': 0, 'regI': 0, 'regII': 0, 'nogo': 0, 'id': 0}
    cnt = {'planes': 0, 'nonsimple': 0, 'nx1': 0, 'regI_planes': 0, 'regII_planes': 0, 'regII_one_enter_simple': 0,
           'regII_none_nonsimple': 0, 'regII_both_simple': 0, 'regII_both_nonsimple': 0, 'dbl_joints': 0, 'rb': 0, 'lb': 0}
    sgn_pred = set()
    jstar = {'mu': min(range(V), key=lambda j: mu[j]), 'B': min(range(V), key=lambda j: B[j])}
    res = {}
    for jsel in ('mu', 'B'):
        n0 = tilt(vplane(P, jstar[jsel]), rng)
        for par in (0, 1):
            for kpar in (0, 1):
                H, js, sph, ys, K, tab, idok, lk = half_tables(P, par, kpar, n0, rng, nsamp if jsel == 'mu' else -1, True)
                if not idok: chk['id'] += 1
                n = len(H)
                c2 = lambda k, s, t: min(max(0, 2*abs(tab[k][(s, t, g)]['T']) - tab[k][(s, t, g)].get('beta', crosscount(sph[k], K))) for g in (0, 1))
                betas = [crosscount(sph[k], K) for k in range(n)]
                cst = lambda k, s, t: min(max(0, 2*abs(tab[k][(s, t, g)]['T']) - betas[k]) for g in (0, 1))
                cst0 = lambda k, s, t: max(0, 2*abs(tab[k][(s, t, 0)]['T']) - betas[k])
                bad = lambda k, s, t: 0 if any(tab[k][(s, t, g)]['simple'] for g in (0, 1)) else 1
                xi, sa = cyc_dp(n, cst); xi0, _ = cyc_dp(n, cst0); nb, sb_ = cyc_dp(n, bad)
                badbeta = sum(betas[k] for k in range(n) if bad(k, sb_[k], sb_[(k+1) % n]))
                # theorem-S default spokes (away from q) = Lemma Q build default: record its overcharge
                res[(jsel, par, kpar)] = {'Xi2min': xi, 'Xi2min_gshort': xi0, 'min_bad': nb, 'badbeta_at_minbad': badbeta,
                                          'hsb': sum(betas)/2, 'lk': lk}
                if jsel != 'mu': continue
                # checks
                for k in range(n):
                    j = js[k]
                    for key, R in tab[k].items():
                        cnt['planes'] += 1
                        if not R['simple']: cnt['nonsimple'] += 1
                        if R['simple'] and R['range'] > 1: chk['T1a'] += 1
                        if (not R['simple']) and (R['qrange'] is None or R['qrange'] < 2): chk['T1b'] += 1
                        sgn_pred.add(sg(R['pred'] * R['T']) if R['T'] else 0)
                        if abs(R['pred']) != abs(R['T']): chk['T2'] += 1
                        if R['nx'] == 1:
                            cnt['nx1'] += 1
                            if 2*abs(R['T']) > R['beta'] + 2*R['E2']: chk['T3'] += 1
                            if R['E2'] > R['E2b']: chk['T3b'] += 1
                    # regimes
                    pm, p0, pp = P[j-1], P[j], P[(j+1) % V]
                    sd = [side(n0, x) for x in (pm, p0, pp)]
                    for sa_ in (1, -1):
                        for sb2 in (1, -1):
                            a = ys[k] if sa_ == 1 else neg(ys[k]); b = ys[(k+1) % n] if sb2 == 1 else neg(ys[(k+1) % n])
                            ea = enters(pm, p0, pp, a, sph[k]); eb = enters(pp, p0, pm, b, sph[k])
                            simp = tab[k][(sa_, sb2, 0)]['simple'] or tab[k][(sa_, sb2, 1)]['simple']
                            gam = arcs_meet(pm, a, pp, b, sph[k])
                            if sd[0] == sd[1] == sd[2]:
                                cnt['regI_planes'] += 1
                                if not gam and simp != (not ea and not eb): chk['regI'] += 1
                            elif sd[0] == sd[2] != sd[1]:
                                cnt['regII_planes'] += 1
                                ne = ea + eb
                                if ne == 1 and simp: cnt['regII_one_enter_simple'] += 1
                                if ne == 0 and not simp:
                                    cnt['regII_none_nonsimple'] += 1
                                    if not gam: cnt['regII_none_nonsimple_nogam'] = cnt.get('regII_none_nonsimple_nogam', 0) + 1
                                if ne == 2: cnt['regII_both_simple' if simp else 'regII_both_nonsimple'] += 1
                # joints: H[k] = p_i, i = 2k+par ; planes i-1 (tip k-1) and i+1 (tip k)
                for k in range(n):
                    i = (2*k + par) % V
                    rb, lb, dbF, db = blocked(P, i)
                    cnt['dbl_fable'] = cnt.get('dbl_fable', 0) + dbF
                    cnt['rb'] += rb; cnt['lb'] += lb; cnt['dbl_joints'] += db
                    pi = P[i]; geo_r = any(enters(pi, P[(i+1) % V], P[(i+2) % V], s*ys[k] if s == 1 else neg(ys[k]), sph[k]) for s in (1, -1))
                    geo_l = any(enters(pi, P[i-1], P[i-2], ys[k] if s == 1 else neg(ys[k]), sph[k-1]) for s in (1, -1))
                    if geo_r != rb: chk['T4r'] += 1
                    if geo_l != lb: chk['T4l'] += 1
                    geo_d = all(enters(pi, P[(i+1) % V], P[(i+2) % V], y, sph[k]) or enters(pi, P[i-1], P[i-2], y, sph[k-1]) for y in (ys[k], neg(ys[k])))
                    if geo_d != db: chk['T4d'] += 1
                    if geo_d != dbF: chk['T4d_fable'] = chk.get('T4d_fable', 0) + 1
                    if db:
                        # no-go: for each s_k, all options at plane k-1 (sb=s) or all at plane k (sa=s) non-simple, when both planes regime I
                        def regI(kk):
                            jj = js[kk]; return side(n0, P[jj-1]) == side(n0, P[jj]) == side(n0, P[(jj+1) % V])
                        if regI(k) and regI((k-1) % n):
                            for s in (1, -1):
                                left = all(not tab[(k-1) % n][(t, s, g)]['simple'] for t in (1, -1) for g in (0, 1))
                                right = all(not tab[k][(s, t, g)]['simple'] for t in (1, -1) for g in (0, 1))
                                if not (left or right): chk['nogo'] += 1
    out['checks'] = chk; out['counts'] = cnt; out['pred_sign'] = sorted(sgn_pred)
    # summary: best Xi per K-half over chain parity (free strengthening), for jsel=mu and B
    for jsel in ('mu', 'B'):
        for kpar in (0, 1):
            r0, r1 = res[(jsel, 0, kpar)], res[(jsel, 1, kpar)]
            out[f'{jsel}_K{kpar}'] = {'Xi2min_by_chainpar': [r0['Xi2min'], r1['Xi2min']], 'Xi2_gshort': [r0['Xi2min_gshort'], r1['Xi2min_gshort']],
                                      'min_bad': [r0['min_bad'], r1['min_bad']], 'badbeta': [r0['badbeta_at_minbad'], r1['badbeta_at_minbad']],
                                      'hsb': [r0['hsb'], r1['hsb']]}
    return out

if __name__ == '__main__':
    seed, part, nparts, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rng = random.Random(seed); L = []
    if mode == 'coll':
        for V in range(6, 21, 2):
            for _ in range(3): L.append((f'rand{V}', randP(V, rng)))
        for V in range(8, 25, 2): L.append((f'screwE{V}', screw(V, V//2-1, V//2-2, rng)))
        for V in (8, 10, 12, 14, 16, 18, 20):
            for (al, be) in ((2, 1), (3, 1), (3, 2)): L.append((f'screw{V}_{al}_{be}', screw(V, al, be, rng)))
        for nn in (7, 9, 11):
            L.append((f'dblrec{nn}', doubled(nn, nn, rng, 1e-2, 'next', base=rec(nn, rng))))
        L += [(l, P) for l, P in stored() if len(P) % 2 == 0]
        import glob
        for f in sorted(glob.glob('/home/claude/w46/g3best_*.json')):
            L.append((f.split('/')[-1], [tuple(p) for p in json.load(open(f))['P']]))
    for i, (lab, P) in enumerate(L):
        if i % nparts != part: continue
        t = time.time()
        try: r = run(lab, P, rng)
        except Degenerate: print(json.dumps({'lab': lab, 'degenerate': True}), flush=True); continue
        r['sec'] = round(time.time() - t, 1); print(json.dumps(r), flush=True)
