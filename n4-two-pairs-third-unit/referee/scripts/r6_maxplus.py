
# r6_maxplus.py -- referee: own max-plus (numpy, -inf) on the certificate tables of ALL cases. usage: r6_maxplus.py pkgdir out.json
import sys, json, numpy as np
pk, out = sys.argv[1], sys.argv[2]; NEG = -10**6; res = {}; NMAX = 60
def arr(x): a = np.array(x, dtype=float); a[a <= NEG / 2] = -np.inf; return a
def vm(v, W): return np.max(v[:, None] + W, axis=0)
def analyse(L, W, R, s, short):
    """bounds from n=s in steps of 2; first k0 with L(x)W^(s-1+2k0+2) <= 4 + L(x)W^(s-1+2k0); direct bounds up to NMAX"""
    v = L.copy()
    for _ in range(s - 1): v = vm(v, W)
    k0 = None; bounds = []; n = s; minslack = None; fail = None; ninf_rule = 0
    while n <= NMAX or k0 is None:
        bd = np.max(v + R); bd = int(bd) if np.isfinite(bd) else None; bounds.append([n, bd])
        if bd is not None:
            sl = 2 * n - short - bd; minslack = sl if minslack is None else min(minslack, sl)
            if sl < 0 and fail is None: fail = n
        w = vm(vm(v, W), W)
        if k0 is None and bool(np.all(w <= v + 4)): k0 = (n - s) // 2; ninf_rule = int(np.sum(np.isinf(w) & ~np.isinf(v)))
        v = w; n += 2
        if n > 200: break
    return dict(k0=k0, bounds=bounds, minslack=minslack, fail_n=fail)
tot = dict(cases=0, ok=0, k0_equal=0, bounds_equal=0, tight=0, fail_before_or_at_k0=0, any_fail_to_60=0, control_fires=0, entries=0)
bad = []
for cl in ('2_3', '4_1', '1_4', '3_2'):
    C = json.load(open('%s/logs/prove4_%s.json' % (pk, cl))); st = {1: C['starts'][0], 2: C['starts'][1]}
    for i, c in enumerate(C['cases']):
        T = c['tables']; L, W, R = arr(T['L']), arr(T['W']), arr(T['R']); assert W.shape == (len(L), len(L)) == (1 << len(c['bits']),) * 2 and len(R) == len(L)
        a = analyse(L, W, R, st[c['arc']], c['k']); tot['cases'] += 1; tot['entries'] += W.size + 2 * len(L)
        direct_ok = a['fail_n'] is None and a['k0'] is not None
        rec_b = [[n, (b if b > NEG / 2 else None)] for n, b in c['bounds']]
        ke = a['k0'] == c['k0']; be = a['bounds'][:len(rec_b)] == rec_b and len(rec_b) == c['k0'] + 1
        tot['ok'] += direct_ok; tot['k0_equal'] += ke; tot['bounds_equal'] += be; tot['tight'] += (a['minslack'] == 0)
        tot['any_fail_to_60'] += (a['fail_n'] is not None)
        ctl = analyse(L, W, R, st[c['arc']], c['k'] + 1); tot['control_fires'] += (ctl['fail_n'] is not None)   # control: one unit sharper must fail where tight
        if not (direct_ok and ke and be): bad.append([cl, i, a['k0'], c['k0'], a['fail_n'], a['bounds'][:4], rec_b])
        res['%s/%d' % (cl, i)] = dict(arc=c['arc'], k=c['k'], k0=a['k0'], minslack=a['minslack'], bounds_to_60=a['bounds'])
json.dump(dict(summary=tot, bad=bad, cases=res), open(out, 'w')); print(json.dumps(tot)); print('bad', bad[:5])
