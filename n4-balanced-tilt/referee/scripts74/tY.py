"""Row check: |lk(Gamma,K)| <= sum_k |T_k| + floor(n/2) c0/2 with short g and DP-optimal spokes; implied |x2| <= 1.5b + Xi + O(V)."""
import sys, json, random, glob
sys.path.insert(0, '/home/claude/review74/work')
from t5 import *
def runY(lab, P, rng):
    V = len(P); A, B = AB(P); mu = [min(x, y) for x, y in zip(A, B)]; b = sum(B)/2
    n0 = tilt(vplane(P, min(range(V), key=lambda j: mu[j])), rng)
    tot_bound = 0; rows = []; x2 = 0; fail = 0
    for kpar in (0, 1):
        best = None
        for par in (0, 1):
            H, js, sph, ys, K, tab, idok, lk = half_tables(P, par, kpar, n0, rng, -1, False)
            n = len(H); betas = [crosscount(sph[k], K) for k in range(n)]
            c0 = lambda k, s, t: max(0, 2*abs(tab[k][(s, t, 0)]['T']) - betas[k])
            xi, s = cyc_dp(n, c0)
            Yp = []; Tabs = 0; Ts = 0
            for k in range(n):
                a = ys[k] if s[k] == 1 else neg(ys[k]); bb = ys[(k+1) % n] if s[(k+1) % n] == 1 else neg(ys[(k+1) % n])
                _, pieces = chain_tris(H[k], H[(k+1) % n], a, bb, 0); Yp += pieces
                T = tab[k][(s[k], s[(k+1) % n], 0)]['T']; Ts += T; Tabs += abs(T)
            o = prim(gcross(n0, (1, 2, 3, 5), (7, -1, 2, 3)))
            y0 = chain_int(K, [(o, c, d) for (c, d) in Yp]); cc0 = crosscount(n0, K)
            ok = (Ts + y0 == lk) and 2*abs(y0) <= (n//2)*cc0
            if not ok: fail += 1
            bound = sum(betas)/2 + xi/2 + (n//2)*cc0/2
            r = {'par': par, 'kpar': kpar, 'lk': lk, 'y0': y0, 'c0': cc0, 'n': n, 'xi2': xi, 'hsb': sum(betas)/2, 'bound': bound, 'ok': ok}
            rows.append(r)
            if best is None or bound < best['bound']: best = r
        tot_bound += best['bound']; x2 += best['lk']
    return {'lab': lab, 'V': V, 'b': b, 'Smu': sum(mu), 'mumin': min(mu), 'x2': x2, 'row_bound': tot_bound,
            'excess_vs_1.5b': tot_bound - 1.5*b, 'fail': fail, 'maxy0': max(abs(r['y0']) for r in rows), 'rows': rows}
if __name__ == '__main__':
    seed, part, nparts = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed); L = []
    for V in range(6, 23, 2):
        for _ in range(3): L.append((f'rand{V}', randP(V, rng)))
    for V in range(8, 31, 2): L.append((f'screwE{V}', screw(V, V//2-1, V//2-2, rng)))
    for V in (8, 12, 16, 20):
        for (al, be) in ((2, 1), (3, 1), (3, 2)): L.append((f'screw{V}_{al}_{be}', screw(V, al, be, rng)))
    for nn in (7, 9, 11, 13):
        L.append((f'dblrec{nn}', doubled(nn, nn, rng, 1e-2, 'next', base=rec(nn, rng))))
        L.append((f'dblrecR{nn}', doubled(nn, nn, rng, 3e-2, 'rand', base=rec(nn, rng))))
    L += [(l, P) for l, P in stored() if len(P) % 2 == 0]
    for f in sorted(glob.glob('/home/claude/w46/g3best_*.json')) + sorted(glob.glob('/home/claude/review74/work/c5best_*.json')):
        L.append((f.split('/')[-1], [tuple(p) for p in json.load(open(f))['P']]))
    for i, (lab, P) in enumerate(L):
        if i % nparts != part: continue
        try: r = runY(lab, P, rng)
        except Degenerate: r = {'lab': lab, 'degenerate': True}
        print(json.dumps(r), flush=True)
