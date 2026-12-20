"""Merged-chain Y-term gap check (Theorem S framework) and T8. Exact integers."""
import sys, json, random, glob
sys.path.insert(0, '/home/claude/review74/work'); sys.path.insert(0, '/home/claude/arch/review73/work')
from lib74 import *
from r69 import rec, screw, randP
from dbl import doubled
from polys import stored
import core
def lkf(A, B):
    for q in (core._APEX, (999979, 1000117, -1300021, 700001), (-1234567, 891011, 1213141, -516171)):
        try: return lk_fan(A, B, q)
        except Degenerate: pass
    raise Degenerate
def aed(E): return [(neg(u), neg(v)) for (u, v) in E]
def run(lab, P, rng):
    V = len(P); A, B = AB(P); mu = [min(x, y) for x, y in zip(A, B)]
    out = {'lab': lab, 'V': V, 'b': sum(B)/2, 'mumin': min(mu), 'rows': []}
    for jsel in ('mu', 'B'):
        js = min(range(V), key=lambda j: mu[j] if jsel == 'mu' else B[j])
        nS = tilt(vplane(P, js), rng); z0 = prim(gcross(nS, (3, 1, -4, 1), (5, 9, -2, 6)))
        for par in (0, 1):
            H = [P[k] for k in range(par, V, 2)]; HE = poly_edges(H)
            Kv = pertK([neg(p) for p in H], rng); KE = poly_edges(Kv)
            sp = split_K(Kv, nS)
            if sp is None: continue
            Kp, Km, Lam, r = sp
            EH, mH = E_sigma(H, Lam, nS, z0); EG, mG = E_sigma(P, Lam, nS, z0)
            GE = poly_edges(P)
            lkG = lkf(GE, KE); res = lkG - lkf(GE, Kp) - lkf(GE, Km)
            lkH = lkf(HE, KE); resH = lkH - lkf(HE, Kp) - lkf(HE, Km)
            # tip planes (f_j in H: j of parity 1-par) whose triangle meets Sigma
            tips = [(2*k + par + 1) % V for k in range(len(H))]
            ncp = sum(1 for j in tips if len({side(nS, P[j-1]), side(nS, P[j]), side(nS, P[(j+1) % V])}) > 1)
            # T8
            import t73lib
            spH = split_K(H, nS); d8 = None
            t73lib.PUSH = 3 * 10**15; spH2 = split_K(H, nS); t73lib.PUSH = 10**15
            if spH is not None:
                Hp, _, LH, mm = spH; Hm = spH2[1]
                xH = lkf(HE, aed(HE))
                try: l8 = lkf(Hp, aed(Hm)); d8 = [xH, l8, xH - 2*l8, mm]
                except Degenerate: d8 = 'deg'
            out['rows'].append({'jsel': jsel, 'par': par, 'r': r, 'mH': mH, 'mG': mG, 'EH': EH, 'EG': EG, 'EGminusEH': EG - EH,
                                'S0ok_G': res == EG, 'S0ok_H': resH == EH, 'ncross_planes': ncp, 'T8': d8})
    return out
if __name__ == '__main__':
    seed, part, nparts = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed); L = []
    for V in range(6, 21, 2):
        for _ in range(3): L.append((f'rand{V}', randP(V, rng)))
    for V in range(8, 31, 2): L.append((f'screwE{V}', screw(V, V//2-1, V//2-2, rng)))
    for V in (8, 12, 16, 20):
        for (al, be) in ((2, 1), (3, 1), (3, 2)): L.append((f'screw{V}_{al}_{be}', screw(V, al, be, rng)))
    for nn in (7, 9, 11, 13):
        L.append((f'dblrec{nn}', doubled(nn, nn, rng, 1e-2, 'next', base=rec(nn, rng))))
        L.append((f'dblrecR{nn}', doubled(nn, nn, rng, 3e-2, 'rand', base=rec(nn, rng))))
    L += [(l, P) for l, P in stored() if len(P) % 2 == 0]
    for f in sorted(glob.glob('/home/claude/w46/g3best_*.json')): L.append((f.split('/')[-1], [tuple(p) for p in json.load(open(f))['P']]))
    for i, (lab, P) in enumerate(L):
        if i % nparts != part: continue
        try: print(json.dumps(run(lab, P, rng)), flush=True)
        except Degenerate: print(json.dumps({'lab': lab, 'degenerate': True}), flush=True)
