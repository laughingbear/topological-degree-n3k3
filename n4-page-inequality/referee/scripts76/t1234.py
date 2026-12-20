import sys, random, json
sys.path[:0] = ['/home/claude/review76/work', '/home/claude/w46', '/home/claude/arch/review73/work']
from f14 import *
from r69 import rec, screw, randP
from dbl import doubled
from polys import collection
from dh import DH
seed = int(sys.argv[1]); rng = random.Random(seed)
def corpus():
    L = [(l, P) for l, P in collection(rng, nrand=2) if len(P) % 2 == 0]
    L.append(('ex8', [tuple(p) for p in json.load(open('ex8.json'))['P']]))
    L += [('adv_v24', [tuple(p) for p in json.load(open('v24.json'))['P']]), ('adv_v18', [tuple(p) for p in json.load(open('v18.json'))])]
    for V in (8, 12, 16, 20, 24, 30, 40):
        L.append((f'rand{V}', randP(V, rng)))
        L.append((f'screwE{V}', screw(V, V//2-1, V//2-2, rng)))
        L.append((f'screw{V}_r', screw(V, rng.randint(1, V//2-1), rng.randint(1, V//2-2), rng)))
        L.append((f'recpad{V}', rec(V-1, rng) + [rand_vec(rng, 10**6)]))
    for m in (5, 7, 9, 13, 19):
        L.append((f'dblrec{2*m}', doubled(m, m, rng, 1e-2, 'next', base=rec(m, rng))))
    return L
rows = []
for lab, P in corpus():
    V = len(P)
    for par in ('ev', 'od'):
        if par == 'ev': H = [P[2*k] for k in range(V//2)]; qs = [P[2*k+1] for k in range(V//2)]
        else: H = [P[2*k+1] for k in range(V//2)]; qs = [P[(2*k+2) % V] for k in range(V//2)]
        n = len(H)
        try:
            x = xH(H, rng); D, lk, hb = DH_direct(H, qs, rng)
            r = rand_vec(rng, 10**6)
            parts = [phi_parts(H, k, qs[k], r) for k in range(n)]
            # T2: omega with random apexes
            om2 = []
            for k in range(n):
                vals = [phi_parts(H, k, rand_vec(rng, 10**6), r)[2] for _ in range(12)]
                om2.append(max(vals) - min(vals))
            # T3
            t3 = []
            HE = poly_edges(H)
            for k in range(n):
                d = tuple(10**9*(a+b) + c for a, b, c in zip(H[k], H[(k+1) % n], qs[k]))
                jc = join_count(HE, HE, d)   # ordered pairs
                t3.append(jc)
        except (Degenerate, AssertionError, ZeroDivisionError) as e:
            continue
        Sphi = sum(p[0] + p[1] for p in parts); SP = sum(p[0] for p in parts)
        Som = sum(p[2] for p in parts); Somp = sum(max(0, p[2]) for p in parts)
        gap = x - Sphi - D
        # T3 check: x/2 == tri_k + omega_k: tri_k = (jc - 2*sum_l eps_kl [d in cone(h_k,h_l)])/2 ; we test jc/2 - omega_k vs x/2 difference
        t3d = [jc/2 - x/2 for jc in t3]
        rows.append(dict(lab=lab, V=V, half=par, n=n, x=x, D=D, lk=lk, hb=hb, gap=gap, Sphi=Sphi, SP=SP, Som=Som, Somp=Somp,
                         om_range=max(om2), jc_minus_x=sorted(set(t3d)),
                         W=x - Somp, N_at_q=x - SP))
        print(json.dumps(rows[-1]), flush=True)
