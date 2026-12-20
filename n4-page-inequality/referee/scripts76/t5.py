import sys, random, json, time
sys.path[:0] = ['/home/claude/review76/work', '/home/claude/w46', '/home/claude/arch/review73/work']
from f14 import *
from r69 import rec, screw, randP
from dbl import doubled
seed = int(sys.argv[1]); nth = int(sys.argv[2]); which = sys.argv[3]; rng = random.Random(seed)
def Hs():
    if which == 'direct':
        for n in (7, 9, 11, 13, 15, 17, 19, 21):
            yield f'rec{n}', rec(n, rng)
        for n in (8, 10, 12, 16, 20):
            yield f'screwE{n}', screw(n, n//2-1, n//2-2, rng)
            yield f'rand{n}', randP(n, rng)
    else:
        for V in (16, 24, 32, 40):
            P = screw(V, V//2-1, V//2-2, rng); yield f'screwE{V}/ev', P[0::2]
            P = doubled(V//4*2//2, V//4*2//2, rng, 1e-2, 'next', base=rec(V//4*2//2, rng)) if False else rec(V-1, rng) + [rand_vec(rng, 10**6)]
            yield f'recpad{V}/ev', P[0::2]
        for m in (7, 9, 13):
            P = doubled(m, m, rng, 1e-2, 'next', base=rec(m, rng)); yield f'dblrec{2*m}/ev', P[0::2]
for lab, H in Hs():
    n = len(H); t0 = time.time()
    try:
        x = xH(H, rng)
        if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]; x = xH(H, rng)   # mirror so x>=0
        mins = []; minP = []; qs = []
        for k in range(n):
            best, bP = min_phi(H, k, rng, nth=nth)
            mins.append(best[0]); minP.append(bP)
            qs.append(apex_from(H, k, best[1], best[2], best[3], best[4]))
        sup_est = x - sum(mins)
        D = None
        for tr in range(3):
            try: D, lk, hb = DH_direct(H, qs, rng); break
            except Degenerate: qs = [tuple(c * 7 + rng.randint(-1, 1) for c in q) for q in qs]
        # actual phi at constructed apexes
        r = rand_vec(rng, 10**6); ph = [sum(phi_parts(H, k, qs[k], r)[:2]) for k in range(n)]
        print(json.dumps(dict(lab=lab, n=n, x=x, sum_min_phi=sum(mins), sup_est=sup_est, N_val=x - sum(minP),
              D_direct=D, x_minus_phi_at_q=x - sum(ph), mins=mins, secs=round(time.time()-t0, 1))), flush=True)
    except (Degenerate, AssertionError, ZeroDivisionError) as e:
        print('skip', lab, repr(e), flush=True)
