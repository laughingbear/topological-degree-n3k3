import sys, random, json, glob
sys.path[:0] = ['/home/claude/review76/work', '/home/claude/w46', '/home/claude/arch/review73/work']
from f14 import *
rng = random.Random(7630)
for f in sorted(glob.glob(sys.argv[1])):
    d = json.load(open(f)); H = [tuple(p) for p in d['H']]; n = len(H)
    x = xH(H, rng)
    if x < 0: H = [(-a, b, c, e) for (a, b, c, e) in H]; x = -x
    r = rand_vec(rng, 10**6)
    oms = [[phi_parts(H, k, rand_vec(rng, 10**6), r)[2] for _ in range(6)] for k in range(n)]
    Wv = x - sum(max(0, min(o)) for o in oms); Wv2 = x - sum(max(0, max(o)) for o in oms)
    mins = []; mP = []; qs = []
    for k in range(n):
        best, bP = min_phi(H, k, rng, nth=240); mins.append(best[0]); mP.append(bP)
        qs.append(apex_from(H, k, best[1], best[2], best[3], best[4]))
    D = None
    for t in range(4):
        try: D = DH_direct(H, qs, rng)[0]; break
        except Degenerate: qs = [tuple(c*7 + rng.randint(-1, 1) for c in q) for q in qs]
    ph = sum(sum(phi_parts(H, k, qs[k], r)[:2]) for k in range(n))
    print(json.dumps(dict(f=f, n=n, x=x, W_range=[Wv2, Wv], N=x - sum(mP), T5_sup_est=x - sum(mins), x_minus_phi_at_built_q=x - ph, D_direct=D)), flush=True)
