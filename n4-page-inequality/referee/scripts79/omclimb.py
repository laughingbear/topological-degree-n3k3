"""Climb over H maximising Omega_page on minimising-P pages (reviewer's exact combinatorial code). Logs Omega_page/n."""
import sys, json, random, time
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
import pages, omega_rev
src, hours, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed)
H = [tuple(p) for p in json.load(open(src))['H']]
def ev(H):
    try:
        x = x_of(H, 0)
        if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]
        r = rvec(random.Random(3), 10**7); ws, SP = pages.min_pages(H, random.Random(4), r)
        R = omega_rev.analyse(H, ws, mode='page', M=10**12, do_max=False, check_loops=0)
        return R['Omega_min'], R
    except Exception: return None, None
best, R = ev(H); print(json.dumps({'start': best, 'x': R and R['x'], 'n': len(H)}), flush=True)
t0 = time.time(); it = 0
while time.time() - t0 < hours*3600:
    it += 1; H2 = list(H)
    for _ in range(rng.choice([1, 1, 2])):
        i = rng.randrange(len(H)); H2[i] = tuple(c + int(rng.gauss(0, 1)*2*10**5) for c in H2[i])
    v, R2 = ev(H2)
    if v is not None and v >= best:
        if v > best: print(json.dumps({'it': it, 'Omega_page': v, 'x': R2['x'], 'SP': R2['SP'], 'tau': R2['tau'], 'ratio': round(v/len(H), 3),
                                       'secs': round(time.time()-t0), 'H': H2}), flush=True)
        H, best = H2, v
print(json.dumps({'done': it, 'best': best}), flush=True)
