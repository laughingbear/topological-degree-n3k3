"""Climb over H minimising the EXACT G (reviewer's pencil.exact_G: 4-state cyclic DP over all cells and sides).
variant 'P2' (tau=minus) or 'all' (tau=both). G < 0 is a violation."""
import sys, json, random, time
sys.path.insert(0, '/home/claude/review80/rev')
import pencil
src, hours, seed, var = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
rng = random.Random(seed)
d = json.load(open(src)); H = [tuple(p) for p in d['H']]
TAU = 'both' if var == 'all' else 'minus'
def ev(H):
    try:
        x = pencil.xH(H)
        if x < 0: H = [(-a, b, c, e) for (a, b, c, e) in H]; x = pencil.xH(H)
        g, _ = pencil.exact_G(H, x, 1, TAU); return g, x
    except Exception: return None, None
best, x = ev(H); print(json.dumps({'variant': var, 'start': best, 'x': x, 'n': len(H)}), flush=True)
t0 = time.time(); it = 0
while time.time() - t0 < hours*3600:
    it += 1; H2 = list(H)
    for _ in range(rng.choice([1, 1, 2])):
        i = rng.randrange(len(H)); H2[i] = tuple(c + int(rng.gauss(0, 1)*2*10**5) for c in H2[i])
    g, x2 = ev(H2)
    if g is not None and g <= best:
        if g < best: print(json.dumps({'it': it, 'G': g, 'x': x2, 'secs': round(time.time()-t0), 'H': H2}), flush=True)
        H, best = H2, g
print(json.dumps({'done': it, 'best': best}), flush=True)
