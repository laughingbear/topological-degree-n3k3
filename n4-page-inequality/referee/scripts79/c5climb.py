import sys, json, random, time
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from pages import page_points, P_page
import coh_rev
from omega_rev import load
f = sys.argv[1]; secs = float(sys.argv[2]); seed = int(sys.argv[3])
H, _ = load(f) if f.endswith('.json') else (None, None)
if H is None:
    sys.path[:0] = ['/home/claude/w15/lib', '/home/claude/review78']; from r69 import rec; H = rec(int(f[3:]), random.Random(int(f[3:])))
n = len(H); x = x_of(H)
if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]; x = x_of(H)
rng = random.Random(seed); r = rvec(rng, 10**7)
cells = [page_points(H, k, rng) for k in range(n)]
P = [[[P_page(H, k, w, r), P_page(H, k, neg(w), r)] for w in cells[k]] for k in range(n)]
def tau1(k, w):
    q = [None]*n; q[k] = w
    a = Dk(H, q, k, H[(k-1) % n]); b = Dk(H, q, k, H[(k+2) % n]); return 1 if a > 0 > b else 0
TA = [[[tau1(k, w), tau1(k, neg(w))] for w in cells[k]] for k in range(n)]
cohc = {}
def coh(k, ck, ckm):   # base sides
    key = (k, ck, ckm)
    if key not in cohc:
        q = [None]*n; q[k] = cells[k][ck]; q[(k-1) % n] = cells[(k-1) % n][ckm]
        cohc[key] = coh_rev.coherent(H, q, k, r, rng)
    return cohc[key]
def gap(cs):
    best = None
    for s0 in (0, 1):
        sides = [s0] + [0]*(n-1)
        for k in range(1, n):
            c = coh(k, cs[k], cs[k-1]); sides[k] = sides[k-1] if c else 1 - sides[k-1]
        inc0 = (coh(0, cs[0], cs[n-1]) == (sides[0] == sides[n-1]))
        g = x - sum(P[k][cs[k]][sides[k]] for k in range(n)) - sum(TA[k][cs[k]][sides[k]] for k in range(n))
        val = (g, 0 if inc0 else 1)
        if best is None or val[0] > best[0]: best = val
    return best
t0 = time.time(); overall = None
while time.time() - t0 < secs:
    cs = [rng.randrange(len(cells[k])) for k in range(n)]; cur = gap(cs)
    improved = True
    while improved and time.time() - t0 < secs:
        improved = False
        for k in rng.sample(range(n), n):
            for c in range(len(cells[k])):
                cs2 = list(cs); cs2[k] = c; g = gap(cs2)
                if g[0] > cur[0]: cs, cur, improved = cs2, g, True
    if overall is None or cur[0] > overall[0]: overall = cur
print(json.dumps({'f': f.split('/')[-1], 'n': n, 'x': x, 'best_gap': overall[0], 'inc_vertex0_at_best': overall[1], 'secs': secs}), flush=True)
