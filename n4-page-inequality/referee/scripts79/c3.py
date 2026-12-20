import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from pages import min_pages
from omega_rev import analyse, load
f = sys.argv[1]; which = sys.argv[2]; Ls = [int(a) for a in sys.argv[3:]]
H, _ = load(f); n = len(H)
x = x_of(H)
if x < 0:
    H = [(-a, b, c, d) for (a, b, c, d) in H]; x = x_of(H)
if which == 'mine':
    rng = random.Random(5); r = rvec(rng, 10**7)
    ws, SminP = min_pages(H, rng, r)
else:
    sys.path[:0] = ['/home/claude/omega', '/home/claude/w15', '/home/claude/w15/lib', '/home/claude/review78']
    import page
    H0, _ = load(f); rng = random.Random(2); xx = page.xH(H0, rng)
    if xx < 0: page.xH(H, rng)          # replicate win.py's rng stream (SEED=2)
    pp = [page.min_page(H, k, rng) for k in range(n)]
    ws = [w for P, w in pp]; SminP = sum(P for P, w in pp)
for L in Ls:
    sw = [max(abs(c) for c in w) for w in ws]; sv = [max(abs(c) for c in H[k]) for k in range(n)]
    qs = [tuple(ws[k][i] - L*(H[k][i] + H[(k+1) % n][i]) for i in range(4)) for k in range(n)] if which == 'theirs' else \
         [tuple(ws[k][i]*sv[k] - L*sw[k]*(H[k][i] + H[(k+1) % n][i]) for i in range(4)) for k in range(n)]
    R = analyse(H, qs, pts=ws, do_max=True)
    R.update({'file': f.split('/')[-1], 'pages': which, 'L': L, 'SminP': SminP, 'lower_bound': R['x'] - R['SNmOutW'] - R['tau']})
    print(json.dumps(R), flush=True)
