import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from pages import min_pages
from omega_rev import analyse, load
f = sys.argv[1]; which = sys.argv[2]
H0, _ = load(f); n = len(H0)
x = x_of(H0); H = H0 if x >= 0 else [(-a, b, c, d) for (a, b, c, d) in H0]
out = []
if which == 'mine':
    for s in range(3):
        rng = random.Random(100 + s); r = rvec(rng, 10**7)
        try:
            ws, SminP = min_pages(H, rng, r)
            R = analyse(H, ws, mode='page', do_max=True, seed=s)
        except Degen as e:
            print(json.dumps({'file': f, 'seed': s, 'degen': str(e)})); continue
        R.update({'file': f.split('/')[-1], 'pages': 'mine', 'seed': s, 'SminP': SminP, 'lower_bound': R['x'] - SminP - R['tau']})
        print(json.dumps(R), flush=True)
else:
    sys.path[:0] = ['/home/claude/omega', '/home/claude/w15', '/home/claude/w15/lib', '/home/claude/review78']
    import page
    for seed in range(1, 6):
        rng = random.Random(seed); xx = page.xH(H0, rng)
        if xx < 0: page.xH(H, rng)
        try:
            pp = [page.min_page(H, k, rng) for k in range(n)]
        except Exception as e:
            print(json.dumps({'seed': seed, 'their_pages_err': repr(e)})); continue
        ws = [w for P, w in pp]; SminP = sum(P for P, w in pp)
        try:
            R = analyse(H, ws, mode='page', do_max=True, seed=seed)
        except Degen as e:
            print(json.dumps({'file': f, 'seed': seed, 'degen': str(e)})); continue
        R.update({'file': f.split('/')[-1], 'pages': 'theirs', 'seed': seed, 'SminP': SminP, 'lower_bound': R['x'] - SminP - R['tau']})
        print(json.dumps(R), flush=True)
