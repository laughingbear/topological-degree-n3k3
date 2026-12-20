import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import x_of, Degen
from chain import Arr
sys.path[:0] = ['/home/claude/omega', '/home/claude/w15', '/home/claude/w15/lib', '/home/claude/review78']
import page, bf
import numpy as np
d = json.load(open('/home/claude/review79/code/best_W_24_7611.json')); H0 = [tuple(p) for p in d['H']]; n = len(H0)
rng = random.Random(1); x = page.xH(H0, rng); H = H0
if x < 0: H = [(-a, b, c, e) for (a, b, c, e) in H0]; page.xH(H, rng)
pp = [page.min_page(H, k, rng) for k in range(n)]; ws = [w for P, w in pp]
mine = Arr(H, ws, 0)
myset = set(mine.ch)
N, Nf, basis, chambers, facets = bf.build(H, ws, 1)
theirs = list(chambers); drop = []; kept = []
for s in theirs:
    try: bf.exact_point_in(N, s, Nf=Nf); kept.append(s)
    except Exception:
        rows = np.array([s[l]*Nf[l] for l in range(n)]); v, _ = bf.lp_interior(rows); drop.append((s, v))
print(json.dumps({'mine': len(myset), 'theirs_total': len(theirs), 'kept': len(kept), 'dropped': len(drop),
  'dropped_in_mine': sum(1 for s, v in drop if s in myset), 'kept_not_in_mine': sum(1 for s in kept if s not in myset),
  'mine_not_in_theirs': sum(1 for s in myset if s not in set(theirs)), 'drop_margins': [v for s, v in drop]}), flush=True)
