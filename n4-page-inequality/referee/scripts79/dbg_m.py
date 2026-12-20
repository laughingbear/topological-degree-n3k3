import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from chain import Arr
from omega_rev import hp_crossings, load
sys.path[:0] = ['/home/claude/omega', '/home/claude/w15', '/home/claude/w15/lib', '/home/claude/review78']
import page
H, _ = load('../code/best_W_18_7611.json'); n = len(H)
rng = random.Random(2); x = page.xH(H, rng)
if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]; x = page.xH(H, rng)
pp = [page.min_page(H, k, rng) for k in range(n)]; ws = [w for P, w in pp]
print('x', x, 'SminP', sum(P for P, w in pp))
json.dump({'H': H, 'ws': ws}, open('w18_pages_theirs.json', 'w'))
L = int(sys.argv[1])
qs = [tuple(ws[k][i] - L*(H[k][i] + H[(k+1) % n][i]) for i in range(4)) for k in range(n)]
arr = Arr(H, qs, 0, pts=ws); r = rvec(random.Random(3), 10**7)
for M in (10**6, 10**9, 10**12, 10**15):
    cr = hp_crossings(H, qs, pushoff(H, M), r)
    sig = [(k, l, io, inW, arr.locate(k, c)) for k in range(n) for (l, io, inW, ts, c) in cr[k]]
    print(M, len(sig), hash(tuple(sig)) % 10**6, sum(1 for s in sig if s[2] == -1 and s[3]))
