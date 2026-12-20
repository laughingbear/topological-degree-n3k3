import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from coh_rev import *
from pages import min_pages
sys.path[:0] = ['/home/claude/w15/lib', '/home/claude/review78']
from r69 import rec
C = '/home/claude/review79/code/'
which = sys.argv[1]; nrand = int(sys.argv[2])
srcs = []
if which == 'named':
    for f in ['best_W_10_7611', 'best_W_14_7611', 'best_W_18_7611', 'best_W_24_7611', 'best_T5_10_7612', 'best_T5_14_7612',
              'best_T5_18_7612', 'best_T5_18_7615', 'best_T5_22_7613', 'best_N_12_7614', 'best_N_18_7614', 'best_N_24_7614']:
        srcs.append((f, [tuple(p) for p in json.load(open(C + f + '.json'))['H']]))
    srcs.append(('appB', [tuple(p) for p in json.load(open(C + 'omega/appB.json'))['H']]))
    srcs += [(f'rec{n}', rec(n, random.Random(n))) for n in range(7, 26, 2)]
else:
    a, b = int(sys.argv[3]), int(sys.argv[4])
    for s in range(a, b):
        n = [8, 9, 10, 12, 14, 16][s % 6]; rg = random.Random(777000 + s)
        srcs.append((f'myrand{n}#{s}', [rvec(rg, 10**6) for _ in range(n)]))
for lab, H in srcs:
    for sd in range(4):
        try:
            rng = random.Random(sd); x = x_of(H, sd)
            if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]; x = x_of(H, sd)
            r = rvec(rng, 10**7)
            choices = [('minP', min_pages(H, rng, r)[0])] + [('rand%d' % i, rand_pages(H, rng)) for i in range(nrand)]
            for name, ws in choices:
                for si, qs in enumerate(systems(H, ws, r, rng)):
                    m = measure(H, qs, x, rng); m.update({'label': lab, 'n': len(H), 'choice': name, 'sys': 'ab'[si]})
                    print(json.dumps(m), flush=True)
            break
        except Degen as e:
            print(json.dumps({'label': lab, 'degen': str(e), 'seed': sd}), flush=True)
