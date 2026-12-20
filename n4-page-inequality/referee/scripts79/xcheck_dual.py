import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from coh_rev import *
from pages import min_pages
sys.path[:0] = ['/home/claude/omega', '/home/claude/w15', '/home/claude/w15/lib', '/home/claude/review78']
import dual
from r69 import rec
C = '/home/claude/review79/code/'
srcs = [(f, [tuple(p) for p in json.load(open(C + f + '.json'))['H']]) for f in ['best_W_10_7611', 'best_W_14_7611', 'best_W_18_7611', 'best_T5_18_7615', 'best_N_12_7614']]
srcs += [(f'rec{n}', rec(n, random.Random(n))) for n in (9, 11, 13)]
for lab, H in srcs:
    rng = random.Random(1); x = x_of(H)
    if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]; x = x_of(H)
    r = rvec(rng, 10**7)
    for name, ws in [('minP', min_pages(H, rng, r)[0])] + [('rand%d' % i, rand_pages(H, rng)) for i in range(3)]:
        for qs in systems(H, ws, r, rng):
            try:
                m = measure(H, qs, x, random.Random(5))
                t = dual.measure(H, qs, x, rvec(rng, 10**6), rvec(rng, 10**9))
            except Exception as e:
                print(lab, name, 'ERR', repr(e)); continue
            pairs = [('A', 'A_direct'), ('A_ident', 'A_ident'), ('SL', 'SL'), ('B', 'B'), ('sumIt', 'sum_I_t'), ('lkWskip', 'lk_Wskip'), ('s', 's')]
            diff = {a: (m[a], t[b]) for a, b in pairs if m[a] != t[b]}
            print(lab, name, 'inc', m['inc'], 'A', m['A'], 'Aid', m['A_ident'], 'tau', m['tau'], 'DIFF' if diff else 'same', diff)
