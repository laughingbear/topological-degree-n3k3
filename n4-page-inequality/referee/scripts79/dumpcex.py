import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from coh_rev import *
from pages import min_pages
sys.path[:0] = ['/home/claude/w15/lib', '/home/claude/review78']
from r69 import rec
C = '/home/claude/review79/code/'
out = []
for lab, H in [('best_T5_22_7613', [tuple(p) for p in json.load(open(C + 'best_T5_22_7613.json'))['H']]), ('rec11', rec(11, random.Random(11)))]:
    sd = 0; rng = random.Random(sd); x = x_of(H, sd)
    if x < 0: H = [(-a, b, c, d) for (a, b, c, d) in H]; x = x_of(H, sd)
    r = rvec(rng, 10**7)
    choices = [('minP', min_pages(H, rng, r)[0])] + [('rand%d' % i, rand_pages(H, rng)) for i in range(6)]
    for name, ws in choices:
        for si, qs in enumerate(systems(H, ws, r, rng)):
            m = measure(H, qs, x, rng)
            if m['inc'] == 0 and m['A'] - m['tau'] > 1:
                # re-verify with fresh randomness
                m2 = measure(H, qs, x, random.Random(99))
                out.append({'label': lab, 'choice': name, 'sys': 'ab'[si], 'H': H, 'q': qs, 'x': x, 'A': m['A'], 'A_recheck': m2['A'], 'A_ident': m['A_ident'], 'tau': m['tau'], 'SP': m['SP'], 's': m['s'], 'inc': m['inc']})
                print(lab, name, 'ab'[si], m['A'], m2['A'], m['A_ident'], m['tau'], m['SP'], m['s'])
json.dump(out, open('A_gt_tau_cex.json', 'w'))
