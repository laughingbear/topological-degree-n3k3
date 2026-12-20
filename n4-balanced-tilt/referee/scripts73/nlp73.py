import sys
from fractions import Fraction as F
from lp73 import solve_box
use = sys.argv[1].split(',')
def f(a, b):
    v = solve_box((a, a, b, b), use)[0]; return -1 if v is None else v
best = (0, 0, 0)
for i in range(0, 201):
    for k in range(0, 61):
        a = F(i, 400); b = F(k, 1200)
        if a + b > F(1, 2): continue
        v = f(a, b)
        if v > best[0]: best = (v, a, b)
print('coarse', float(best[0]), float(best[1]), float(best[2]))
v, a, b = best; h = F(1, 1600)
for it in range(40):
    imp = False
    for da in (-h, 0, h):
        for db in (-h, 0, h):
            aa, bb = a + da, b + db
            if aa < 0 or bb < 0 or aa + bb > F(1, 2): continue
            w = f(aa, bb)
            if w > v + 1e-13: v, a, b, imp = w, aa, bb, True
    if not imp: h /= 2
print(use, 'max x ~', v, 'at a,b =', float(a), float(b), ' kappa ~', v/2)
