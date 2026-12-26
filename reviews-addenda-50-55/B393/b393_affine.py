# B393: exact test that the scaled margins are affine in the pair used after the stated division.
from fractions import Fraction as F
import random
from b393_proof import quartics, ev, W
random.seed(393)
bad = 0; n = 0
forms = {'plain (tau,q)': lambda x, y: (1 + y, x, 1 + W * y),
         'by tau (nu,r)': lambda x, y: (x + y, F(1), x + W * y),
         'by q (mu,t)': lambda x, y: (x + 1, y, x + W)}
for name, fm in forms.items():
    for trial in range(200):
        x0, x1, y0, y1 = [F(random.randint(-10**6, 10**6), random.randint(1, 10**6)) for _ in range(4)]
        delta = random.choice([-1, 0, 1, 2, 3, 4]); v = F(4) ** (-delta)
        u = F(4) ** random.randint(-6, 6)
        vals = {}
        for (i, x) in enumerate((x0, x1)):
            for (j, y) in enumerate((y0, y1)):
                mL, mR, s, k = quartics(*fm(x, y), v)
                vals[i, j] = (ev(mL, u), ev(mR, u))
        xm = (x0 + x1) / 2; ym = (y0 + y1) / 2
        mL, mR, s, k = quartics(*fm(xm, ym), v)
        for side in (0, 1):
            n += 1
            if vals[0, 0][side] + vals[1, 1][side] != vals[0, 1][side] + vals[1, 0][side]: bad += 1
            if 4 * (ev(mL, u), ev(mR, u))[side] != sum(vals[i, j][side] for i in (0, 1) for j in (0, 1)): bad += 1
print('affinity tests (no mixed term; midpoint = mean of the four corners):', n, 'cases, violations:', bad)
