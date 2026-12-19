import lp71
from lp71 import *
ob = lp71.build
lp71.build = lambda extra, qside, fullI=True, refined=True: ob(extra, qside, fullI=False, refined=False)
for nm, ex in [('no full-I, A44 (I),(II),(III) + |x2-2x|<=a + |x2|<=3b', [twoxa, x2Cb(3)]), ('no full-I + Fable s', [twoxa, fable_s]), ('no full-I, baseline', [twoxa])]:
    val, U, ok, xr, feas, pt = solve_exact(ex, False); print(nm, '->', U, ok, feas, 'kappa', U/2, pt)
