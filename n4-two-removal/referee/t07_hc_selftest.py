import sys, random
sys.path.insert(0, '/home/claude/referee')
import numpy as np
from hc import Ev, cyc_opt, exact_check
from ref_core import rand_map, costs
rng = random.Random(3)
n = 0
for V in (7, 9, 10, 12, 14):
    ev = Ev(V)
    for _ in range(20 if V < 14 else 5):
        C = rand_map(V, 50, rng); d, c, a = costs(C)
        d2, a2, m = ev(np.array(C, float)); assert d2 == d and list(a2) == a; n += 1
print("float evaluator agrees with exact costs on", n, "random integer maps")
for V in (7, 9, 11, 13, 15, 17, 19, 21):
    Ci, d, c, a = exact_check(cyc_opt(V), 10**9)
    print("cyclic optimum (rounded x1e9, exact eval) V=%d: deg=%d D(V)=%d c=%s a-b=%s" % (V, d, (V - 1) * (V - 3) // 8, sorted(set(c)), sorted(set(x - (V - 3) // 2 for x in a))))
