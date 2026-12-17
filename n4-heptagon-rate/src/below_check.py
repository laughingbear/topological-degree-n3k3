# P496 control: below 3/2 the search must NOT find a potential for a heptagon that has a 3/2 cycle (here target H0, all 35 state
# signs = exact chain). Run with P496_P=29 P496_Q=20 (rate 1.45): expect WALK at a large trigger; with 3/2: expect POT, max phi 5.
import sys, time
from tree import *
hmask = int(sys.argv[1]); trig = int(sys.argv[2]); cube = [HV[j] if hmask >> j & 1 else -HV[j] for j in range(35)]
t0 = time.time(); e = Engine(FSLIST[4]); st, r = e.leaf(cube, trig)
print("rate", P_NUM, "/", Q_DEN, "exact chain of H mask", hmask, "trigger", trig, ":", st, ("max phi %d, classes %d" % (max(r.values()), len(r)) if st == 'POT' else "walk of %d columns, gain %d, Q*g - P*k = %d" % (len(r[1]), sum(r[1]), Q_DEN * sum(r[1]) - P_NUM * len(r[1]))), f"{time.time()-t0:.0f}s")
