# Referee B2 extra (P293 fine print): which sets {0,x,R,R+1}+{c,c+1}, x in 1..R-1, added to F_R (full / views) or to the six F6 shapes
# (rung 3), forbid j 2 j?  Singles and pairs.   python3 b2_xpairs.py R
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, sys_FR, word_sat
R = int(sys.argv[1]); J = R + 2; j = R // 2; cols = [J, J + 1, J + 2]
F6 = [(0, 1, 2, 3), (0, 2, 3, 4), (0, 3, 4, 5), (0, 4, 5, 6), (0, 1, 3, 5), (0, 1, 5, 6)]
def test(base, xs):
    e = Enc()
    if base == "F6":
        for c in cols:
            for A in F6: e.gp6(A + (c, c + 1))
    else: sys_FR(e, R, cols, base)
    for c in cols:
        for x in xs: e.gp6((0, x, R, R + 1, c, c + 1))
    return word_sat(e, R, J, [j, 2, j])
for base in (["full", "views"] + (["F6"] if R == 6 else [])):
    singles = [x for x in range(1, R) if not test(base, [x])]
    pairs = [p for p in itertools.combinations(range(1, R), 2) if not test(base, list(p))]
    print(f"R={R} base {base:5s}: single x forbidding {j}2{j}: {singles}; pairs (x, x') forbidding it: {pairs}; all x: {'UNSAT' if not test(base, list(range(1, R))) else 'SAT'}", flush=True)
