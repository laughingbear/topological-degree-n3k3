import numpy as np, math
from fractions import Fraction as Fr
from geom import *
D = "/home/claude/blitz-D-2026-12-26/step5/cp-prove/"
for name, A, R in [("honeylp_3_3_walk_1.npz",3,3),("honeylp_3_3_walk_2.npz",3,3),("honeylp_2_3_walk_1.npz",2,3),("honeylp_3_2_walk_1.npz",3,2),("honeylp_2_2_walk_1.npz",2,2)]:
    d_ = np.load(D+name, allow_pickle=False)
    ang, s, d, th = [d_[k].astype(float) for k in ("ang", "s", "d", "th")]
    w, A, B, C = honey_walk(A, R); m = A+B+C
    zq = [(Fr(math.cos(a)), Fr(math.sin(a))) for a in ang]; sq = [Fr(float(v)) for v in s]; dq = [Fr(float(v)) for v in d]
    sw = central_sweep(zq, sq, dq, A, A+B)
    def nm(T): return (T[0]+1, T[1]-A+1, T[2]-A-B+1)
    tiles = all(sw[i][0][1] == sw[i+1][0][0] for i in range(len(sw)-1)) and sw[0][0][0] is None and sw[-1][0][1] is None
    print(name, "all real theta:", len(sw), "central triangles; intervals tile the real line:", tiles)
    print("  ", [(nm(T), "*" if nm(T) not in w else "") for iv, T in sw])
    print("   times", [round(float(iv[0]),4) if iv[0] is not None else None for iv, T in sw], "listed", [round(float(x),4) for x in th])
