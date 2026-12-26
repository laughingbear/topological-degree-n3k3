# B385 claim 5: honeylp_*.npz, float check with tolerance, then exact check on rationalised data
import numpy as np, glob, math, os
from fractions import Fraction as Fr
from geom import *
D = "/home/claude/blitz-D-2026-12-26/step5/cp-prove/"
TOL = 1e-9
for f in sorted(glob.glob(D+"honeylp_*.npz")):
    d_ = np.load(f, allow_pickle=False)
    ang, s, d, th = [d_[k].astype(float) for k in ("ang", "s", "d", "th")]
    name = os.path.basename(f); A, R = map(int, name.split("_")[1:3]); kind = name.split("_")[3]
    w, A, B, C = honey_walk(A, R); m = A+B+C
    assert len(ang) == m and all(ang[i] < ang[i+1] for i in range(m-1)) and ang[-1]-ang[0] < 2*math.pi
    W = [to_idx(x, A, B) for x in w]
    if kind == "members": W = [to_idx(x, A, B) for x in w if sum(x) == A+C+2]
    assert len(W) == len(th), (len(W), len(th))
    inc = all(th[i] < th[i+1] for i in range(len(th)-1))
    # float check: normalised height above the plane H_l = G/O for every other corner
    zf = [(math.cos(a), math.sin(a)) for a in ang]
    worst = 1e9
    for T, t in zip(W, th):
        h = [s[i]+t*d[i] for i in range(m)]
        for l in range(m):
            if l in T: continue
            worst = min(worst, G(zf, h, T, l)/O(zf, *T))
    # exact: every float is a dyadic rational; z := exact value of the floats cos, sin (a rational polygon near the circle)
    zq = [(Fr(x), Fr(y)) for x, y in zf]; sq = [Fr(float(v)) for v in s]; dq = [Fr(float(v)) for v in d]; tq = [Fr(float(v)) for v in th]
    conv = strictly_convex(zq)
    ex_ok = True; 
    for T, t in zip(W, tq):
        iv = life(zq, sq, dq, T)
        if iv is None or not ((iv[0] is None or iv[0] < t) and (iv[1] is None or t < iv[1])): ex_ok = False
    sw = central_sweep(zq, sq, dq, A, A+B)
    seq = [T for _, T in sw]
    lo, hi = tq[0], tq[-1]
    part = [T for iv, T in sw if (iv[1] is None or iv[1] > lo) and (iv[0] is None or iv[0] < hi)]
    it = iter(seq); sub = all(any(x == y for y in it) for x in W)
    def nm(T): return (T[0]+1, T[1]-A+1, T[2]-A-B+1)
    extra = [nm(T) for T in part if T not in W]
    print("%-28s m=%2d %s=%2d times increasing=%s | FLOAT min height above plane=%.3e (tol %g: %s) | EXACT(rationalised): convex=%s each listed triangle is a strict lower face at its listed time=%s; listed sequence is a subsequence of the exact sweep=%s; sweep between first and last listed time has %d central triangles, extra ones: %s"
          % (name, m, kind, len(W), inc, worst, TOL, worst > TOL, conv, ex_ok, sub, len(part), extra))
