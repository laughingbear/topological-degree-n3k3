# B385: Lemma 1/2 checks (exact, rationalised data) on the realised honeycomb files, for the group X and (after cyclic relabelling) for Y and Z
import numpy as np, glob, math, os
from fractions import Fraction as Fr
from geom import *
from test_lemmas import lemma12
D = "/home/claude/blitz-D-2026-12-26/step5/cp-prove/"
tot = {}
for f in sorted(glob.glob(D+"honeylp_*_walk_*.npz")):
    d_ = np.load(f, allow_pickle=False); name = os.path.basename(f); A, R = map(int, name.split("_")[1:3])
    w, A, B, C = honey_walk(A, R); m = A+B+C
    z = [(Fr(math.cos(a)), Fr(math.sin(a))) for a in d_["ang"]]; s = [Fr(float(v)) for v in d_["s"]]; d = [Fr(float(v)) for v in d_["d"]]
    for rot, (p, q), lab in [(0, (A, A+B), "X"), (A, (B, B+C), "Y as first group"), (A+B, (C, C+A), "Z as first group")]:
        rz = z[rot:]+z[:rot]; rs = s[rot:]+s[:rot]; rd = d[rot:]+d[:rot]
        st = lemma12(1, m, p, q, data=(rz, rs, rd), label=name+" "+lab)
        for k, v in st.items(): tot[k] = tot.get(k, 0)+v
print("TOTAL", tot)
