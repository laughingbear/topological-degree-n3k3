"""Pattern of the P339 maximisers at n = e4: for each row a and column k print '+' (positive, in W), '-' (negative, in W),
'.' (positive, not in W), ',' (negative, not in W).  Also heights h_v = <C_v, e4> sign pattern."""
import sys, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *
PK = '/home/claude/pkg/batch3-review-2026-12-10/code/p339/'
e4 = np.array([0, 0, 0, 1.])
for f in ['flat_V9_random_s1_or', 'flat_V11_random_s3_or', 'flat_V13_random_s5_or', 'flat_V15_anneal_s24_or']:
    C = orient(np.load(PK + f + '.npy')); V = len(C); s = signs(C); W = W_mask(C, e4[None])[:, 0]; R = rows(V)
    print(f"== {f}: heights sign {''.join('+' if x > 0 else '-' for x in C[:, 3])}, |h| = {np.round(np.abs(C[:,3]),2)}")
    for a in range(V):
        line = ''.join(('+' if s[t] > 0 else '-') if W[t] else ('.' if s[t] > 0 else ',') for t in R[a])
        print(f"  row {a:2d}: {line}   W^+ = {sum(W[t] and s[t]>0 for t in R[a])}")
