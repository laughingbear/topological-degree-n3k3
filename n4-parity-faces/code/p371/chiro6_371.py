"""P371: exhaustive enumeration of uniform rank-3 chirotopes on 6 labelled elements t0..t5 (sign functions on the 20 triples,
alternating, satisfying every 3-term Grassmann-Pluecker relation).  For rank 3 and <= 8 elements every uniform oriented matroid is
realisable (Goodman-Pollack: pseudoline arrangements with <= 8 lines are stretchable), so this list covers every generic configuration
of 6 vectors in R^3 (up to the sign data used here).
A block face T(a,b) has t0..t5 = a-1, a, a+1, b-1, b, b+1.  A 4-set is crossing iff its Cramer signs are all equal.
Mixed gluing question: when X-low = {t2,t3,t4,t5} and Y-up = {t0,t1,t2,t3} both cross (both on the cycle, edges t0t1, t4t5),
is D_X * D_Y (D_X = chi(t3,t4,t5), D_Y = chi(t0,t1,t2)) determined by the tile pattern
((a,b) = {t0,t1,t3,t4}, (a,b+1) = {t0,t1,t4,t5}, (a+1,b) = {t1,t2,t3,t4}, (a+1,b+1) = {t1,t2,t4,t5})?
Same for Y-low = {t0,t1,t2,t5} (edge t3t4) with X-up = {t0,t3,t4,t5} (edge t1t2).
Also re-derives, as controls, P368 Lemma 3 (X-low: iota(a+1,j) = D_X) and the row/column rules.
usage: python3 chiro6_371.py OUT.log"""
import sys, itertools, collections
import numpy as np
TR = list(itertools.combinations(range(6), 3)); TI = {t: i for i, t in enumerate(TR)}
def sgnperm(p):
    p = list(p); s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s
def chi_idx(a, b, c):
    t = tuple(sorted((a, b, c))); return TI[t], sgnperm((a, b, c))
# all 2^20 sign vectors as an int8 matrix (bit i -> triple i negative)
M = 1 << 20
bits = ((np.arange(M, dtype=np.uint32)[:, None] >> np.arange(20, dtype=np.uint32)) & 1).astype(np.int8)
X = 1 - 2 * bits          # +1 / -1
def col(a, b, c):
    i, s = chi_idx(a, b, c); return s * X[:, i]
ok = np.ones(M, dtype=bool)
for sg in range(6):
    rest = [x for x in range(6) if x != sg]
    for a, b, c, d in itertools.combinations(rest, 4):
        t1 = col(sg, a, b) * col(sg, c, d)
        t2 = -col(sg, a, c) * col(sg, b, d)
        t3 = col(sg, a, d) * col(sg, b, c)
        ok &= ~((t1 == t2) & (t2 == t3))     # uniform: the three terms must not all have one sign
chis = X[ok]
out = ['uniform rank-3 chirotopes on 6 labelled elements: %d' % len(chis)]
def crossing(ch, Q):
    a, b, c, d = sorted(Q)
    def cc(x, y, z):
        i, s = chi_idx(x, y, z); return s * ch[:, i]
    s0, s1, s2, s3 = cc(b, c, d), -cc(a, c, d), cc(a, b, d), -cc(a, b, c)
    return (s0 == s1) & (s1 == s2) & (s2 == s3)
def cc(ch, x, y, z):
    i, s = chi_idx(x, y, z); return s * ch[:, i]
pat_sets = {'(a,b)': (0, 1, 3, 4), '(a,b+1)': (0, 1, 4, 5), '(a+1,b)': (1, 2, 3, 4), '(a+1,b+1)': (1, 2, 4, 5)}
P = np.stack([crossing(chis, q) for q in pat_sets.values()], axis=1).astype(int)
pat = P[:, 0] * 8 + P[:, 1] * 4 + P[:, 2] * 2 + P[:, 3]
DX = cc(chis, 3, 4, 5); DY = cc(chis, 0, 1, 2)
for name, A, B in (('Xlow+Yup', (2, 3, 4, 5), (0, 1, 2, 3)), ('Ylow+Xup', (0, 1, 2, 5), (0, 3, 4, 5))):
    m = crossing(chis, A) & crossing(chis, B)
    out.append('%s: %d chirotopes with both crossing' % (name, int(m.sum())))
    for p in range(16):
        sel = m & (pat == p)
        if not sel.any():
            continue
        prod = DX[sel] * DY[sel]
        vals = sorted(set(prod.tolist()))
        out.append('  pattern %s%s%s%s: %6d chirotopes, D_X*D_Y in %s' % ((p >> 3) & 1, (p >> 2) & 1, (p >> 1) & 1, p & 1, int(sel.sum()), vals))
# controls: P368 Lemma 3 X-low: X crossing => iota(a+1,b) = iota(a+1,b+1) = D_X, iota(i,j) = -chi(i, j-1, j)
mX = crossing(chis, (2, 3, 4, 5))
io_a1b = -cc(chis, 2, 3, 4); io_a1b1 = -cc(chis, 2, 4, 5)
out.append('control Lemma 3 X-low on %d chirotopes: iota(a+1,b)=D_X %s, iota(a+1,b+1)=D_X %s' % (
    int(mX.sum()), bool(np.all(io_a1b[mX] == DX[mX])), bool(np.all(io_a1b1[mX] == DX[mX]))))
# control column rule: (a,b),(a,b+1) both crossing => iota opposite
m2 = crossing(chis, (0, 1, 3, 4)) & crossing(chis, (0, 1, 4, 5))
out.append('control column rule on %d: %s' % (int(m2.sum()), bool(np.all(-cc(chis, 0, 3, 4)[m2] == cc(chis, 0, 4, 5)[m2]))))
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
print('\n'.join(out))
