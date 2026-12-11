"""N1: exact counts |W_{e4}|, |W_{e4} cap P|, deg, q, X(flat) = N'(e4)/2 on the shipped P339 maximisers (oriented copies and
all other flat_*.npy), compared with the claimed laws |W| = 2k^2, P = (3k^2-k+2)/2."""
import sys, glob, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *
PK = '/home/claude/pkg/batch3-review-2026-12-10/code/p339/'
e4 = np.array([0, 0, 0, 1.])
print(f"{'map':28s} {'V':>2s} {'k':>2s} {'deg':>3s} {'q':>3s} {'F':>3s} {'|W|':>4s} {'2k^2':>4s} {'P':>3s} {'law':>4s} {'P-F/2':>6s} {'M+-F/4':>7s} {'M+-D':>5s} {'X':>5s} {'maxrow-h':>8s} {'maxpair-h':>9s} stable")
for f in sorted(glob.glob(PK + 'flat_*.npy'), key=lambda s: (len(np.load(s)), s)):
    C = orient(np.load(f)); V = len(C); k = (V - 3) // 2; h = h_of(V); F = V * (V - 3) // 2; s = signs(C); d = degree(C)
    W = W_mask(C, e4[None])[:, 0]; nW = int(W.sum()); P = int((W & (s > 0)).sum())
    cnt = row_pos_counts(C, W[:, None], s)[:, 0]; X = np.maximum(cnt - h, 0).sum() / 2
    # per-pair (my guess: pairs of rows) excess in the flat limit: max over row pairs of (W_e^+ + W_e'^+)/2 - h
    pair = max((cnt[a] + cnt[b]) / 2 for a in range(V) for b in range(a + 1, V)) - h
    # stability under 1e-6 perturbation of n
    rng = np.random.default_rng(0); stable = all(int((W_mask(C, (e4 + 1e-6 * rng.standard_normal(4))[None])[:, 0] & (s > 0)).sum()) == P for _ in range(20))
    law = (3 * k * k - k + 2) // 2
    print(f"{f.split('/')[-1][:-4]:28s} {V:2d} {k:2d} {d:3d} {(s<0).sum():3d} {F:3d} {nW:4d} {2*k*k:4d} {P:3d} {law:4d} {P-F/2:+6.1f} {P/2-F/4:+7.2f} {P/2-D_of(V):+5.1f} {X:5.1f} {cnt.max()/2-h/2:+8.1f} {pair:+9.1f} {stable}")
