import random, sys, math
from geom import *

rng = random.Random(65)

def gauss_lk(A, B, N=60):
    """crude float Gauss integral (independent check of lk_R3 on a few cases)."""
    import numpy as np
    def pts(P):
        P = np.array(P, float); out = []
        for i in range(len(P)):
            a, b = P[i], P[(i+1) % len(P)]
            for t in (np.arange(N) + 0.5) / N:
                out.append((a + t*(b-a), (b-a)/N))
        return out
    pa, pb = pts(A), pts(B)
    X = np.array([x for x, _ in pa]); dX = np.array([d for _, d in pa])
    Y = np.array([y for y, _ in pb]); dY = np.array([d for _, d in pb])
    r = X[:, None, :] - Y[None, :, :]
    num = np.einsum('ijk,ijk->ij', r, np.cross(dX[:, None, :], dY[None, :, :]))
    return (num / np.linalg.norm(r, axis=2)**3).sum() / (4*math.pi)

# Hopf link
A = [(-10, -10, 1), (10, -10, -1), (10, 10, 1), (-10, 10, -1)]
B = [(3, 1, -20), (5, -1, 20), (-27, 2, 21), (-26, -2, -19)]
print("Hopf lk_R3:", lk_R3(A, B), "gauss:", round(gauss_lk(A, B, 200), 3))

# lk_R3 vs gauss on a few random cases, p-independence
bad = 0
for it in range(30):
    A = rand_poly(5, 3, 30, rng); B = rand_poly(6, 3, 30, rng)
    try:
        l1 = lk_R3(A, B); l2 = lk_R3(A, B, p=(-31337, 2718, 999331)); l3 = lk_R3(B, A)
    except Degenerate:
        continue
    g = gauss_lk(A, B, 150)
    if not (l1 == l2 == l3 and abs(g - l1) < 0.2): bad += 1; print("mismatch", l1, l2, l3, g)
print("gauss/p-independence/symmetry mismatches:", bad)

# T1: 2 lk = sigma * sum c_ij, find global sigma
stats = {}
nz = 0; tot = 0; mism = 0; sig_seen = set(); bound_viol = 0; refine_viol = 0
for it in range(4000):
    L = rng.randint(3, 9); n = rng.randint(3, 9); R = rng.choice([3, 6, 20, 100])
    A = rand_poly(L, 3, R, rng)
    # make B often linked: random polygon near A
    B = rand_poly(n, 3, R, rng)
    try:
        lk = lk_R3(A, B); C, K = wedge_counts_R3(A, B)
    except Degenerate:
        continue
    S = sum(map(sum, C)); tot += 1
    if lk != 0: nz += 1
    if 2*lk == S: sig_seen.add(1)
    elif 2*lk == -S: sig_seen.add(-1)
    else: mism += 1
    if 2*lk not in (S, -S): pass
    # Lemma 2 per column
    for j in range(n):
        col = sum(C[i][j] for i in range(L)); kk = sum(K[i][j] for i in range(L))
        assert kk % 2 == 0 and abs(col) <= kk // 2 <= L // 2
    if 2*abs(lk) > min((L//2)*n, L*(n//2)): bound_viol += 1
    if 4*abs(lk) > sum(map(sum, K)): refine_viol += 1
print(f"T1: tests={tot}, lk!=0: {nz}, identity mismatches={mism}, signs seen={sig_seen}, bound viol={bound_viol}, refinement viol={refine_viol}")
