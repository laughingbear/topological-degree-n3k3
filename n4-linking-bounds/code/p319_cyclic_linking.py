# P319 (2026-12-09, Fable 5.2, exploratory; real vectors): for a base n-gon A (n = 2j+2, rows 1..2j, apex A[0]) and a closed m-gon B,
#   sum over the m cyclic columns B[q] -> B[q+1] of the rung-j column gain  =  number of signed piercings of B's fan (-B[0],-B[q],-B[q+1])
#   by the edges of A  =  linking number of A with the antipodal polygon -B.
import numpy as np
from p316_fan import pierce
def gains_rows(P, J, K, R):
    tot = 0
    for i in range(1, R+1):
        G = [P[i], P[i+1], J, K]; g = np.sign(np.linalg.det(np.array(G)))
        if all(np.sign(np.linalg.det(np.array(G[:a] + [P[0]] + G[a+1:]))) == -g for a in range(4)): tot += int(g)
    return tot
r = np.random.default_rng(319)
for n, R in ((4, 2), (6, 4), (8, 6)):
    mism = 0; mx = {}
    for t in range(1500):
        m = int(r.integers(3, 8)); A = r.standard_normal((n, 4)); B = r.standard_normal((m, 4))
        if t % 3 == 0:
            th = 2*np.pi*np.arange(n)*((n//2-1)+0.6)/n; ph = 2*np.pi*np.arange(m)*(max(1, m//2-1)+0.6)/m
            A = np.c_[np.cos(th), np.sin(th), 0*th, 0*th] + 0.35*r.standard_normal((n, 4)); B = np.c_[0*ph, 0*ph, np.cos(ph), np.sin(ph)] + 0.35*r.standard_normal((m, 4))
        cyc = sum(gains_rows(A, B[q], B[(q+1) % m], R) for q in range(m))
        lk = sum(pierce(-B[0], -B[q], -B[q+1], A[v], A[(v+1) % n]) for q in range(1, m-1) for v in range(n))
        mism += (cyc != lk); mx[m] = max(mx.get(m, 0), abs(lk))
    print(f"base {n}-gon rows 1..{R}: mismatches {mism}/1500; largest |lk| by m {dict(sorted(mx.items()))}")
