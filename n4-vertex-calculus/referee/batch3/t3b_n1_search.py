"""N1: own search for max_{Gamma} |W_{e4} cap P| at V = 9, 11, 13 (orientation-free: max(P,Q)).  Simulated annealing with
restarts, own count function.  Usage: python3 -I t3b_n1_search.py V seconds restarts"""
import sys, time, numpy as np
sys.path.insert(0, '/home/claude/ref'); from mylib import *
V, SEC, RS = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
FA = facet_array(V); F = len(FA); e4 = np.array([0, 0, 0, 1.]); k = (V - 3) // 2
def count(C):
    M = C[FA]; Minv = np.linalg.inv(np.transpose(M, (0, 2, 1))); lam = Minv[:, :, 3]       # lam = Minv @ e4
    inW = (lam > 0).all(1) | (lam < 0).all(1); s = np.sign(np.linalg.det(M))
    P = int((inW & (s > 0)).sum()); Q = int((inW & (s < 0)).sum())
    return max(P, Q), min(P, Q), int(inW.sum())
rng = np.random.default_rng(int(time.time()) % 100000)
best_all = (0,)
for r in range(RS):
    C = random_map(V, rng); val, _, _ = count(C); best = (val, C.copy()); t0 = time.time(); T = 1.0; sig = 0.4; it = 0
    while time.time() - t0 < SEC:
        it += 1
        frac = (time.time() - t0) / SEC; T = 1.5 * (1 - frac) + 0.05; sig = 0.5 * (1 - frac) + 0.03
        C2 = C.copy(); m = rng.integers(1, 4); vs = rng.choice(V, m, replace=False)
        if rng.random() < 0.3:   # height-only move (keeps projected directions)
            C2[vs, 3] += sig * rng.standard_normal(m)
        else:
            C2[vs] += sig * rng.standard_normal((m, 4))
        C2 = unit(C2); v2, _, _ = count(C2)
        if v2 >= val or rng.random() < np.exp((v2 - val) / T):
            C, val = C2, v2
            if val > best[0]: best = (val, C.copy())
    P, Q, nW = count(best[1])
    print(f"V={V} restart {r}: best |W cap P| = {P} (|W cap Q| = {Q}, |W| = {nW}, deg = {(P-Q)//2}), its {it}", flush=True)
    if P > best_all[0]: best_all = (P, best[1].copy())
law = (3 * k * k - k + 2) // 2
print(f"V={V}: overall best {best_all[0]} vs package {law} (law (3k^2-k+2)/2); F/2 = {F/2}")
np.save(f'/home/claude/ref/own_flat_V{V}.npy', best_all[1])
