import random
from geom import *
rng = random.Random(9)
cnt = mm = viol = 0
for it in range(1500):
    m1 = rng.randint(2, 5); m2 = rng.randint(2, 5)
    P = rand_poly(m1, 3, 10, rng); Q = rand_poly(m2 - 1, 3, 10, rng)
    A = P + [P[0]] + Q if rng.random() < 0.5 else P + P   # walk through P[0] twice, or P traversed twice
    B = rand_poly(rng.randint(3, 8), 3, 10, rng)
    try:
        lk = lk_R3(A, B); C, K = wedge_counts_R3(A, B)
    except Degenerate:
        continue
    L, n = len(A), len(B); cnt += 1
    if 2*lk != sum(map(sum, C)): mm += 1
    if 2*abs(lk) > (L//2)*n: viol += 1
print("closed walks: tests", cnt, "identity mismatches", mm, "bound 1/2 floor(L/2) n violations", viol)
