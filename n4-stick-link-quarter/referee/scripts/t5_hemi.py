"""Test Fable's hemisphere formula  lk(A,B) = 1/2 sum_{j in V+} X_j - 1/2 sum_{e in Ext} w_e
A in hemisphere x0>0 (lift of an R^3 polygon), B_j = eps_j (1, bhat_j)."""
import random
from geom import *
rng = random.Random(6565)
cnt = 0; res = {}
for it in range(3000):
    L = rng.randint(3, 8); n = rng.randint(3, 9); R = rng.choice([4, 10, 50])
    A = rand_poly(L, 3, R, rng); Bh = rand_poly(n, 3, R, rng)
    eps = [rng.choice([1, -1]) for _ in range(n)]
    if it % 7 == 0: eps = [1]*n
    if it % 11 == 0: eps = [-1]*n
    B4 = [smul(e, (1,) + b) for e, b in zip(eps, Bh)]
    try:
        lk = lk_S3(lift(A), B4)
        C, K = wedge_counts_R3(A, Bh)
        X = [sum(C[i][j] for i in range(L)) for j in range(n)]
        sx = sum(X[j] for j in range(n) if eps[j] == 1)
        sw = 0
        for j in range(n):
            k = (j + 1) % n
            if eps[j] != eps[k]:
                sw += winding_line(A, Bh[j], Bh[k])
    except Degenerate:
        continue
    cnt += 1
    for name, val in (("minus", sx - sw), ("plus", sx + sw)):
        res.setdefault(name, 0)
        if val == 2*lk: res[name] += 1
print("tests", cnt, "matches of 2lk with sumX - sum w:", res.get("minus"), " with sumX + sum w:", res.get("plus"))
