import sys, json, random
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *
from chain import Arr, solve
import coh_rev
from collections import Counter
cnt = Counter(); bad = 0
for s in range(60):
    rg = random.Random(555 + s); n = [6, 7, 8, 9, 10][s % 5]
    H = [rvec(rg, 10**6) for _ in range(n)]; qs = [rvec(rg, 10**6) for _ in range(n)]
    try:
        arr = Arr(H, qs, s); arr.lambdas(rvec(rg, 10**9))
        # random objective to get varied V0 chains
        wts = {rg.randrange(len(arr.sub)): rg.randint(-3, 3) for _ in range(5)}
        val, F = solve(arr, wts)
        if F is None: cnt['infeasible'] += 1; continue
        Z = arr.Z(F); r = rvec(rg, 10**7)
        def zval(k, y):
            return Z[arr.locate(k, y)]
        for k in range(n):
            km = (k - 1) % n; T = 10**9
            vk = H[k]
            mid_k = zval(k, add(scal(-T, vk), H[(k+1) % n]))           # C_k continuation beyond -v_k
            mid_km = zval(km, add(scal(-T, vk), H[km]))                # C_{k-1} continuation beyond -v_k
            # sector checks next to -h_k at -v_k on S_k: points -T v_k - v_{k+1} +- q_k
            A_ = zval(k, add(scal(-T, vk), neg(H[(k+1) % n]), scal(1, qs[k]))) if False else None
            coh = coh_rev.coherent(H, qs, k, r, rg)
            nref = (mid_k == -1) + (mid_km == -1)
            cnt[(('coh' if coh else 'inc'), nref)] += 1
    except Degen as e:
        cnt['degen'] += 1
print(dict(cnt))
