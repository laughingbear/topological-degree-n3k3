# margins.py -- bound B(k) for a run of k consecutive vertices from pieces {3, 4, 5} (G maxima 2b-1, 3b-4, 3b-3) and the depth-law margin f_b(k) - B(k).
import sys, functools
g = {3: lambda b: 2*b - 1, 4: lambda b: 3*b - 4, 5: lambda b: 3*b - 3}
def B(k, b, parts=(3, 4, 5)):
    @functools.lru_cache(None)
    def best(n):
        if n == 0: return 0
        c = [g[p](b) + best(n - p) for p in parts if p <= n and (n - p == 0 or n - p >= 3)]
        return min(c) if c else 10**9
    return best(k)
f = lambda b, h: h * b - h * (h - 1) // 2
for parts in ((3, 4), (3, 4, 5)):
    print('pieces', parts)
    for b in (8, 12, 20, 40, 100):
        ks = [k for k in range(3, b + 2) if B(k, b, parts) <= f(b, k)]
        mx = max(k for k in range(3, b + 2) if all(B(kk, b, parts) <= f(b, kk) for kk in range(3, k + 1)))
        print(f'  b={b}: law proved for every run of k = 3..{mx} (b+1 = {b+1}); 4b/5 = {4*b/5:.1f}, 2b/3 = {2*b/3:.1f}')
