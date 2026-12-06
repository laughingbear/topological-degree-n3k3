# margins2.py -- review fix 3 (UG review 2026-12-04): k*(b) = largest k such that every run of 3..k consecutive vertices obeys the depth law by Theorem R,
# for several allowed piece sets. Piece values g(1)=b, g(2)=2b-2, g(3)=2b-1, g(4)=3b-4, g(5)=3b-3 (Lemma 1, G2-G5). Valid for odd V >= 11 (b >= 4).
import functools
g = {1: lambda b: b, 2: lambda b: 2*b - 2, 3: lambda b: 2*b - 1, 4: lambda b: 3*b - 4, 5: lambda b: 3*b - 3}
f = lambda b, h: h * b - h * (h - 1) // 2
def B(k, b, parts):
    @functools.lru_cache(None)
    def best(n):
        if n == 0: return 0
        c = [g[p](b) + best(n - p) for p in parts if p <= n]
        return min(c) if c else 10**9
    return best(k)
for parts in ((3, 4, 5), (1, 2, 3, 4, 5), (1, 3, 4), (1, 2, 3, 4)):
    print('pieces', parts)
    for b in (4, 5, 6, 8, 10, 12, 20, 40, 100, 1000):
        mx = 2
        while mx + 1 <= b + 1 and B(mx + 1, b, parts) <= f(b, mx + 1): mx += 1
        print(f'  b={b} (V={2*b+3}): every run of k = 3..{mx} obeys the law; ratio {mx/b:.3f}')
