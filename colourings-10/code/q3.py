# Ryabichev's Question 3 data: degree of the periodic colouring phi_k (i -> i mod 5) of the cyclic polytope C(k,4) versus
# Wang's formula q^(h-j)(q+1)^j; and an annealing search over all colourings of C(k,4).   python3 q3.py KMAX RESTARTS ITERS
import sys, random, math
def facets(k): return sorted({tuple(sorted((i, (i+1) % k, j, (j+1) % k))) for i in range(k) for j in range(k) if len({i, (i+1) % k, j, (j+1) % k}) == 4})
def orient(F, k):   # moment curve: sign of the determinant with any outside vertex appended (Vandermonde)
    x = next(v for v in range(k) if v not in F); return (-1) ** sum(1 for f in F if f > x)
def psign(s):
    r = 1
    for i in range(4):
        for j in range(i + 1, 4):
            if s[i] > s[j]: r = -r
    return r
def wang(k, n=3):
    q, s = divmod(k, n + 2); h = (n + 1) // 2; j = max(0, (s - 1) // 2) if n % 2 else max(0, (s - 2) // 2)
    return q ** (h - j) * (q + 1) ** j
class Cyc:
    def __init__(self, k):
        self.k = k; self.F = facets(k); self.o = [orient(F, k) for F in self.F]; self.inc = {v: [i for i, F in enumerate(self.F) if v in F] for v in range(k)}
    def c(self, i, col, T=(0, 1, 2, 3)):
        cs = [col[v] for v in self.F[i]]
        return self.o[i] * psign(cs) if sorted(cs) == list(T) else 0
    def deg(self, col, T=(0, 1, 2, 3)): return sum(self.c(i, col, T) for i in range(len(self.F)))
KMAX, R, IT = map(int, sys.argv[1:4])
for k in range(6, KMAX + 1):
    C = Cyc(k); per = [i % 5 for i in range(k)]; d = abs(C.deg(per)); best = 0
    for r in range(R):
        rnd = random.Random(r); col = [rnd.randrange(5) for _ in range(k)]; cur = C.deg(col)
        for it in range(IT):
            T = max(0.05, 1.5 * (1 - it / IT)); v = rnd.randrange(k); old = col[v]; new = rnd.randrange(5)
            if new == old: continue
            b = sum(C.c(i, col) for i in C.inc[v]); col[v] = new; nd = cur - b + sum(C.c(i, col) for i in C.inc[v])
            dl = abs(nd) - abs(cur)
            if dl >= 0 or rnd.random() < math.exp(dl / T): cur = nd
            else: col[v] = old
            best = max(best, abs(cur))
    print(f'k={k:2d}: periodic |deg| = {d}, Wang formula {wang(k)}, best found by annealing over colourings of C(k,4): {best}', flush=True)
