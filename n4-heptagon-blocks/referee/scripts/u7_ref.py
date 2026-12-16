# Referee's independent U7(V) arithmetic (no project code). Exact integers / fractions.
from fractions import Fraction as F
import math
def closure(tab, K):
    G = [0] * (K + 1)
    for k in range(1, K + 1):
        best = tab.get(k, math.inf)
        for a in range(1, k // 2 + 1): best = min(best, G[a] + G[k - a])
        G[k] = best
    return G
lam = [0, 1, 2, 4, 6]
def U7(V, G):
    B = (V - 4) // 5; r = (V - 4) % 5
    return sum(G[V - 5 * t - 8] + 6 for t in range(B)) + lam[r]
def U5(V): return (V - 4) * (V + 1) // 6
# direct count check of the block bookkeeping: number of cells per part adds up to the staircase size
for V in range(9, 400):
    B = (V - 4) // 5; r = (V - 4) % 5
    cells = sum(V - 3 - i for i in range(1, V - 3))
    parts = sum(5 * (V - 5 * t - 8) + 10 for t in range(B)) + r * (r + 1) // 2
    assert cells == parts, V
print("cell bookkeeping ok V=9..399 (5 k_t full + 1+2+3+4 partial per block + r(r+1)/2 leftover = (V-4)(V-3)/2)")
tabs = {'minimal': {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11, 14: 23},
        'full': {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11, 7: 12, 8: 14, 9: 16, 10: 17, 11: 19, 12: 20, 14: 23},
        'full+L13<=22(hyp)': {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11, 7: 12, 8: 14, 9: 16, 10: 17, 11: 19, 12: 20, 13: 22, 14: 23},
        'k<=6 + L11<=18 (0(a) hypothetical)': {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11, 11: 18}}
N = 30000
s = F(23, 14)
for name, tab in tabs.items():
    G = closure(tab, N)
    print('==', name); print('  G(1..30):', G[1:31])
    cs = [F(G[k]) - s * k for k in range(1, N + 1)]
    c = max(cs); print('  max_k G(k) - (23/14)k =', c, 'at k in', [k for k in range(1, 50) if cs[k-1] == c])
    bad = [V for V in range(7, N + 1) if U7(V, G) >= U5(V)]
    print('  V with U7 >= U5 (7..%d): last = %s; count = %d' % (N, max(bad) if bad else None, len(bad)))
    print('  U7 < U5 for all V >= %d (up to %d)' % (max(bad) + 1, N))
    for V in (46, 91, 101, 1001, 20000): print('   V=%d: U7=%d U5=%d' % (V, U7(V, G), U5(V)))
    # closed form with this c
    def Q(V):
        B = F(V - 4, 5); return B * (s * (V - 8) + c + 6) - F(5, 2) * s * B * (B - 1) + 6
    assert c + 6 >= F(3, 2) * s
    pts = [(V, Q(V) - (F((V - 4) * (V + 1), 6) - F(2, 3))) for V in (0, 1, 2)]
    d = pts[0][1]; a = (pts[2][1] - 2 * pts[1][1] + d) / 2; b = pts[1][1] - a - d
    root = (-b - math.sqrt(b * b - 4 * a * d)) / (2 * a)
    print('  Q(V) - [(V-4)(V+1)/6 - 2/3] = %s V^2 + %s V + %s ; < 0 for V > %.2f' % (a, b, d, root))
    # sanity: Q really dominates U7 for V up to 3000
    assert all(U7(V, G) <= Q(V) for V in range(9, 3000))
    # leading coefficient of U7: compare U7(V)/V^2
    print('  U7(V)/V^2 at V=30000: %.6f (23/140 = %.6f)' % (U7(N, G) / N**2, 23 / 140))
