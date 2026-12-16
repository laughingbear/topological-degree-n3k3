# Addendum 37: the heptagon-block bound U7(V) on C(V,4). Pure arithmetic (exact integers and fractions), no numpy.
from fractions import Fraction as F

# Window bounds L(k) <= TABLE[k] (span-1 relaxation; certificates in windows/). k = 13 is not needed.
TABLE = {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11, 7: 12, 8: 14, 9: 16, 10: 17, 11: 19, 12: 20, 14: 23}

def closure(kmax):
    """G(k) = min over ways to split a window of k columns into proved pieces (subadditivity, Lemma 37.3)."""
    G = [0] * (kmax + 1)
    for k in range(1, kmax + 1):
        best = TABLE.get(k, 10**9)
        for a in range(1, k // 2 + 1):
            best = min(best, G[a] + G[k - a])
        G[k] = best
    return G

KMAX = 400
G0 = closure(KMAX)
def G(k):                         # valid upper bound for every k >= 1: G(k) <= G(k - 14) + 23 beyond KMAX
    if k <= KMAX: return G0[k]
    q = (k - KMAX + 13) // 14
    return G(k - 14 * q) + 23 * q

LAM = [0, 1, 2, 4, 6]             # leftover rows r = (V-4) mod 5: sum_{m<=r} ceil(m/2)

def U7(V):
    B, r = (V - 4) // 5, (V - 4) % 5
    return sum(G(V - 5 * t - 8) + 6 for t in range(B)) + LAM[r]

def U5(V): return (V - 4) * (V + 1) // 6   # Addendum 27

s = F(23, 14)
c = max(F(G(k)) - s * k for k in range(1, 15))
assert c == F(12, 7)
assert all(F(G(k)) <= s * k + c for k in range(1, 3001))           # G(k) <= (23/14) k + 12/7 (also for all k: G(k+14) <= G(k) + 23)
# cell bookkeeping: full + partial + leftover cells = all (V-4)(V-3)/2 staircase cells
for V in range(9, 400):
    B, r = (V - 4) // 5, (V - 4) % 5
    assert sum(5 * (V - 5 * t - 8) + 10 for t in range(B)) + r * (r + 1) // 2 == (V - 4) * (V - 3) // 2
bad = [V for V in range(7, 20001) if U7(V) >= U5(V)]
assert max(bad) == 45                                                 # U7(V) < U5(V) for every V in 46..20000
# closed form (README §3): U7(V) <= Q(V) and Q(V) - [(V-4)(V+1)/6 - 2/3] = -V^2/420 + 33V/140 + 121/21 < 0 for V >= 120
for V in range(120, 3001):
    assert F(-V * V, 420) + F(33 * V, 140) + F(121, 21) < 0
if __name__ == '__main__':
    print('G(1..30) =', [G(k) for k in range(1, 31)])
    print('max_k G(k) - 23k/14 =', c)
    print('U7(V) >= U5(V) only for V <=', max(bad), '(checked V = 7..20000)')
    print('V   U7   U5   U7/V^2')
    for V in (46, 51, 61, 101, 201, 1001, 10001, 20000):
        print(V, U7(V), U5(V), '%.5f' % (U7(V) / V / V))
    print('23/140 =', 23 / 140)
