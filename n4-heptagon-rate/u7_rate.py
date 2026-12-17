# Addendum 38: the heptagon-block bound with the rate-3/2 window bound 2L(k) <= 3k + 5.
# Pure arithmetic (exact integers and fractions). Self-contained; same bookkeeping as ../n4-heptagon-blocks/u7.py (Addendum 37).
from fractions import Fraction as F

# Addendum 37, Proposition 37.4 (span-1 relaxation, verified DRAT certificates).
TABLE = {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11, 7: 12, 8: 14, 9: 16, 10: 17, 11: 19, 12: 20, 14: 23}

def closure(table, kmax):
    G = [0] * (kmax + 1)
    for k in range(1, kmax + 1):
        best = table.get(k, 10**9)
        for a in range(1, k // 2 + 1):
            best = min(best, G[a] + G[k - a])
        G[k] = best
    return G

KMAX = 400
G37 = closure(TABLE, KMAX)                          # Addendum 37's G (valid for k <= KMAX; extended below)
def g37(k):
    if k <= KMAX: return G37[k]
    q = (k - KMAX + 13) // 14
    return g37(k - 14 * q) + 23 * q

def g38(k): return min(g37(k), (3 * k + 5) // 2)   # Theorem 38.1: L(k) <= floor((3k+5)/2) for every k >= 1

LAM = [0, 1, 2, 4, 6]
def U(V, g):
    B, r = (V - 4) // 5, (V - 4) % 5
    return sum(g(V - 5 * t - 8) + 6 for t in range(B)) + LAM[r]
def U37(V): return U(V, g37)
def U38(V): return U(V, g38)
def U27(V): return (V - 4) * (V + 1) // 6          # Theorem 27.1

# The new bound is never below a proved value: floor((3k+5)/2) >= TABLE[k].
assert all((3 * k + 5) // 2 >= v for k, v in TABLE.items())
# g38 is subadditive-closed (2*g38(a) >= 3a + 3 for every a, so a split a + b costs >= (3k+6)/2 > floor((3k+5)/2)).
assert min(2 * g38(k) - 3 * k for k in range(1, 3001)) == 3
assert all(g38(a) + g38(k - a) >= g38(k) for k in range(2, 600) for a in range(1, k))
# 2*g38(k) <= 3k + 5, with equality somewhere.
c = max(F(g38(k)) - F(3, 2) * k for k in range(1, 3001)); assert c == F(5, 2)

# Closed form. With G(k) <= (3k+5)/2 and lambda <= 6:
#   U38(V) <= h(B) := sum_{t<B} [ (3(V-5t-8)+5)/2 + 6 ] + 6 = B(3V-7)/2 - (15/4)B(B-1) + 6,
# h'(B) = (3V-7)/2 - (15/4)(2B-1) equals 25/4 > 0 at B = (V-4)/5, so h is increasing on [0, (V-4)/5] and
#   U38(V) <= Q(V) := h((V-4)/5) = (3/20)V^2 + V/20 + 17/5.
def h(V, B): return B * F(3 * V - 7, 2) - F(15, 4) * B * (B - 1) + 6
def Q(V): return F(3, 20) * V * V + F(V, 20) + F(17, 5)
for V in range(7, 40): assert h(V, F(V - 4, 5)) == Q(V)          # a quadratic identity, checked at 33 points
for V in range(7, 400): assert F(3 * V - 7, 2) - F(15, 4) * (2 * F(V - 4, 5) - 1) == F(25, 4)
N = 20000
assert all(U38(V) <= Q(V) for V in range(7, N + 1))
# cell bookkeeping (as in u7.py)
for V in range(9, 400):
    B, r = (V - 4) // 5, (V - 4) % 5
    assert sum(5 * (V - 5 * t - 8) + 10 for t in range(B)) + r * (r + 1) // 2 == (V - 4) * (V - 3) // 2
bad37 = [V for V in range(7, N + 1) if U38(V) >= U37(V)]
bad27 = [V for V in range(7, N + 1) if U38(V) >= U27(V)]
assert max(bad37) == 22 and max(bad27) == 24
assert all(U38(V) <= U37(V) for V in range(7, N + 1))

if __name__ == '__main__':
    print('G38(1..20) =', [g38(k) for k in range(1, 21)])
    print('G37(1..20) =', [g37(k) for k in range(1, 21)])
    print('max_k G38(k) - 3k/2 =', c)
    print('U38 < U37 (Addendum 37) for every V >=', max(bad37) + 1, '; first strict at V =', min(V for V in range(7, N + 1) if U38(V) < U37(V)))
    print('U38 < U27 (Theorem 27.1) for every V >=', max(bad27) + 1)
    print('U38(V) <= (3/20)V^2 + V/20 + 17/5 for V = 7..%d (and for all V by the closed form)' % N)
    print('V    U38    U37    U27    U38/V^2')
    for V in (23, 25, 46, 61, 101, 201, 1001, 10001, 20000):
        print(V, U38(V), U37(V), U27(V), '%.5f' % (U38(V) / V / V))
    print('3/20 =', 3 / 20)
