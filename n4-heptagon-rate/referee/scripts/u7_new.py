# C6: U7 with the P496 bound L(k) <= floor((3k+5)/2) added to the table of Proposition 37.4. Own code, exact arithmetic.
from fractions import Fraction as F
import math
TABLE = {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11, 7: 12, 8: 14, 9: 16, 10: 17, 11: 19, 12: 20, 14: 23}
LOWER = {1: 3, 2: 5, 3: 6, 4: 8, 5: 9, 6: 11, 7: 12, 8: 14, 9: 16, 10: 17, 11: 19, 12: 20, 13: 22, 14: 23, 15: 25}  # published values / lower bounds
P496 = lambda k: (3 * k + 5) // 2
KMAX = 3000
def closure(tab):
    G = [0] * (KMAX + 1)
    for k in range(1, KMAX + 1):
        b = tab(k)
        for a in range(1, k // 2 + 1): b = min(b, G[a] + G[k - a])
        G[k] = b
    return G
Gold0 = closure(lambda k: TABLE.get(k, 10 ** 9))
Gnew0 = closure(lambda k: min(TABLE.get(k, 10 ** 9), P496(k)))
# beyond KMAX: Gnew(k) = min(TABLE, P496) exactly (Gnew(a) >= (3a+3)/2 for all a, so every split costs >= (3k+6)/2 > P496(k));
# Gold as in A37's u7.py: G(k) = G(k - 14q) + 23q
class _G:
    def __init__(s, base, ext): s.b, s.e = base, ext
    def __getitem__(s, k): return s.b[k] if k <= KMAX else s.e(k)
def _gold(k):
    q = (k - KMAX + 13) // 14
    return Gold0[k - 14 * q] + 23 * q
Gold = _G(Gold0, _gold); Gnew = _G(Gnew0, lambda k: min(TABLE.get(k, 10 ** 9), P496(k)))
LAM = [0, 1, 2, 4, 6]
def U(V, G):
    B, r = (V - 4) // 5, (V - 4) % 5
    return sum(G[V - 5 * t - 8] + 6 for t in range(B)) + LAM[r]
U5 = lambda V: (V - 4) * (V + 1) // 6
print("bound floor((3k+5)/2), k=1..15:", [P496(k) for k in range(1, 16)])
print("published L(k) (upper=lower) / lower bounds:", LOWER)
print("bound >= every published value/lower bound:", all(P496(k) >= v for k, v in LOWER.items()))
print("tight at k =", [k for k, v in LOWER.items() if P496(k) == v])
print("=> L(13) = 22 and L(15) = 25 follow (lower bounds 22, 25 from published models)")
print("Gnew(1..20) =", Gnew0[1:21])
c = max(F(Gnew[k]) - F(3, 2) * k for k in range(1, KMAX + 1))
print("max_k Gnew(k) - 3k/2 =", c, " attained at k =", [k for k in range(1, 40) if F(Gnew[k]) - F(3, 2) * k == c][:8])
assert all(Gnew0[k] == min(TABLE.get(k, 10**9), P496(k)) for k in range(1, KMAX + 1))
assert all(Gnew0[k] >= F(3 * k + 3, 2) for k in range(1, KMAX + 1)), "closure differs from pointwise min"
# closed form: G(k) <= 3k/2 + 5/2 ; U <= h(B) = sum_{t<B} [3/2 (V-5t-8) + 5/2 + 6] + 6, increasing up to B = (V-4)/5
s, cc = F(3, 2), F(5, 2)
def h(B, V): return B * (s * (V - 8) + cc + 6) - F(5, 2) * s * B * (B - 1) + 6
def Q(V): return h(F(V - 4, 5), V)
# Q as a polynomial: fit exactly from 3 points
q0, q1, q2 = Q(0), Q(1), Q(2)
a2 = (q2 - 2 * q1 + q0) / 2; a1 = q1 - q0 - a2; a0 = q0
print(f"Q(V) = {a2} V^2 + {a1} V + {a0}")
assert all(Q(V) == a2 * V * V + a1 * V + a0 for V in range(0, 200))
# h increasing on [0,(V-4)/5]: dh/dB = s(V-8)+cc+6 - (5/2)s(2B-1) >= 0 at B=(V-4)/5
for V in range(9, 5001):
    assert s * (V - 8) + cc + 6 - F(5, 2) * s * (2 * F(V - 4, 5) - 1) > 0
    assert U(V, Gnew) <= Q(V)
# comparisons
nV = 20001
Unew = {V: U(V, Gnew) for V in range(7, nV)}
Uold = {V: U(V, Gold) for V in range(7, nV)}
worse5 = [V for V in range(7, nV) if Unew[V] >= U5(V)]
notbetter_old = [V for V in range(7, nV) if Unew[V] >= Uold[V]]
print("U7new(V) >= floor((V-4)(V+1)/6) only for V <=", max(worse5), "(checked 7..20000)")
print("U7new(V) >= U7old(V) (23/140) for V in", (min(notbetter_old), max(notbetter_old)) if notbetter_old else None,
      "count", len(notbetter_old))
print("U7new(V) < U7old(V) strictly for every V >=", max(notbetter_old) + 1)
# closed-form comparisons
d5 = lambda V: F((V - 4) * (V + 1), 6) - F(2, 3) - Q(V)    # > 0 => Q < floor(U5)
print("(V-4)(V+1)/6 - 2/3 - Q(V) =", f"{F(1,6)-a2} V^2 + {F(-1,2)-a1} V + {F(-4,6)-F(2,3)-a0}")
roots = [V for V in range(7, 2000) if d5(V) <= 0]
print("closed form beats Theorem 27.1 for every V >=", max(roots) + 1 if roots else 7)
# vs A37 closed form Q37(V): leading 23/140; show U7new <= Q(V) < U7old for V large by direct table up to 20000 plus asymptotics
print("V  U7new  U7old(23/140)  U5  U7new/V^2  Q(V)")
for V in (21, 26, 30, 31, 36, 41, 46, 61, 101, 201, 1001, 10001, 20000):
    print(V, Unew[V], Uold[V], U5(V), '%.5f' % (Unew[V] / V / V), float(Q(V)))
