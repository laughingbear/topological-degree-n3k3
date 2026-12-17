# Addendum 39: the maps C_k = (-1)^k (1, k, k^2, k^3) reach deg = D(V) = C(m,2), m = floor((V-1)/2).
# Exact integer arithmetic. deg is computed as the one-vertex count J(u) with u = -(C0 + e C1 + e^2 C2 + e^3 C3), e -> 0+
# (Addendum 20's count at the vertex C0; cones with C0 as a generator do not contain u): every determinant with u in it is a
# polynomial in e, and its sign is the sign of its lowest non-zero coefficient.
import sys
from itertools import combinations
def det4(a, b, c, d):
    M = [a, b, c, d]
    def det3(m): return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
                         + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
    s = 0
    for j in range(4):
        minor = [[M[i][k] for k in range(4) if k != j] for i in range(1, 4)]
        s += (-1) ** j * M[0][j] * det3(minor)
    return s
def deg(V):
    C = [[(-1) ** k * x for x in (1, k, k * k, k ** 3)] for k in range(V)]
    for q in combinations(range(V), 4): assert det4(*[C[i] for i in q]) != 0      # general position
    def sgn_u(cols, slot):                       # sign of det with u in position slot, as e -> 0+
        for t in range(4):
            c = list(cols); c[slot] = C[t]
            d = -det4(*c)
            if d: return (d > 0) - (d < 0)
        raise ValueError('degenerate')
    J = 0
    for i in range(1, V - 1):
        for j in range(i + 2, V - 1):            # cells of the open path C1..C_{V-1}: 1 <= i, i+2 <= j <= V-2
            cols = [C[i], C[i + 1], C[j], C[j + 1]]
            D = det4(*cols); s = (D > 0) - (D < 0)
            if all(sgn_u(cols, k) == s for k in range(4)): J += s   # u in the open cone: all barycentric signs positive
    return J
if __name__ == '__main__':
    for V in range(5, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 24):
        m = (V - 1) // 2; Dv = m * (m - 1) // 2; d = deg(V)
        print(V, 'deg =', d, ' D(V) =', Dv, 'OK' if abs(d) == Dv else 'MISMATCH'); assert abs(d) == Dv
