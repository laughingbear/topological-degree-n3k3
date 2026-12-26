# B394 own library. Corners 0..m-1 counterclockwise, u = m, v = m+1.
import itertools, random
from fractions import Fraction as Fr
def psign(seq):
    s = 1; seq = list(seq)
    for i in range(len(seq)):
        for j in range(i+1, len(seq)):
            if seq[i] > seq[j]: s = -s
    return s
def det(M):
    M = [list(map(Fr, r)) for r in M]; n = len(M); d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c+1, n):
            f = M[r][c] / M[c][c]
            if f: M[r] = [a - f*b for a, b in zip(M[r], M[c])]
    return d
def sgn(x): return (x > 0) - (x < 0)
def rand_polygon(m, rng, R=2000):
    import math
    while True:
        ang = sorted(rng.uniform(0, 2*math.pi) for _ in range(m))
        P = [(round(R*math.cos(a)), round(R*math.sin(a))) for a in ang]
        ok = all(det([[1, *P[i]], [1, *P[j]], [1, *P[k]]]) > 0 for i, j, k in itertools.combinations(range(m), 3))
        if ok: return P
def F(P, Q, h):   # Q sorted quadruple, h list of heights
    return det([[1, P[i][0], P[i][1], h[i]] for i in Q])
# ---------- dictionary (derived by B394) ----------
# weak data: T[Q] (Fraction), D[Q] (+1/-1) with state(theta) = D*sign(theta - T), state = sign F_Q(height)
def translate(m, T, D, th0=None, th1=None):
    """chi on sorted 5-subsets of range(m+2).  If th0/th1 None: every change is inside the window."""
    u, v = m, m+1; chi = {}
    for t in itertools.combinations(range(m), 3): chi[t + (u, v)] = 1
    for Q in itertools.combinations(range(m), 4):
        if th0 is None: s0, s1 = -D[Q], D[Q]
        else: s0, s1 = D[Q]*sgn(th0 - T[Q]), D[Q]*sgn(th1 - T[Q])
        chi[Q + (v,)] = s0           # chi(Q,v) = state at theta0
        chi[Q + (u,)] = -s1          # chi(Q,u) = - state at theta1 ; as sorted tuple (Q,u) with u=m
    for Pt in itertools.combinations(range(m), 5):
        chi[Pt] = five_sign(Pt, 3, 4, T, D)
    return chi
def five_sign(Pt, ia, ib, T, D):
    """chi(sorted five corners) from the pair of quadruples A+a, A+b, a = Pt[ia], b = Pt[ib]"""
    a, b = Pt[ia], Pt[ib]; A = tuple(x for x in Pt if x != a and x != b)
    Qa = tuple(sorted(A + (a,))); Qb = tuple(sorted(A + (b,)))
    ea = psign(A + (a,)); eb = psign(A + (b,))
    val = ea * eb * D[Qa] * D[Qb] * sgn(T[Qb] - T[Qa])     # = chi(A,a,b)
    return val * psign(A + (a, b))
def c(chi, seq):
    return psign(seq) * chi[tuple(sorted(seq))]
def relations(n):
    for A in itertools.combinations(range(n), 3):
        rest = [x for x in range(n) if x not in A]
        for X in itertools.combinations(rest, 4): yield A, X
def rel_ok(chi, A, X):
    x1, x2, x3, x4 = X
    s1 = c(chi, A + (x1, x2)) * c(chi, A + (x3, x4)); s2 = c(chi, A + (x1, x3)) * c(chi, A + (x2, x4)); s3 = c(chi, A + (x1, x4)) * c(chi, A + (x2, x3))
    return not (s1 == -s2 == s3)
def is_face_om(chi, n, Ft):
    others = [x for x in range(n) if x not in Ft]
    for a, b, d in itertools.combinations(others, 3):
        if c(chi, Ft + (a, b)) == c(chi, Ft + (b, d)) == c(chi, Ft + (d, a)): return False
    return True
def need_state(Ft, w):   # rule M in MY F convention (F = det rows (1,x,y,h), Q sorted): w at place 2 or 4 (1-based) needs F > 0, place 1 or 3 needs F < 0.
    # (B390's F is minus mine: his 'direction' = -D here, his state = -state here.)
    Q = tuple(sorted(Ft + (w,))); return Q, (-1 if Q.index(w) % 2 == 0 else 1)
