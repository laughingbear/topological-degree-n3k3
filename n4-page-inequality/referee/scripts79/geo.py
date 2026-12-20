"""Reviewer's own exact-integer primitives (batch 79). No project code imported."""
import random
from fractions import Fraction


class Degen(Exception):
    pass


def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))


def det4(a, b, c, d):
    # Laplace along first row using 2x2 minors of rows c,d
    m = [[c[i]*d[j]-c[j]*d[i] for j in range(4)] for i in range(4)]
    # det = sum over pairs (i<j) of sign * (a_i b_j - a_j b_i) * minor of c,d on complementary columns
    tot = 0
    pairs = [(0, 1, 2, 3, 1), (0, 2, 1, 3, -1), (0, 3, 1, 2, 1), (1, 2, 0, 3, 1), (1, 3, 0, 2, -1), (2, 3, 0, 1, 1)]
    for i, j, k, l, s in pairs:
        tot += s*(a[i]*b[j]-a[j]*b[i])*m[k][l]
    return tot


def sg(x):
    return (x > 0) - (x < 0)


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]


def neg(a):
    return tuple(-x for x in a)


def add(*vs):
    return tuple(sum(v[i] for v in vs) for i in range(4))


def scal(k, a):
    return tuple(k*x for x in a)


E4 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


def cross(a, b, c):
    """n with n.y = det(a,b,c,y)"""
    return tuple(det4(a, b, c, e) for e in E4)


def rvec(rng, S):
    return tuple(rng.randint(-S, S) for _ in range(4))


# ---------- crossing of a short arc [a,b] with a spherical triangle (p,P,Q) ----------
def seg_tri(a, b, p, P, Q, nrm=None, r=None):
    """signed crossing: sgn det(p,P,Q,b) if the open short arc (a,b) meets the open triangle (p,P,Q), else 0."""
    if nrm is None:
        nrm = cross(p, P, Q)
    da, db = dot(nrm, a), dot(nrm, b)
    if da == 0 or db == 0:
        raise Degen('endpoint on triangle sphere')
    if (da > 0) == (db > 0):
        return 0
    c = add(scal(abs(db), a), scal(abs(da), b))   # point of the arc on the sphere
    # barycentric signs of c in (p,P,Q) using a 4th vector r
    if r is None:
        r = (7919, -104729, 1299709, 15485863)
    D = det4(p, P, Q, r)
    s1 = det4(c, P, Q, r); s2 = det4(p, c, Q, r); s3 = det4(p, P, c, r)
    if 0 in (D, s1, s2, s3):
        raise Degen('crossing on triangle side')
    s = sg(D)
    if sg(s1) == s and sg(s2) == s and sg(s3) == s:
        return 1 if db > 0 else -1
    return 0


def lk_cone(A, B, p):
    """lk(A,B) = sum_{i,j} [edge b_j b_{j+1} crosses cone triangle (p,a_i,a_{i+1})] sgn det(p,a_i,a_{i+1},b_{j+1})."""
    tot = 0
    m = len(A)
    for i in range(m):
        a0, a1 = A[i], A[(i+1) % m]
        nrm = cross(p, a0, a1)
        for j in range(len(B)):
            tot += seg_tri(B[j], B[(j+1) % len(B)], p, a0, a1, nrm)
    return tot


def perturb(P, rng, M=10**9, R=10):
    return [tuple(M*x + rng.randint(-R, R) for x in v) for v in P]


def x_of(H, seed=0):
    """x(H) = lk(H, K), K a small perturbation of -H; returns value checked on two perturbations/cone points."""
    vals = set()
    for s in (seed, seed+101):
        rng = random.Random(s)
        K = perturb([neg(v) for v in H], rng)
        Hs = [scal(10**9, v) for v in H]
        p = rvec(rng, 10**12)
        vals.add(lk_cone(Hs, K, p))
    if len(vals) != 1:
        raise Degen('x not stable %s' % vals)
    return vals.pop()


def pushoff(H, M=10**6):
    n = len(H)
    return [add(scal(M, H[k]), H[(k-1) % n], H[(k+1) % n]) for k in range(n)]


# ---------- tip-sphere quantities (brief section 0) ----------
def Dk(H, qs, k, y):
    n = len(H)
    return det4(H[k], qs[k], H[(k+1) % n], y)


def coords(B0, B1, B2, y, r):
    """signs-exact coordinates (alpha,beta,t) (as numerators with common denominator sign normalised) of y in span(B0,B1,B2)."""
    D = det4(B0, B1, B2, r)
    if D == 0:
        raise Degen
    a = det4(y, B1, B2, r); b = det4(B0, y, B2, r); t = det4(B0, B1, y, r)
    s = sg(D)
    return a*s, b*s, t*s


def eps(H, k, l):
    n = len(H)
    return sg(det4(H[k], H[(k+1) % n], H[l], H[(l+1) % n]))


def tip_crossings(H, qs, k, r, poly=None, skip_adj=True):
    """crossings of edges of poly (default H) with S_k; for H skip l in {k-1,k,k+1}.
    returns list of (l, eps_kl (H only), iota, sa, sb, st, c)"""
    n = len(H)
    P = H if poly is None else poly
    m = len(P)
    vk, vk1, q = H[k], H[(k+1) % n], qs[k]
    out = []
    for l in range(m):
        if skip_adj and l in (k, (k-1) % n, (k+1) % n):
            continue
        a, b = P[l], P[(l+1) % m]
        d0, d1 = Dk(H, qs, k, a), Dk(H, qs, k, b)
        if d0 == 0 or d1 == 0:
            raise Degen
        if (d0 > 0) == (d1 > 0):
            continue
        c = add(scal(abs(d1), a), scal(abs(d0), b))
        al, be, t = coords(vk, vk1, q, c, r)
        if 0 in (al, be, t):
            raise Degen
        e = eps(H, k, l) if (P is H or poly is None) else eps(H, k, l)
        out.append((l, e, 1 if d1 > 0 else -1, sg(al), sg(be), sg(t), c))
    return out


def tip_counts(H, qs, k, r):
    cr = tip_crossings(H, qs, k, r)
    P = sum(1 for c in cr if c[5] > 0 and c[1] == 1)
    sigma = sum(c[1] for c in cr if c[3] < 0 and c[4] < 0 and c[5] < 0)
    psi = sum(1 for c in cr if (c[5] > 0 and c[1] == 1) or (c[5] < 0 and c[1] == -1))
    Nminus = sum(1 for c in cr if c[2] == -1)
    Nm_out_W = sum(1 for c in cr if c[2] == -1 and not (c[3] < 0 and c[4] < 0 and c[5] < 0))
    ND = sum(1 for c in cr if c[2] == -1 and (c[3] < 0 and c[4] < 0 and c[5] < 0))
    return dict(P=P, sigma=sigma, psi=psi, phi=sigma+psi, Nminus=Nminus, NmOutW=Nm_out_W, ND=ND)


def tau_minus(H, qs):
    n = len(H); t = 0
    for k in range(n):
        a = Dk(H, qs, k, H[(k-1) % n]); b = Dk(H, qs, k, H[(k+2) % n])
        if a == 0 or b == 0:
            raise Degen
        if a > 0 > b:
            t += 1
    return t
