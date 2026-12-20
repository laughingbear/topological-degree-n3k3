"""Referee's own exact primitives (batch 83). Integers / Fractions only."""
from fractions import Fraction as F
from itertools import permutations
import random

def sgn(x): return (x > 0) - (x < 0)

def perm_sign(p):
    p = list(p); s = 1
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s
_PERMS = [(p, perm_sign(p)) for p in permutations(range(4))]
def D4(a, b, c, d):
    """Leibniz determinant of rows a,b,c,d."""
    r = (a, b, c, d); s = 0
    for p, e in _PERMS:
        s += e * r[0][p[0]] * r[1][p[1]] * r[2][p[2]] * r[3][p[3]]
    return s

def nullvec5(vs):
    """exact rational null vector of the 4x5 matrix with columns vs (assumes rank 4)."""
    M = [[F(vs[j][i]) for j in range(5)] for i in range(4)]
    piv = []; r = 0
    for c in range(5):
        pr = next((i for i in range(r, 4) if M[i][c] != 0), None)
        if pr is None: continue
        M[r], M[pr] = M[pr], M[r]
        pv = M[r][c]; M[r] = [x / pv for x in M[r]]
        for i in range(4):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == 4: break
    free = [c for c in range(5) if c not in piv]
    assert len(free) == 1, 'rank'
    fc = free[0]; v = [F(0)] * 5; v[fc] = F(1)
    for i, c in enumerate(piv): v[c] = -M[i][fc]
    return v

class Degenerate(Exception): pass

def arc_tri(b0, b1, p, a, a2):
    """signed intersection of short arc b0->b1 with spherical triangle (p,a,a2) (cone of positive combos)."""
    r = nullvec5([b0, b1, p, a, a2]); s = [sgn(x) for x in r]
    if 0 in s: raise Degenerate
    if s[0] == s[1] and s[2] == s[3] == s[4] == -s[0]:
        d = D4(p, a, a2, b1)
        if d == 0: raise Degenerate
        return sgn(d)
    return 0

def lk(A, B, p):
    """intersection of closed polygon B with the cone chain sum (p, A_i, A_{i+1}) (boundary A)."""
    n = len(A); m = len(B); t = 0
    for i in range(n):
        for j in range(m):
            t += arc_tri(B[j], B[(j + 1) % m], p, A[i], A[(i + 1) % n])
    return t

def perturbed_antipode(H, seed, M=10**12, e=10**6):
    r = random.Random(seed)
    return [tuple(-M * c + r.randint(-e, e) for c in v) for v in H]

def xH(H, seed=11, pseed=23):
    """x(H) = lk(H, -H) against a perturbed antipode; H scaled by M as well."""
    M = 10**12
    Hs = [tuple(M * c for c in v) for v in H]
    K = perturbed_antipode(H, seed, M)
    r = random.Random(pseed); p = tuple(r.randint(-10**15, 10**15) for _ in range(4))
    return lk(Hs, K, p)

# ---------- pages ----------
E = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
YREF = (7, -3, 13, 2)

def quad_cmp_key(u):
    # angle order key using half-plane then cross product (exact via cmp)
    return u

def ang_lt(u, v):
    hu = 0 if (u[1] > 0 or (u[1] == 0 and u[0] > 0)) else 1
    hv = 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1
    if hu != hv: return hu < hv
    return u[0] * v[1] - u[1] * v[0] > 0

def tip_pages(H, k):
    """all page cells for tip k: returns list of page points w (each a representative of one cell of the
    pencil of half spheres through h_k)."""
    n = len(H); vk, vk1 = H[k], H[(k + 1) % n]
    for (ia, ib) in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
        if D4(vk, vk1, E[ia], E[ib]) != 0: break
    Ea, Eb = E[ia], E[ib]
    dirs = []
    for l in range(n):
        if l in (k, (k + 1) % n): continue
        ga = D4(vk, Ea, vk1, H[l]); gb = D4(vk, Eb, vk1, H[l])
        if (ga, gb) == (0, 0): raise Degenerate
        dirs += [(gb, -ga), (-gb, ga)]
    import functools
    dirs.sort(key=functools.cmp_to_key(lambda u, v: -1 if ang_lt(u, v) else (1 if ang_lt(v, u) else 0)))
    ws = []
    for i in range(len(dirs)):
        u, v = dirs[i], dirs[(i + 1) % len(dirs)]
        if not ang_lt(u, v) and i != len(dirs) - 1: raise Degenerate
        if u[0] * v[1] - u[1] * v[0] <= 0: raise Degenerate  # gap must be < pi
        s, t = u[0] + v[0], u[1] + v[1]
        ws.append(tuple(s * x + t * y for x, y in zip(Ea, Eb)))
    return ws

def crossings(H, k, w):
    """non-adjacent crossings of H with sphere span(v_k,v_{k+1},w): list of (l, side, eps, iota, c)
    side = +1 if in the half containing w."""
    n = len(H); V = lambda i: H[i % n]; vk, vk1 = V(k), V(k + 1)
    D = lambda y: D4(vk, w, vk1, y)
    den = D4(vk, vk1, w, YREF)
    if den == 0: raise Degenerate
    out = []
    for l in range(n):
        if l in ((k - 1) % n, k, (k + 1) % n): continue
        d0, d1 = D(V(l)), D(V(l + 1))
        if d0 == 0 or d1 == 0: raise Degenerate
        if (d0 > 0) != (d1 > 0):
            c = tuple(abs(d1) * x + abs(d0) * y for x, y in zip(V(l), V(l + 1)))
            t = D4(vk, vk1, c, YREF)
            if t == 0: raise Degenerate
            side = sgn(t) * sgn(den)
            eps = sgn(D4(vk, vk1, V(l), V(l + 1)))
            out.append((l, side, eps, sgn(d1), c))
    return out

def Pk(H, k, w):
    return sum(1 for (l, s, e, i, c) in crossings(H, k, w) if s > 0 and e > 0)

def ab(H, k, w):
    n = len(H); V = lambda i: H[i % n]
    return sgn(D4(V(k), w, V(k + 1), V(k - 1))), sgn(D4(V(k), w, V(k + 1), V(k + 2)))
