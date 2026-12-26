# B385 own exact tools. Corners 0..m-1 in counterclockwise order; integer or Fraction data.
from fractions import Fraction as Fr
from itertools import combinations
INF = None
def O(z, a, b, c):
    return (z[b][0]-z[a][0])*(z[c][1]-z[a][1]) - (z[b][1]-z[a][1])*(z[c][0]-z[a][0])
def strictly_convex(z):
    m = len(z)
    return all(O(z, a, b, c) > 0 for a, b, c in combinations(range(m), 3))
def G(z, h, tri, l):
    """O(tri) * (h_l - value at z_l of the affine function through the lifted tri); tri sorted (ccw)."""
    i, j, k = tri
    return h[l]*O(z, i, j, k) - h[i]*O(z, l, j, k) - h[j]*O(z, i, l, k) - h[k]*O(z, i, j, l)
def life(z, s, d, tri):
    """open interval (lo, hi) of theta where tri is a strict lower face of s + theta d; None = infinite; returns None if empty"""
    tri = tuple(sorted(tri)); m = len(z)
    lo, hi = None, None
    for l in range(m):
        if l in tri: continue
        A = G(z, s, tri, l); B = G(z, d, tri, l)
        if B == 0:
            if A <= 0: return None
            continue
        r = Fr(-A, B)
        if B > 0:
            if lo is None or r > lo: lo = r
        else:
            if hi is None or r < hi: hi = r
    if lo is not None and hi is not None and lo >= hi: return None
    return (lo, hi)
def clip01(iv, a=Fr(0), b=Fr(1)):
    if iv is None: return None
    lo, hi = iv
    lo = a if lo is None or lo < a else lo
    hi = b if hi is None or hi > b else hi
    return (lo, hi) if lo < hi else None
def central_sweep(z, s, d, p, q):
    """all triangles with one corner in each of X=0..p-1, Y=p..q-1, Z=q..m-1 that occur for some real theta, sorted by time"""
    m = len(z); out = []
    for a in range(p):
        for b in range(p, q):
            for c in range(q, m):
                iv = life(z, s, d, (a, b, c))
                if iv is not None: out.append((iv, (a, b, c)))
    key = lambda x: (x[0][0] is not None, x[0][0] if x[0][0] is not None else 0)
    out.sort(key=key)
    return out
def honey_walk(A, R):
    """walk of central triangles (a,b,c), 1-based, as read from cp-break/REPORT.md; B = A+C, C = 2R-1, sigma = A+C+2"""
    C = 2*R-1; B = A+C
    a, b, c = 1, B, 1
    w = [(a, b, c)]
    fwd = True
    while True:
        if fwd:
            while a < A or (a+b+c) != A+C+2:
                if a+b+c == A+C+2: a += 1
                else: b -= 1
                w.append((a, b, c))
        else:
            while a > 1 or (a+b+c) != A+C+2:
                if a+b+c == A+C+3: a -= 1
                else: b += 1
                w.append((a, b, c))
        if c == C: break
        c += 1; w.append((a, b, c)); b -= 1; w.append((a, b, c)); c += 1; w.append((a, b, c))
        fwd = not fwd
    return w, A, B, C
def to_idx(t, A, B):
    a, b, c = t
    return (a-1, A+b-1, A+B+c-1)
if __name__ == "__main__":
    for A, R in [(2,2),(3,2),(2,3),(3,3),(4,3)]:
        w, A_, B, C = honey_walk(A, R)
        mem = [t for t in w if sum(t) == A+C+2]
        print(A, R, "m", 2*A+4*R-2, "walk", len(w), "members", len(mem), A*R+(R+1)//2-1, w)
