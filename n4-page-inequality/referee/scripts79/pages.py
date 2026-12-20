"""Reviewer's own exact page enumeration for the pencil of C_k (no floats)."""
import sys, random
from fractions import Fraction
from functools import cmp_to_key
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *


def comp_basis(vk, vk1, rng):
    while True:
        u1 = cross(vk, vk1, rvec(rng, 30)); u2 = cross(vk, vk1, rvec(rng, 30))
        if det4(vk, vk1, u1, u2) != 0:
            return u1, u2


def page_points(H, k, rng):
    """one integer point w in each open cell of the pencil (pages S^+ = side of w). Exact."""
    n = len(H); vk, vk1 = H[k], H[(k+1) % n]
    u1, u2 = comp_basis(vk, vk1, rng)
    D = det4(vk, vk1, u1, u2)
    dirs = []
    for l in range(n):
        if l in (k, (k+1) % n):
            continue
        y = H[l]
        c1 = det4(vk, vk1, y, u2) * sg(D); c2 = det4(vk, vk1, u1, y) * sg(D)
        dirs += [(c1, c2), (-c1, -c2)]
    def half(d): return 0 if (d[1] > 0 or (d[1] == 0 and d[0] > 0)) else 1
    def cmp(a, b):
        ha, hb = half(a), half(b)
        if ha != hb: return ha - hb
        cr = a[0]*b[1] - a[1]*b[0]
        return -1 if cr > 0 else (1 if cr < 0 else 0)
    dirs.sort(key=cmp_to_key(cmp))
    out = []
    m = len(dirs)
    for i in range(m):
        a, b = dirs[i], dirs[(i+1) % m]
        if a[0]*b[1] - a[1]*b[0] <= 0:
            raise Degen('gap >= pi or parallel')
        # normalise roughly to equal size to land well inside the cell (any positive combination works)
        na = max(abs(a[0]), abs(a[1])); nb = max(abs(b[0]), abs(b[1]))
        c = (a[0]*nb + b[0]*na, a[1]*nb + b[1]*na)
        w = add(scal(c[0], u1), scal(c[1], u2))
        out.append(w)
    return out


def P_page(H, k, w, r):
    q = [None]*len(H); q[k] = w
    return sum(1 for c in tip_crossings(H, q, k, r) if c[5] > 0 and c[1] == 1)


def min_pages(H, rng, r):
    ws = []; tot = 0
    for k in range(len(H)):
        best = None
        for w in page_points(H, k, rng):
            p = P_page(H, k, w, r)
            if best is None or p < best[0]:
                best = (p, w)
        ws.append(best[1]); tot += best[0]
    return ws, tot
