
import itertools, collections
from fractions import Fraction as Fr
import om20, lp20
from om20 import Struct, Bn, bit
def minor(m, labels):
    r = 0
    for x, y, z in itertools.combinations(range(len(labels)), 3):
        a, b, c = labels[x], labels[y], labels[z]
        if (m >> bit(a, b, c)) & 1: r |= 1 << bit(x, y, z)
    return r
def is_end(S, e, n):
    return S[1] <= 2 if e == 'L' else S[3] >= n - 1
def runs(T):
    out = []; k = 1
    for a, b in zip(T, T[1:]):
        if b == a + 1: k += 1
        else: out.append(k); k = 1
    out.append(k); return tuple(out)
def band_blocks(T, side, n):
    S = set(T)
    if side == 'L': cand = [j for j in range(4, n) if {(1, j), (2, j), (1, j + 1), (2, j + 1)} <= S]
    else: cand = [i for i in range(1, n - 3) if {(i, n - 1), (i + 1, n - 1), (i, n), (i + 1, n)} <= S]
    cnt, last = 0, -10
    for x in cand:
        if x >= last + 2: cnt += 1; last = x
    return cnt
def local(st, e, extra=None):
    """exact local LP at end e: returns (bound, exact_value_or_None, cert)."""
    n = st.N - 1
    obj = {S: io for S, io in st.iota.items() if is_end(S, e, n)}
    if extra: obj.update(extra)
    if not obj: return Fr(0), Fr(0), []
    b, v, cert = lp20.solve(st, obj=obj)
    return b, v, cert
def rowclass(st, e, T, coefs):
    n = st.N - 1; ep = em = ip = im = z = 0; prs = []
    for S, w in coefs:
        if S in st.iota:
            m = (w == st.iota[S])
            if is_end(S, e, n):
                ep += m; em += (not m); prs.append((S[1], S[3]))
            else:
                ip += m; im += (not m)
        else: z += 1
    blk = False
    if ep == 4:
        i0 = min(p[0] for p in prs); j0 = min(p[1] for p in prs)
        blk = set(prs) == {(i0, j0), (i0 + 1, j0), (i0, j0 + 1), (i0 + 1, j0 + 1)} and j0 >= i0 + 3
    T2 = T if e == 'L' else tuple(n - x for x in reversed(T))     # mirror so the end is always at 0
    three = set(T2) >= {0, 1, 2}
    return (ep, em, ip, im, z, 'blk' if blk else '', runs(T), len(st.cells[T]), tuple(x for x in T2 if x <= 1), three)
def small_ends(st):
    n = st.N - 1
    aL = sum(1 for S in st.iota if S[1] <= 2); aR = sum(1 for S in st.iota if S[3] >= n - 1)
    return (['L'] if aL < aR else ['R'] if aR < aL else ['L', 'R']), aL, aR
