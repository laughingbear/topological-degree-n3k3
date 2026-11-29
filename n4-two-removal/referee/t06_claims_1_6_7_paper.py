"""Rules 5-8: exact tests of claim 1 (Lemma A), claim 6 (flux), claim 7 (path reformulation) and the paper items
1 and 3, on random integer maps and on the maps of data/ (the 116 float maps are rounded to integers x 1e9)."""
import sys, json, glob, random
from fractions import Fraction
from collections import Counter
sys.path.insert(0, '/home/claude/referee')
from ref_core import *
DATA = sys.argv[1]
rng = random.Random(606)

def flux(C, j):
    """sum over passages of (i mod 2) - (o mod 2), exact. Path: -C_k, k = j+2, j+3, ..., j-1, closed."""
    V = len(C)
    B = [C[(j - 1) % V], C[j], C[(j + 1) % V], C[(j + 2) % V]]
    D = det4(*B); sD = sgn(D)
    def X(P):   # coordinates in basis B, times |D|
        out = []
        for i in range(4):
            rows = list(B); rows[i] = P
            out.append(sD * det4(*rows))
        return out
    ks = [(j + 2 + t) % V for t in range(V - 2)]
    pts = [X(tuple(-x for x in C[k])) for k in ks]
    n = len(pts); tot = 0; npass = 0
    for s in range(n):
        p, q = pts[s], pts[(s + 1) % n]
        if any(p[i] <= 0 and q[i] <= 0 for i in range(4)):
            continue
        inc = [(Fraction(-p[i], q[i] - p[i]), i) for i in range(4) if p[i] <= 0 < q[i]]
        dec = [(Fraction(p[i], p[i] - q[i]), i) for i in range(4) if q[i] <= 0 < p[i]]
        tin, fin, tout, fout = Fraction(0), None, Fraction(1), None
        if inc:
            tin, fin = max(inc)
            assert tin > 0 and sum(1 for t, _ in inc if t == tin) == 1, "tie at entry"
        if dec:
            tout, fout = min(dec)
            assert tout < 1 and sum(1 for t, _ in dec if t == tout) == 1, "tie at exit"
        if tin < tout:
            if fin is not None: tot += fin % 2; npass += 1
            if fout is not None: tot -= fout % 2
        else:
            assert tin != tout, "tie"
    return tot, npass, sD

def ell(P, u):
    n = len(P); tot = 0
    for i in range(n - 1):
        for k in range(i + 2, n - 1):
            G = (P[i], P[i + 1], P[k], P[k + 1])
            D = det4(*G); ok = True
            for r in range(4):
                rows = list(G); rows[r] = u
                dd = det4(*rows); assert dd != 0
                if sgn(dd) != sgn(D): ok = False; break
            if ok: tot += sgn(D)
    return tot

maps = []
for f in sorted(glob.glob(DATA + '/map_*.json')):
    maps.append(('data', [tuple(int(x) for x in v) for v in json.load(open(f))], None))
for f in sorted(glob.glob(DATA + '/maps_*.jsonl')):
    for line in open(f):
        r = json.loads(line)
        maps.append(('jsonl', [tuple(round(x * 10**9) for x in v) for v in r['C']], r))
for V in (7, 8, 9, 10, 11, 12, 13):
    for _ in range(60 if V <= 10 else 25):
        maps.append(('rand', rand_map(V, 40, rng), None))

st = Counter(); maxc = Counter(); sig1 = set(); sig6 = set(); crossS = Counter()
for kind, C, rec in maps:
    V = len(C); b = (V - 3) // 2
    assert all_minors_nonzero(C)
    d, c, a = costs(C)
    if rec is not None:            # compare with the authors' stored tables
        st['jsonl maps'] += 1
        ok = (rec['deg'] == d and rec['c'] == c and all(rec['P'][j][(j + 1) % V] == a[j] for j in range(V)))
        pc = pair_costs(C)
        ok = ok and all(rec['P'][j][k] == pc[(j, k)] for (j, k) in pc)
        st['jsonl tables agree with exact (deg, c, all pair costs)'] += ok
    # ---- claim 1
    for j in range(V):
        assert abs(c[j]) <= b, ("LEMMA A VIOLATED", V, j, c[j])
        maxc[(V, b)] = max(maxc[(V, b)], abs(c[j]))
        Gp = [k for k in range(V) if k != j]
        tri = ((j - 1) % V, j, (j + 1) % V)
        I = 0; ncross = 0
        for t in range(V - 1):
            x = arc_tri(C, Gp[t], Gp[(t + 1) % (V - 1)], *tri)
            I += x
            aa, bb = Gp[t], Gp[(t + 1) % (V - 1)]
            if len({aa, bb, *tri}) == 5:
                s1 = sgn(det4(C[tri[0]], C[tri[1]], C[tri[2]], C[aa])); s2 = sgn(det4(C[tri[0]], C[tri[1]], C[tri[2]], C[bb]))
                ncross += (s1 != s2)
        assert ncross <= V - 4
        crossS[(V, ncross == V - 4)] += 1
        if I != 0: sig1.add(sgn(I) * sgn(c[j]))
        assert abs(I) == abs(c[j])
    # ---- paper item 1: a_j = c_j + cost of j+1 in the polygon without j
    for j in range(V):
        assert a[j] == c[j] + (deg(C, V, (j,)) - deg(C, V, (j, (j + 1) % V)))
        assert abs(a[j]) <= b + (V - 4) // 2
    # ---- claim 6
    for j in range(V):
        fl, npass, sD = flux(C, j)
        st['flux evaluations'] += 1
        if fl != 0: sig6.add(sgn(a[j]) * sD * sgn(fl))
        assert abs(fl) == abs(a[j]), ("FLUX MISMATCH", V, j, a[j], fl)
    # ---- claim 7
    u = tuple(-x for x in C[0]); P = [C[i] for i in range(1, V)]
    L = ell(P, u); assert L == M4(C, V, tuple(range(V)), 0) == d
    for jj in range(len(P) - 1):           # remove p_jj, p_jj+1  == vertices jj+1, jj+2
        L2 = ell(P[:jj] + P[jj + 2:], u)
        S = (jj + 1, jj + 2)
        assert L2 == M4(C, V, tuple(i for i in range(V) if i not in S), 0) == deg(C, V, S)
        st['claim-7 path identities'] += 1
    # ---- paper item 3
    import math
    g = math.gcd(3, V)
    comps = [[(s + 3 * t) % V for t in range(V // g)] for s in range(g)]
    L3 = lk_anti(C, list(range(V)), comps)
    assert sum(a) == 6 * d - L3, ("SUM FORMULA", V, sum(a), d, L3)
    st['sum-formula checks'] += 1
    st['maps'] += 1
print(dict(st))
print("claim 1: max |c_j| seen, keyed by (V, b):", dict(sorted(maxc.items())))
print("claim 1: c_j = sigma * I(A Gamma', Delta_j), sigma values seen:", sig1)
print("claim 1: number of (map, j) with exactly V-4 arcs crossing S / fewer:", {V: (crossS[(V, True)], crossS[(V, False)]) for V in range(7, 14)})
print("claim 6: a_j = sigma6 * sign det(C_j-1..C_j+2) * flux_j, sigma6 values seen over ALL maps:", sig6)
