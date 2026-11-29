"""Paper item 2: cyclic optimum C_i = (-1)^i (cos t, sin t, cos 3t, sin 3t), t = pi i / V, V odd.
Rigorous: every 4x4 minor of the TRUE trigonometric map is enclosed with mpmath interval arithmetic (60 digits) and must
exclude 0; its sign must equal the sign of the same minor of the integer map round(1e12*C). Degree and costs depend
only on those signs, so the exact integer evaluation is then an exact statement about the true map."""
import sys
sys.path.insert(0, '/home/claude/referee')
from itertools import combinations
from collections import Counter
from mpmath import iv, mp
from ref_core import *
iv.dps = 60; mp.dps = 60
def idet(rows):
    a, b, c, d = rows
    def d3(p, q, r): return p[0]*(q[1]*r[2]-q[2]*r[1]) - p[1]*(q[0]*r[2]-q[2]*r[0]) + p[2]*(q[0]*r[1]-q[1]*r[0])
    m = rows; tot = iv.mpf(0)
    for i in range(4):
        r = [m[k][1:] for k in range(4) if k != i]
        tot += (-1)**i * m[i][0] * d3(*r)
    return tot
for V in (7, 9, 11, 13, 15, 17, 19, 21):
    b = (V - 3) // 2
    Ct = []; Ci = []
    for i in range(V):
        t = iv.pi * i / V; s = (-1)**i
        Ct.append([s*iv.cos(t), s*iv.sin(t), s*iv.cos(3*t), s*iv.sin(3*t)])
        tm = mp.pi * i / V
        Ci.append(tuple(int(mp.nint(s * f * mp.mpf(10)**12)) for f in (mp.cos(tm), mp.sin(tm), mp.cos(3*tm), mp.sin(3*tm))))
    nz = 0
    for S in combinations(range(V), 4):
        D = idet([Ct[x] for x in S])
        Di = det4(*(Ci[x] for x in S))
        assert not (D.a <= 0 <= D.b), ("minor not certified nonzero", V, S)
        assert (D.a > 0) == (Di > 0) and Di != 0
        nz += 1
    d = deg(Ci)
    pc = pair_costs(Ci)
    adj = Counter(); non = Counter(); gap = {}
    for (j, k), v in pc.items():
        g = min(k - j, V - (k - j))
        (adj if g == 1 else non)[v] += 1
        gap.setdefault(g, set()).add(v)
    c = sorted(set(d - deg(Ci, V, (j,)) for j in range(V)))
    print("V=%2d: %d minors certified; deg=%d (D(V)=%d); b=%d; single costs %s; neighbouring-pair costs %s; other pairs %s (2b-1=%d); by gap: %s" % (
        V, nz, d, (V-1)*(V-3)//8, b, c, dict(adj), dict(non), 2*b-1, {g: sorted(s) for g, s in sorted(gap.items())}), flush=True)
