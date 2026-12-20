# Batch 73: NLP (box branch-and-bound over (a,b)) for round-11 rows. Leading order, V^2 = 1.
import io, contextlib, numpy as np, sys
from fractions import Fraction as F
from scipy.optimize import linprog
from lp71 import build, twoxa, x2Cb
def box_rows(a0, a1, b0, b1, use):
    """rows valid for a in [a0,a1], b in [b0,b1]; bilinear/quadratic terms replaced by valid linear upper envelopes."""
    a0, a1, b0, b1 = map(F, (a0, a1, b0, b1))
    def ex(le, ab, sa):
        le({'a': 1}, a1); le({'a': -1}, -a0); le({'b': 1}, b1); le({'b': -1}, -b0)
        # M = sum mu / V^2 : 0 <= M <= 2b, M <= 2a
        le({'M': -1}); le({'M': 1, 'b': -2}); le({'M': 1, 'a': -2})
        # q ~ M^2 upper: secant on M in [0, 2 b1]  (M^2 <= 2b1*M);  and M^2 <= M*2b <= ... use secant
        m1 = 2*min(a1, b1)
        if 'S' in use:   # Theorem S on halves: |x2| <= M + Y, Y <= M/2, Y <= 3 M^2
            ab({'x2': 1}, {'M': 1, 'Y': 1}); le({'Y': 1, 'M': F(-1, 2)}); le({'Y': 1, 'M': -3*m1})  # 3M^2 <= 3*m1*M on [0,m1]
        if 'Tx2' in use:  # Theorem T, K=-Gamma2: |x2| <= M + E2, E2 <= M/2, E2 <= 2ab
            ab({'x2': 1}, {'M': 1, 'E2': 1}); le({'E2': 1, 'M': F(-1, 2)})
            le({'E2': 1, 'P': -2})
        if 'Tz' in use:   # Theorem T, K = Gamma~ : |z| <= 2b + 2ab
            ab({'z': 1}, {'b': 2, 'P': 2})
        if 'Tw' in use:   # Theorem T, H = Gamma~, K = Gamma~_1 : |w| <= 2b + 2b^2
            ab({'w': 1}, {'b': 2, 'Qb': 2})
        if 'Tx' in use:   # Theorem T, K = -Gamma : |x| <= a + a^2 (useless check)
            ab({'x': 1}, {'a': 1, 'Qa': 1})
        # McCormick upper envelopes for P = ab, Qb = b^2, Qa = a^2
        le({'P': 1, 'b': -a1, 'a': -b0}, -a1*b0); le({'P': 1, 'b': -a0, 'a': -b1}, -a0*b1)
        le({'Qb': 1, 'b': -(b0+b1)}, -b0*b1); le({'Qa': 1, 'a': -(a0+a1)}, -a0*a1)
    return ex
def solve_box(box, use, base=('twoxa', 'x2Cb3')):
    ex = [twoxa, x2Cb(3), box_rows(*box, use)]
    names, rows = build(ex, False)
    n = len(names)
    A = np.array([[float(d.get(k, 0)) for k in names] for d, r in rows]); bb = np.array([float(r) for d, r in rows])
    c = np.zeros(n); c[0] = -1
    res = linprog(c, A_ub=A, b_ub=bb, bounds=[(-1, 1)]*n, method='highs')
    if res.status == 2: return None, None, names, rows, None
    assert res.status == 0, res.message
    return -res.fun, res, names, rows, A
if __name__ == '__main__':
    use = sys.argv[1].split(',') if len(sys.argv) > 1 else ['S']
    best = (0, None)
    N = 60
    for i in range(N):
        for k in range(N):
            a0, a1 = F(i, 2*N), F(i+1, 2*N); b0, b1 = F(k, 2*N), F(k+1, 2*N)
            if a0 + b0 > F(1, 2): continue
            v = solve_box((a0, a1, b0, b1), use)[0]
            if v is not None and v > best[0]: best = (v, (float(a0), float(b0)))
    print(use, 'grid upper bound max x =', best, ' 23/84 =', 23/84)
