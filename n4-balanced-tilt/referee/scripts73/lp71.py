# Batch 71: LP with Fable round-10 constraints; exact rational dual certificate + exact primal point.
import io, contextlib, numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
with contextlib.redirect_stdout(io.StringIO()):
    import lp69b
from lp69b import octs
def build(extra, qside, fullI=True, refined=True):
    names = ['x','y','z','w','a','b','xq','yq']; rows = []
    def var(n):
        if n not in names: names.append(n)
    def le(d, r=0.0):
        for k in d: var(k)
        rows.append((dict(d), F(r).limit_denominator(10**6)))
    def absle(lin, rhs_d, r=0.0):
        d1 = dict(lin); d2 = {k: -v for k, v in lin.items()}
        for k, v in rhs_d.items(): d1[k] = d1.get(k, 0) - v; d2[k] = d2.get(k, 0) - v
        le(d1, r); le(d2, r)
    cnt = [0]
    def absvar(lin):
        cnt[0] += 1; t = 't%d' % cnt[0]; var(t); absle(lin, {t: 1}); return t
    def sumabs_le(lins, rhs_d, r=0.0):
        ts = [absvar(l) for l in lins]; d = {t: 1 for t in ts}
        for k, v in rhs_d.items(): d[k] = d.get(k, 0) - v
        le(d, r)
    absle({'x': 2, 'y': -2}, {'a': 1}); absle({'x': 2, 'z': -1}, {'a': 1}); absle({'y': 2, 'z': -1}, {'a': 1})
    absle({'z': 2, 'w': -2}, {'b': 2})
    sumabs_le([{'x':1},{'y':1},{'z':2},{'w':1}], {}, 0.5)
    le({'a':1,'b':1}, 0.5); le({'a':-1}); le({'b':-1})
    if fullI: sumabs_le([{'y':2,'z':-1},{'x':2,'z':-1},{'x':2,'y':-2}], {'a':2})
    if qside:
        le({'w':1,'xq':-1,'yq':-1}, 0); le({'w':-1,'xq':1,'yq':1}, 0)
        absle({'xq': 2, 'yq': -2}, {'b': 1}); absle({'xq': 2, 'z': -1}, {'b': 1}); absle({'yq': 2, 'z': -1}, {'b': 1})
        absle({'z': 2, 'x': -2, 'y': -2}, {'a': 2})
        sumabs_le([{'xq':1},{'yq':1},{'z':2},{'x':1,'y':1}], {}, 0.5)
        if fullI: sumabs_le([{'yq':2,'z':-1},{'xq':2,'z':-1},{'xq':2,'yq':-2}], {'b':2})
        if refined: sumabs_le([{'x':1},{'y':1},{'z':2},{'xq':1},{'yq':1}], {}, 0.5)
    for e in extra: e(le, absle, sumabs_le)
    return names, rows
def rref_solve(M, m):
    M = [row[:] for row in M]; piv = []; r = 0
    for c in range(m):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; pv = M[r][c]; M[r] = [v / pv for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    assert all(M[i][m] == 0 for i in range(r, len(M))), 'inconsistent'
    y = [F(0)]*m
    for i, c in enumerate(piv): y[c] = M[i][m]
    return y
def solve_exact(extra, qside):
    names, rows = build(extra, qside); n = len(names)
    A = np.array([[float(d.get(k, 0)) for k in names] for d, r in rows]); bb = np.array([float(r) for d, r in rows])
    c = np.zeros(n); c[0] = -1
    res = linprog(c, A_ub=A, b_ub=bb, bounds=[(None, None)]*n, method='highs')
    assert res.status == 0, res.message
    val = -res.fun; y = -res.ineqlin.marginals
    S = [i for i in range(len(rows)) if y[i] > 1e-9]
    M = [[F(rows[i][0].get(k, 0)).limit_denominator(10**6) for i in S] + [F(1 if k == 'x' else 0)] for k in names]
    ys = rref_solve(M, len(S))
    ok = all(v >= 0 for v in ys)
    U = sum(ys[t] * rows[S[t]][1] for t in range(len(S))) if ok else None
    # exact primal check of rationalized optimum point
    xs = [F(v).limit_denominator(10**4) for v in res.x]
    feas = all(sum(F(d.get(k, 0)) * xs[names.index(k)] for k in d) <= r for d, r in rows)
    return val, U, ok, xs[0], feas, {k: xs[names.index(k)] for k in ['x','y','z','w','a','b'] + [k for k in ('x2','sg','s') if k in names]}
twoxa = lambda le, ab, sa: ab({'x2': 1, 'x': -2}, {'a': 1})       # |x2 - 2x| <= a  (batch 69; contains 2x <= a + x2)
def x2Cb(C): return lambda le, ab, sa: ab({'x2': 1}, {'b': C})    # |x2| <= C b
def x2Ca(C): return lambda le, ab, sa: ab({'x2': 1}, {'a': C})
def fable_s(le, ab, sa):  # s = 1/2 sum mu <= min(a,b); |sigma| <= 2s; |x2 - sigma| <= s
    le({'s': 1, 'a': -1}); le({'s': 1, 'b': -1}); le({'s': -1})
    ab({'sg': 1}, {'s': 2}); ab({'x2': 1, 'sg': -1}, {'s': 1})
if __name__ == '__main__':
    cases = [
     ('A44 Gamma-side only (I full,II,III) [9/32 check]', [], False),
     ('A44 + |x2-2x|<=a', [twoxa], False),
     ('A44 + |x2-2x|<=a + |x2|<=3b  (all V)', [twoxa, x2Cb(3)], False),
     ('A44 + octs + |x2-2x|<=a + |x2|<=3b  (all V)', [octs, twoxa, x2Cb(3)], False),
     ('A44 + octs + Qside + |x2|<=3b  (V even; = batch70 table)', [octs, twoxa, x2Cb(3)], True),
     ('A44 + |x2-2x|<=a + Fable s-variable (all V)', [twoxa, fable_s], False),
     ('A44 + octs + |x2-2x|<=a + Fable s (all V)', [octs, twoxa, fable_s], False),
     ('A44 + octs + Qside + Fable s (V even)', [octs, twoxa, fable_s], True),
     ('A44 + |x2-2x|<=a + |x2|<=3b + |x2|<=3a', [twoxa, x2Cb(3), x2Ca(3)], False),
     ('A44 + |x2-2x|<=a + |x2|<=2b  (C=2 hypothetical)', [twoxa, x2Cb(2)], False),
     ('A44 + |x2-2x|<=a + |x2|<=b  (C=1 hypothetical)', [twoxa, x2Cb(1)], False),
    ]
    for name, ex, qs in cases:
        val, U, ok, xr, feas, pt = solve_exact(ex, qs)
        print(f'{name}\n   float max x = {val:.8f}; exact dual bound U = {U} (dual ok={ok}); rational primal x = {xr} feasible={feas}; kappa = {U/2 if U is not None else None}\n   point {pt}')
