import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
V = ['x','y','z','w','a','b','xq','yq']   # w = wt/2 ; leading order, V^2 = 1, N0 = 1/2
def solve(extra=[], qside=True, fullI=True, refined=True, verbose=False):
    names = list(V); A = []; bnd = []
    def var(n):
        if n not in names: names.append(n)
        return names.index(n)
    rows = []   # list of (dict coeff, rhs) meaning sum c*v <= rhs
    def le(d, r=0.0):
        for k in d: var(k)
        rows.append((d, r))
    def absle(lin, rhs_d, r=0.0):   # |lin| <= rhs_d + r
        d1 = dict(lin); d2 = {k: -v for k, v in lin.items()}
        for k, v in rhs_d.items(): d1[k] = d1.get(k, 0) - v; d2[k] = d2.get(k, 0) - v
        le(d1, r); le(d2, r)
    cnt = [0]
    def absvar(lin):
        cnt[0] += 1; t = 't%d' % cnt[0]; var(t); absle(lin, {t: 1}); return t
    def sumabs_le(lins, rhs_d, r=0.0):
        ts = [absvar(l) for l in lins]
        d = {t: 1 for t in ts}
        for k, v in rhs_d.items(): d[k] = d.get(k, 0) - v
        le(d, r)
    # Gamma side
    absle({'x': 2, 'y': -2}, {'a': 1}); absle({'x': 2, 'z': -1}, {'a': 1}); absle({'y': 2, 'z': -1}, {'a': 1})
    absle({'z': 2, 'w': -2}, {'b': 2})
    sumabs_le([{'x':1},{'y':1},{'z':2},{'w':1}], {}, 0.5)
    le({'a':1,'b':1}, 0.5)
    if fullI: sumabs_le([{'y':2,'z':-1},{'x':2,'z':-1},{'x':2,'y':-2}], {'a':2})
    if qside:
        # Q: x_Q,y_Q ; z same ; a_Q=b ; b_Q=a ; w_Q = x+y ; w = x_Q + y_Q
        le({'w':1,'xq':-1,'yq':-1}, 0); le({'w':-1,'xq':1,'yq':1}, 0)
        absle({'xq': 2, 'yq': -2}, {'b': 1}); absle({'xq': 2, 'z': -1}, {'b': 1}); absle({'yq': 2, 'z': -1}, {'b': 1})
        absle({'z': 2, 'x': -2, 'y': -2}, {'a': 2})
        sumabs_le([{'xq':1},{'yq':1},{'z':2},{'x':1,'y':1}], {}, 0.5)
        if fullI: sumabs_le([{'yq':2,'z':-1},{'xq':2,'z':-1},{'xq':2,'yq':-2}], {'b':2})
        if refined: sumabs_le([{'x':1},{'y':1},{'z':2},{'xq':1},{'yq':1}], {}, 0.5)
    for e in extra: e(le, absle, sumabs_le)
    n = len(names); Aub = []; bub = []
    for d, r in rows:
        row = [0.0]*n
        for k, v in d.items(): row[names.index(k)] += v
        Aub.append(row); bub.append(r)
    c = [0.0]*n; c[0] = -1
    bounds = [(None, None)]*n; bounds[4] = (0, None); bounds[5] = (0, None)
    res = linprog(c, A_ub=Aub, b_ub=bub, bounds=bounds, method='highs')
    xs = dict(zip(names, res.x))
    return -res.fun, {k: round(xs[k], 5) for k in V}
def fr(v): return Fraction(v).limit_denominator(500)
cases = {
 'A44 only (no Q, no full I)': dict(qside=False, fullI=False, refined=False),
 'A44 + full(I)': dict(qside=False, refined=False),
 '+ Q side (I,II,III for Q), no refined': dict(refined=False),
 '+ Q side + refined(III)': dict(),
}
if __name__ == "__main__":
 for k, kw in cases.items():
     m, s = solve(**kw); print(f'{k:45s} max x = {fr(m)}  ({m:.6f}) sol {s}')
 ext = {
  'z<=2b': lambda le, ab, sa: le({'z':1,'b':-2}),
  '|wt|<=2b': lambda le, ab, sa: ab({'w':2},{'b':2}),
  '|xQ|<=b/2 (C on Q)': lambda le, ab, sa: ab({'xq':1},{'b':0.5}),
  '(D) |x+y|<=a': lambda le, ab, sa: ab({'x':1,'y':1},{'a':1}),
  'z<=1.5b': lambda le, ab, sa: le({'z':1,'b':-1.5}),
  '|wt|<=b': lambda le, ab, sa: ab({'w':2},{'b':1}),
  '(Z) z<=b': lambda le, ab, sa: le({'z':1,'b':-1}),
  '(E) |x+xQ|<=1/4': lambda le, ab, sa: ab({'x':1,'xq':1},{},0.25),
  '(C) |x|<=sumA/4 = (a)/2 (a~sumA/2)': lambda le, ab, sa: ab({'x':1},{'a':0.5}),
  '(Z\'b) x2<=b with x2 = z (strip=0)': lambda le, ab, sa: le({'z':1,'b':-1}),
 }
 for k, e in ext.items():
     for kw in ({'qside': False, 'refined': False}, {}):
         m, s = solve([e], **kw); print(f'{k:40s} Qside={kw=={}}  max x = {fr(m)} ({m:.6f})  sol {s}')
