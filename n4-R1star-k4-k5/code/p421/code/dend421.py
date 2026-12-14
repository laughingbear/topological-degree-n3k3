"""dend421.py -- P421 PH6: (D-end)  Phi_LP(gamma) - Phi_LP(gamma minus two end vertices) <= n - 2 for some end.
Exact LP values: lib18.lp_value_exact (exact Lemma-2 certificate = upper bound, exact rational primal point = lower bound)."""
from fractions import Fraction as Fr
import lib18, lib421

def lp_exact(st):
    if st.P == 0 or st.U == 0: return Fr(0), Fr(0)
    d = lib18.lp_value_exact(st)
    return d['bound'], (d['primal'] if d['primal'] is not None else None)

def dend(a):
    tag, N, s = a
    st = lib18.Struct(N, lib18.chi_from_string(N, s)); n = st.n
    ub, lb = lp_exact(st); out = dict(tag=tag, N=N, U=st.U, B=lib421.B(n), lp_ub=str(ub), lp_lb=str(lb)); ok = []; sure = True
    for t, drop in (('0', (0, 1)), ('n', (n - 1, n))):
        mu, ml = lp_exact(lib421.minor(st, drop)); out['m%s_ub' % t] = str(mu); out['m%s_lb' % t] = str(ml)
        if lb is None or ml is None or lb != ub or ml != mu: sure = False; ok.append(None)
        else: ok.append(ub - mu <= n - 2)
        out['d' + t] = str(ub - mu) if ml == mu and lb == ub else None
    out['exact'] = sure; out['some'] = any(x for x in ok if x is not None) if sure else None; out['both'] = all(ok) if sure else None
    return out
