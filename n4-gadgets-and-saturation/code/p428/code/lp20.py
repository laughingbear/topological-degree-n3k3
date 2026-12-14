"""ref20 exact LP (own code). max sum_crossing iota*eta over Q; HiGHS (scipy) for floats; EXACT rational dual certificate (Lemma 2) and
EXACT rational primal point (checked against every row and the box). value is exact iff primal objective == certificate bound."""
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from om20 import rows

def solve(st, want_primal=True, obj=None, full=False):
    """obj: dict 4-set -> coefficient (default st.iota).  full=True also returns a rigorous lower bound (exact feasible point value)."""
    R = rows(st)
    obj = st.iota if obj is None else obj
    U = sum(abs(v) for v in obj.values())
    if not R:
        return (Fr(U), Fr(U), [], Fr(U)) if full else (Fr(U), Fr(U), [])
    var = sorted(set(obj) | {S for _, co in R for S, _ in co})
    ix = {S: k for k, S in enumerate(var)}
    rr, cc, vv = [], [], []
    for r, (T, co) in enumerate(R):
        for S, w in co:
            rr += [2 * r, 2 * r + 1]; cc += [ix[S], ix[S]]; vv += [w, -w]
    A = csr_matrix((vv, (rr, cc)), shape=(2 * len(R), len(var)))
    c = np.zeros(len(var))
    for S, io in obj.items(): c[ix[S]] = io
    res = linprog(-c, A_ub=A, b_ub=np.full(2 * len(R), 2.0), bounds=(-1, 1), method='highs')
    assert res.status == 0, res.message
    marg = res.ineqlin.marginals
    cert = []
    resid = {S: Fr(io) for S, io in obj.items()}
    tot = Fr(0)
    for k, mv in enumerate(marg):
        y = Fr(-float(mv)).limit_denominator(3000)
        if y <= 0: continue
        T, co = R[k // 2]; sg = 1 if k % 2 == 0 else -1
        coefs = tuple((S, sg * w) for S, w in co)
        cert.append((T, coefs, y)); tot += y
        for S, w in coefs: resid[S] = resid.get(S, Fr(0)) - y * w
    bound = 2 * tot + sum(abs(v) for v in resid.values())
    val = None; lower = None
    if want_primal or full:
        for den in (60, 1000, 100000):
            x = [min(Fr(1), max(Fr(-1), Fr(float(v)).limit_denominator(den))) for v in res.x]
            ok = all(abs(sum(w * x[ix[S]] for S, w in co)) <= 2 for _, co in R)
            if ok:
                ov = sum(io * x[ix[S]] for S, io in obj.items())
                if lower is None or ov > lower: lower = ov
                if ov == bound: val = ov; break
    return (bound, val, cert, lower) if full else (bound, val, cert)
