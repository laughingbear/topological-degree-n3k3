"""Own MILP helpers (scipy/HiGHS), formulation different from the package's: at most two sign changes around a cyclic list is
encoded as 'at most one descent 1 -> 0' with continuous descent variables d_t >= y_t - y_{t+1}, d_t >= 0, sum_t d_t <= 1."""
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def max_min_linear(varlist, lists, forms, tlim=300, objective=None):
    """variables y_S in {0,1} (eta = 2y - 1) for S in varlist; lists = cyclic lists of variables (<= 2 changes each);
    forms = list of dicts S -> coeff; maximise t subject to t <= sum c_S eta_S for every form (or, if objective is given,
    maximise sum objective[S] eta_S and ignore forms).  Returns (value, eta, status, dual_bound)."""
    ix = {S: q for q, S in enumerate(varlist)}; nS = len(varlist)
    if nS == 0: return (0 if objective is not None else min((0 for D in forms), default=0)), {}, 0, 0
    L = [c for c in lists if len(c) >= 4]
    nd = sum(len(c) for c in L)
    use_t = objective is None
    nv = nS + nd + (1 if use_t else 0); T = nv - 1
    rows = 2 * 0 + nd + len(L) + (len(forms) if use_t else 0)
    A = lil_matrix((rows, nv)); lo = []; hi = []; r = 0; off = nS
    for c in L:
        m = len(c)
        for t in range(m):
            a, b = ix[c[t]], ix[c[(t + 1) % m]]
            A[r, off + t] = 1; A[r, a] = -1; A[r, b] = 1; lo.append(0); hi.append(np.inf); r += 1   # d_t >= y_a - y_b
        for t in range(m): A[r, off + t] = 1
        lo.append(-np.inf); hi.append(1); r += 1; off += m
    cobj = np.zeros(nv); const = 0
    if use_t:
        for D in forms:
            A[r, T] = 1
            for S, v in D.items(): A[r, ix[S]] = -2 * v
            lo.append(-np.inf); hi.append(-sum(D.values())); r += 1
        cobj[T] = -1
    else:
        for S, w in objective.items(): cobj[ix[S]] = -2 * w; const += w
    integ = np.zeros(nv); integ[:nS] = 1
    lb = np.zeros(nv); ub = np.ones(nv)
    if use_t: lb[T] = -1e4; ub[T] = 1e4
    res = milp(cobj, constraints=LinearConstraint(A.tocsr()[:r], np.array(lo), np.array(hi)), integrality=integ,
               bounds=Bounds(lb, ub), options=dict(time_limit=tlim, mip_rel_gap=0))
    db = getattr(res, 'mip_dual_bound', None)
    if res.x is None: return None, None, res.status, db
    eta = {S: (1 if res.x[ix[S]] > 0.5 else -1) for S in varlist}
    if use_t: return -res.fun, eta, res.status, (-db if db is not None else None)
    return -res.fun - const, eta, res.status, ((-db - const) if db is not None else None)
