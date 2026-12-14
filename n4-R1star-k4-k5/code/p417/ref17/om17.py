"""Own oriented-matroid lifting tools (5-set rule).
 * table5(G, T): the realisable sign patterns of the five circuits of the 5-set T, sigma_x = sign(C_x . h) with C_x the Cramer
   dependence of T \\ {x} in increasing label order.  Method (different from P414's): an exact basis (k1, k2) of the 2-dim kernel of
   the 3 x 5 matrix, coordinates c_x = (a_x, b_x) of each C_x in it, so sigma_x = sign <c_x, u> for u ranging over R^2; the sectors
   of the 5 lines are found by probing u = +-perp(c_x) +- delta c_x with an exact small delta.
 * om_milp: max over sign vectors sigma on all 4-sets obeying every 5-set table, as a MILP with one selection variable per allowed
   pattern of each 5-set (extended formulation; P414 used no-good rows instead).
"""
import itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from core17 import det3
from realise17 import null_space_exact, cramer

def coords5(G, T):
    rows = [list(G[t]) for t in T]
    M = [[rows[c][r] for c in range(5)] for r in range(3)]       # 3 x 5
    K = null_space_exact(M); assert len(K) == 2
    k1, k2 = K
    # pick two coordinates where (k1, k2) is invertible
    for i, j in itertools.combinations(range(5), 2):
        det = k1[i] * k2[j] - k1[j] * k2[i]
        if det != 0: break
    cs = []
    for x in range(5):
        Q = tuple(T[q] for q in range(5) if q != x)
        C = cramer(G, Q); v = [Fr(0)] * 5
        for coef, lab in zip(C, Q): v[T.index(lab)] = coef
        a = (v[i] * k2[j] - v[j] * k2[i]) / det; b = (k1[i] * v[j] - k1[j] * v[i]) / det
        assert all(v[t] == a * k1[t] + b * k2[t] for t in range(5))
        cs.append((a, b))
    return cs

def patterns_from_coords(cs):
    pats = set()
    for x in range(5):
        a, b = cs[x]; perp = (-b, a)
        # delta small enough that no other sign changes
        lim = None
        for y in range(5):
            if y == x: continue
            num = abs(cs[y][0] * perp[0] + cs[y][1] * perp[1]); den = abs(cs[y][0] * a + cs[y][1] * b)
            assert num != 0
            if den != 0:
                q = num / den; lim = q if lim is None or q < lim else lim
        delta = (lim / 2) if lim is not None else Fr(1)
        for s1 in (1, -1):
            for s2 in (1, -1):
                u = (s1 * perp[0] + s2 * delta * a, s1 * perp[1] + s2 * delta * b)
                p = []
                for y in range(5):
                    v = cs[y][0] * u[0] + cs[y][1] * u[1]; assert v != 0; p.append(1 if v > 0 else -1)
                pats.add(tuple(p))
    return pats

def table5(G, T):
    """returns (list of the five circuits in the order x = T[0..4] omitted, set of allowed sign tuples)"""
    cs = coords5(G, T); pats = patterns_from_coords(cs)
    circs = [tuple(T[q] for q in range(5) if q != x) for x in range(5)]
    return circs, pats

def all_tables(G):
    return {T: table5(G, T) for T in itertools.combinations(range(len(G)), 5)}

def check_om(tabs, sigma):
    """number of 5-sets whose pattern is not allowed"""
    return sum(1 for T, (circs, pats) in tabs.items() if tuple(sigma[Q] for Q in circs) not in pats)

def om_milp(N, tabs, objective=None, forms=None, tlim=600):
    """variables sigma_Q (Cramer convention) on all 4-sets; maximise sum objective[Q] sigma_Q, or t <= every form (dict Q -> coef)."""
    circ = list(itertools.combinations(range(N), 4)); ix = {Q: q for q, Q in enumerate(circ)}; nQ = len(circ)
    zoff = nQ; zl = []
    for T, (circs, pats) in tabs.items():
        for p in sorted(pats): zl.append((T, p))
    nz = len(zl); use_t = forms is not None
    nv = nQ + nz + (1 if use_t else 0); tvar = nv - 1
    nrows = len(tabs) * 6 + (len(forms) if use_t else 0)
    A = lil_matrix((nrows, nv)); lo = []; hi = []; r = 0
    zi = 0; zstart = {}
    for T, (circs, pats) in tabs.items():
        ps = sorted(pats); zstart[T] = zi
        for q in range(len(ps)): A[r, zoff + zi + q] = 1
        lo.append(1); hi.append(1); r += 1
        for c, Q in enumerate(circs):
            A[r, ix[Q]] = 1
            for q, p in enumerate(ps):
                if p[c] == 1: A[r, zoff + zi + q] = -1
            lo.append(0); hi.append(0); r += 1
        zi += len(ps)
    cobj = np.zeros(nv); const = 0
    if use_t:
        for D in forms:
            A[r, tvar] = 1
            for Q, v in D.items(): A[r, ix[Q]] = -2 * v
            lo.append(-np.inf); hi.append(-sum(D.values())); r += 1
        cobj[tvar] = -1
    else:
        for Q, w in objective.items(): cobj[ix[Q]] = -2 * w; const += w
    integ = np.ones(nv); lb = np.zeros(nv); ub = np.ones(nv)
    if use_t: integ[tvar] = 0; lb[tvar] = -1e4; ub[tvar] = 1e4
    res = milp(cobj, constraints=LinearConstraint(A.tocsr()[:r], np.array(lo), np.array(hi)), integrality=integ,
               bounds=Bounds(lb, ub), options=dict(time_limit=tlim, mip_rel_gap=0))
    db = getattr(res, 'mip_dual_bound', None)
    if res.x is None: return None, None, res.status, db
    sigma = {Q: (1 if res.x[ix[Q]] > 0.5 else -1) for Q in circ}
    if use_t: return -res.fun, sigma, res.status, (-db if db is not None else None)
    return -res.fun - const, sigma, res.status, ((-db - const) if db is not None else None)
