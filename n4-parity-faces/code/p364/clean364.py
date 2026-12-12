"""P364 clean packings in a family (default: parity faces).  A clean certificate uses 4-term relations with weight 1, each with an
orientation o in {+1,-1}; on its H-facets iota must equal o*(-1)^position (so the relation bounds their iota-weighted sum by 2);
every H-facet is covered at most once; every non-H facet is used with net signed weight 0 (exact cancellation).
cost = 2 * (#relations) + (#crossing pairs not covered)  >=  the LP value.  Exact ILP (scipy milp / HiGHS)."""
import numpy as np, itertools
from scipy.optimize import milp, LinearConstraint, Bounds
import lib364
def clean(g, mode='par', ret=False):
    pairs, rels, meta, cycles = lib364.setup(g, mode)
    H = list(pairs); hid = {F: i for i, F in enumerate(H)}
    cand = []   # (q, o, meta)
    for q, m in zip(rels, meta):
        for o in (1, -1):
            if all(pairs[F][1] == o * (-1) ** p for p, F in enumerate(q) if F in pairs): cand.append((q, o, m))
    nonH = sorted({F for q, _, _ in cand for F in q if F not in pairs}); nid = {F: i for i, F in enumerate(nonH)}
    n = len(cand); nh = len(H)
    # variables: x (n) then y_H uncovered indicator not needed: cost = 2 sum x + nh - covered
    c = np.zeros(n)
    A1 = np.zeros((nh, n)); A2 = np.zeros((len(nonH), n))
    for v, (q, o, m) in enumerate(cand):
        nH = 0
        for p, F in enumerate(q):
            if F in pairs: A1[hid[F], v] += 1; nH += 1
            else: A2[nid[F], v] += o * (-1) ** p
        c[v] = 2 - nH
    cons = [LinearConstraint(A1, -np.inf, 1)]
    if len(nonH): cons.append(LinearConstraint(A2, 0, 0))
    if n == 0: return nh
    res = milp(c, constraints=cons, integrality=np.ones(n), bounds=Bounds(0, 1))
    assert res.status == 0
    val = nh + res.fun
    if ret: return val, [cand[v] for v in range(n) if res.x[v] > 0.5]
    return round(val, 6)
