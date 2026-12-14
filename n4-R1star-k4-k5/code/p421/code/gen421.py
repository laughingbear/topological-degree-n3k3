"""gen421.py -- P421 PH5: the general 0/1 'iota-consistent' dual.
Candidate rows: Lemma-1 rows whose coefficients on crossing members equal iota (any number c = 0..4 of crossing members).
Choose rows z in {0,1}: every crossing pair in at most one chosen row; every non-crossing set has total coefficient 0.
Then sum of chosen rows = iota on the covered crossing pairs S and 0 elsewhere, so Lemma 2 gives  X <= U - sum_r z_r (c_r - 2).
Gadget A = one row with c = 4; gadget B = two rows with c = 3; chains / trees are the new members.
S_int = max 0/1 saving (ILP); S_frac = the same with 0 <= z <= 1 (LP).  Every ILP solution is rechecked as an exact certificate."""
import itertools, collections
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
import lib18, lib421

def cand_rows(st):
    cr = set(st.crossing); rows = []; seen = set()
    for W, order in st.cells:
        for q4 in itertools.combinations(range(len(order)), 4):
            mem = [order[i] for i in q4]
            for sg in (1, -1):
                a = {mem[0]: sg, mem[1]: -sg, mem[2]: sg, mem[3]: -sg}
                if any(a[j] != st.iota[j] for j in mem if j in cr): continue
                key = tuple(sorted(a.items()))
                if key in seen: continue
                seen.add(key); rows.append(a)
    return rows

def gen_saving(st, integer=True, time_limit=60):
    rows = cand_rows(st); cr = set(st.crossing)
    if not rows: return 0, [], rows
    c = np.array([sum(1 for j in a if j in cr) - 2 for a in rows], float)
    cri = {p: t for t, p in enumerate(st.crossing)}; nci = {}
    I = []; J = []; V = []; I2 = []; J2 = []; V2 = []
    for r, a in enumerate(rows):
        for j, v in a.items():
            if j in cr: I.append(cri[j]); J.append(r); V.append(1.0)
            else: I2.append(nci.setdefault(j, len(nci))); J2.append(r); V2.append(float(v))
    cons = [LinearConstraint(coo_matrix((V, (I, J)), shape=(len(cri), len(rows))).tocsr(), 0, 1)]
    if nci: cons.append(LinearConstraint(coo_matrix((V2, (I2, J2)), shape=(len(nci), len(rows))).tocsr(), 0, 0))
    res = milp(-c, constraints=cons, integrality=np.ones(len(rows)) if integer else np.zeros(len(rows)), bounds=Bounds(0, 1), options=dict(time_limit=time_limit))
    if res.x is None: return None, [], rows
    if not integer: return -res.fun, res.x, rows
    ch = [rows[t] for t in range(len(rows)) if res.x[t] > 0.5]
    sav = sum(sum(1 for j in a if j in cr) - 2 for a in ch)
    assert lib421.exact_bound(st, ch) == st.U - sav, (lib421.exact_bound(st, ch), st.U, sav)     # exact certificate
    return sav, ch, rows

def comp_types(st, ch):
    """connected components of the chosen rows (linked through shared non-crossing sets): tuple of sorted c-values per component."""
    cr = set(st.crossing); par = list(range(len(ch)))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    owner = {}
    for r, a in enumerate(ch):
        for j in a:
            if j not in cr:
                if j in owner: par[f(r)] = f(owner[j])
                else: owner[j] = r
    comp = collections.defaultdict(list)
    for r, a in enumerate(ch): comp[f(r)].append(sum(1 for j in a if j in cr))
    return sorted(tuple(sorted(v, reverse=True)) for v in comp.values())

def gen_job(a):
    tag, N, s = a
    st = lib18.Struct(N, lib18.chi_from_string(N, s)); sav, ch, rows = gen_saving(st)
    fr, _, _ = gen_saving(st, integer=False)
    return dict(tag=tag, N=N, U=st.U, B=lib421.B(st.n), S_int=sav, S_frac=float(fr) if fr is not None else None, nrows=len(rows), comps=[list(c) for c in comp_types(st, ch)] if sav else [])
