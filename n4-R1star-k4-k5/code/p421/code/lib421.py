
"""lib421.py -- P421 (Fable): gadgets, packings, end minors.  Cells / rows / chirotope helpers: the referee's lib18 (unchanged copy)."""
import itertools, collections, math, json
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
import lib18

def B(n): return sum((j - 1) // 2 for j in range(3, n + 1))
def need_of(U, n): return max(0, -(-(U - B(n)) // 2))

def shape(W):
    W = sorted(W); runs = []; r = 1
    for a, b in zip(W, W[1:]):
        if b == a + 1: r += 1
        else: runs.append(r); r = 1
    runs.append(r); return tuple(runs)          # run composition in path order

def arcs_of(S):
    a, b, c, d = sorted(S); return (b, d) if (b == a + 1 and d == c + 1 and c > b) else None   # crossing pair = arcs (b, d)

class G:
    """all gadgets of a Struct. gad: list of dict(type, cross (frozenset of set-indices), rows, cells, nc)."""
    def __init__(self, st):
        self.st = st; cr = set(st.crossing); self.cr = cr
        A = {}; half = collections.defaultdict(list)
        for W, order in st.cells:
            for q4 in itertools.combinations(range(len(order)), 4):
                mem = [order[i] for i in q4]
                for sg in (1, -1):
                    a = {mem[0]: sg, mem[1]: -sg, mem[2]: sg, mem[3]: -sg}
                    nc = [j for j in mem if j not in cr]
                    if len(nc) > 1: continue
                    if any(a[j] != st.iota[j] for j in mem if j in cr): continue
                    if not nc: A.setdefault(frozenset(mem), dict(type='A', cross=frozenset(mem), rows=[a], cells=[W], nc=None))
                    else: half[(nc[0], a[nc[0]])].append((a, W, frozenset(j for j in mem if j in cr)))
        Bg = {}
        for (nv, sg), L in half.items():
            if sg != 1: continue
            for a1, W1, s1 in L:
                for a2, W2, s2 in half.get((nv, -1), []):
                    if W1 != W2 and not (s1 & s2):
                        Bg.setdefault(s1 | s2, dict(type='B', cross=s1 | s2, rows=[a1, a2], cells=[W1, W2], nc=nv))
        self.gad = list(A.values()) + list(Bg.values()); self.nA = len(A); self.nB = len(Bg); self.half = half
    def is_grid(self, g):
        if g['type'] != 'A': return False
        ar = sorted(arcs_of(self.st.sets[p]) for p in g['cross'])
        (i, j) = ar[0]; return ar == [(i, j), (i, j + 1), (i + 1, j), (i + 1, j + 1)]

def exact_bound(st, rowlist, ys=None):
    resid = [Fr(x) for x in st.xvec()]; tot = Fr(0)
    for k, a in enumerate(rowlist):
        y = Fr(1) if ys is None else ys[k]; tot += 2 * y
        for j, v in a.items(): resid[j] -= y * v
    return tot + sum(abs(x) for x in resid)

def _M(st, gl):
    cr = {p: t for t, p in enumerate(st.crossing)}; I = []; J = []
    for g, gd in enumerate(gl):
        for p in gd['cross']: I.append(cr[p]); J.append(g)
    return coo_matrix((np.ones(len(I)), (I, J)), shape=(len(cr), len(gl))).tocsr()

def max_packing(st, gl, check=True):
    """exact maximum number of crossing-disjoint gadgets from gl (ILP), chosen list; packing rechecked as an exact certificate."""
    if not gl: return 0, []
    res = milp(-np.ones(len(gl)), constraints=LinearConstraint(_M(st, gl), 0, 1), integrality=np.ones(len(gl)), bounds=Bounds(0, 1))
    assert res.status == 0
    ch = [gl[t] for t in range(len(gl)) if res.x[t] > 0.5]
    assert all(not (a['cross'] & b['cross']) for a, b in itertools.combinations(ch, 2))
    if check: assert exact_bound(st, [r for g in ch for r in g['rows']]) == st.U - 2 * len(ch)
    return len(ch), ch

def frac_packing(st, gl):
    """LP relaxation of the packing: returns exact rational lower value (feasible rational x) and exact upper bound (rational dual)."""
    if not gl: return Fr(0), Fr(0)
    M = _M(st, gl); res = linprog(-np.ones(len(gl)), A_ub=M, b_ub=np.ones(M.shape[0]), bounds=[(0, 1)] * len(gl), method='highs')
    assert res.status == 0
    best = None
    for den in (1, 2, 3, 4, 6, 12, 60):
        x = [Fr(round(v * den), den) for v in res.x]; load = collections.Counter()
        for g, gd in zip(x, gl):
            for p in gd['cross']: load[p] += g
        if all(v >= 0 for v in x) and all(v <= 1 for v in load.values()):
            s = sum(x)
            if best is None or s > best: best = s
    # dual: w_p >= 0 with sum_{p in g} w_p >= 1 for all g  ->  nu* <= sum w
    w = -res.ineqlin.marginals; ub = None
    for den in (1, 2, 3, 4, 6, 12, 60):
        wq = {p: max(Fr(0), Fr(round(v * den), den)) for p, v in zip(st.crossing, w)}
        if all(sum(wq[p] for p in gd['cross']) >= 1 for gd in gl):
            s = sum(wq.values())
            if ub is None or s < ub: ub = s
    return best, ub

def min_maximal(st, gl):
    """minimum size of a maximal (non-extendable) packing: ILP."""
    if not gl: return 0
    n = len(gl); M = _M(st, gl); C = (M.T @ M).tocsr()        # conflict (incl. self)
    C.data[:] = 1.0
    res = milp(np.ones(n), constraints=[LinearConstraint(M, 0, 1), LinearConstraint(C, 1, np.inf)], integrality=np.ones(n), bounds=Bounds(0, 1))
    assert res.status == 0; return int(round(res.fun))

def minor(st, drop):
    lab = [v for v in range(st.N) if v not in drop]; idx = {v: t for t, v in enumerate(lab)}
    chi = {tuple(idx[v] for v in t): s for t, s in st.chi.items() if all(v in idx for v in t)}
    return lib18.Struct(len(lab), chi)

def nu_of(st): 
    g = G(st); return max_packing(st, g.gad)[0]

def analyse(N, s):
    """one chirotope string -> dict of everything T0-T3 need."""
    st = lib18.Struct(N, lib18.chi_from_string(N, s)); n = st.n; g = G(st); need = need_of(st.U, n)
    nu, ch = max_packing(st, g.gad)
    grid = [x for x in g.gad if g.is_grid(x)]; Aonly = [x for x in g.gad if x['type'] == 'A']
    out = dict(U=st.U, need=need, nu=nu, nA=g.nA, nB=g.nB, ngrid=len(grid), nu_grid=max_packing(st, grid)[0], nu_A=max_packing(st, Aonly)[0],
               minmax=min_maximal(st, g.gad))
    lo, ub = frac_packing(st, g.gad); out['nustar'] = (str(lo), str(ub))
    # end minors
    for tag, drop in (('e0', (0,)), ('en', (n,)), ('e01', (0, 1)), ('enn', (n - 1, n))):
        a = sum(1 for p in st.crossing if set(st.sets[p]) & set(drop)); out['a_' + tag] = a; out['nu_' + tag] = nu_of(minor(st, drop))
    # Lemma G check: every full 2x2 block
    T = {arcs_of(st.sets[p]): p for p in st.crossing}; bad = 0; blocks = 0
    gridsets = {x['cross'] for x in grid}; cellmap = {W: order for W, order in st.cells}
    for (i, j) in T:
        if all(k in T for k in ((i + 1, j), (i, j + 1), (i + 1, j + 1))) and j >= i + 3:
            blocks += 1; S4 = frozenset(T[k] for k in ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)))
            W = (i - 1, i, i + 1, j - 1, j, j + 1)
            if S4 not in gridsets or W not in cellmap or len(cellmap[W]) != 4: bad += 1
    out['blocks'] = blocks; out['gbad'] = bad
    # census
    cen = collections.Counter()
    for x in g.gad:
        if x['type'] == 'A': cen[('A', shape(x['cells'][0]), 'grid' if g.is_grid(x) else 'other', len(cellmap[x['cells'][0]]))] += 1
        else: cen[('B',) + tuple(sorted((shape(x['cells'][0]), shape(x['cells'][1]))))] += 1
    out['cen'] = dict(cen)
    return out

def analyse8(s): return analyse(8, s)
def analyseN(a): return analyse(a[0], a[1])
