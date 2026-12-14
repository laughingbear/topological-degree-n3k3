"""P420 lib (own code, written from scratch): chirotope (P417/P419 hex mask: triple a<b<c at bit C(c,3)+C(b,2)+a, bit 1 = chi -1)
-> positive 4-sets, iota, crossing pairs (path order 0..N-1), cells (cycle by 'share 3 labels'), Lemma-1 rows, LP with exact Lemma-2
certificate, and the maximum crossing-disjoint gadget packing (exact ILP, verified as a certificate)."""
import itertools, math
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix, lil_matrix
def C2(b): return b * (b - 1) // 2
def C3(c): return c * (c - 1) * (c - 2) // 6
def Bn(n): return sum((j - 1) // 2 for j in range(3, n + 1))
class Chi:
    def __init__(self, N, mask): self.N = N; self.m = mask
    def s(self, a, b, c):                    # sorted a < b < c
        return -1 if (self.m >> (C3(c) + C2(b) + a)) & 1 else 1
def structure(ch):
    N = ch.N; pos = {}
    for S in itertools.combinations(range(N), 4):
        a, b, c, d = S
        v = (ch.s(b, c, d), -ch.s(a, c, d), ch.s(a, b, d), -ch.s(a, b, c))
        if v[0] == v[1] == v[2] == v[3]: pos[S] = v[0]          # sigma
    H = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            S = (i - 1, i, j - 1, j)
            if S in pos: H[S] = -pos[S]                            # iota = -sigma
    cells = []
    for T in itertools.combinations(range(N), 6):
        subs = [S for S in itertools.combinations(T, 4) if S in pos]
        if len(subs) < 3: continue
        comp = {S: frozenset(T) - frozenset(S) for S in subs}
        nb = {S: [R for R in subs if R != S and len(comp[S] & comp[R]) == 1] for S in subs}
        assert all(len(v) == 2 for v in nb.values()), ('not 2-regular', T)
        order = [subs[0], nb[subs[0]][0]]
        while len(order) < len(subs):
            a, b = order[-2], order[-1]; nx = [R for R in nb[b] if R != a]; order.append(nx[0])
        assert nb[order[-1]][0] == order[0] or nb[order[-1]][1] == order[0], ('not one cycle', T)
        cells.append((T, order))
    return pos, H, cells
def rows_of(cells):
    R = []                                   # (cell index, (members), base coefficients) ; both signs are rows
    for ci, (T, c) in enumerate(cells):
        L = len(c)
        if L < 4: continue
        for p, q, r, s in itertools.combinations(range(L), 4): R.append((ci, (c[p], c[q], c[r], c[s])))
    return R
BASE = (1, -1, 1, -1)
def lp_bound(N, pos, H, cells, R):
    U = len(H)
    if not R: return Fr(U), float(U)
    keys = sorted(pos); ix = {S: i for i, S in enumerate(keys)}
    rr, cc, vv = [], [], []
    for r, (ci, m) in enumerate(R):
        for sg in (1, -1):
            for S, w in zip(m, BASE): rr.append(2 * r + (0 if sg > 0 else 1)); cc.append(ix[S]); vv.append(sg * w)
    A = csr_matrix((vv, (rr, cc)), shape=(2 * len(R), len(keys)))
    c = np.zeros(len(keys))
    for S, io in H.items(): c[ix[S]] = io
    res = linprog(-c, A_ub=A, b_ub=2 * np.ones(A.shape[0]), bounds=[(-1, 1)] * len(keys), method='highs')
    assert res.status == 0
    y = [max(Fr(-float(v)).limit_denominator(2000), Fr(0)) for v in res.ineqlin.marginals]
    resid = {S: Fr(io) for S, io in H.items()}
    for k, yk in enumerate(y):
        if yk:
            r, sg = divmod(k, 2); sg = 1 if sg == 0 else -1
            for S, w in zip(R[r][1], BASE): resid[S] = resid.get(S, Fr(0)) - yk * sg * w
    return 2 * sum(y) + sum(abs(v) for v in resid.values()), -res.fun
def gadgets(H, cells, R):
    A, halves = [], {}
    for ci, m in R:
        cr = [S in H for S in m]
        if all(cr):
            if all(H[m[t]] == BASE[t] * H[m[0]] for t in range(4)): A.append((frozenset(m), [(ci, m, H[m[0]])]))   # row sign = iota(m0)
        elif sum(cr) == 3:
            t0 = cr.index(False); sgs = {H[m[t]] * BASE[t] for t in range(4) if cr[t]}
            if len(sgs) == 1:
                sg = sgs.pop(); n = m[t0]; coef = sg * BASE[t0]
                halves.setdefault(n, []).append((ci, m, sg, coef, frozenset(m[t] for t in range(4) if cr[t])))
    B = []
    for n, hs in halves.items():
        for h1 in hs:
            if h1[3] != 1: continue
            for h2 in hs:
                if h2[3] != -1 or h2[0] == h1[0] or (h1[4] & h2[4]): continue
                B.append((h1[4] | h2[4], [(h1[0], h1[1], h1[2]), (h2[0], h2[1], h2[2])]))
    return A + B
def packing(H, cells, R):
    G = gadgets(H, cells, R)
    if not G: return 0, [], 0
    Hs = sorted(H); hx = {S: i for i, S in enumerate(Hs)}
    M = lil_matrix((len(Hs), len(G)))
    for g, (cs, rws) in enumerate(G):
        for S in cs: M[hx[S], g] = 1
    res = milp(-np.ones(len(G)), constraints=LinearConstraint(M.tocsr(), -np.inf, 1), integrality=np.ones(len(G)), bounds=Bounds(0, 1))
    assert res.status == 0
    chosen = [G[g] for g in range(len(G)) if res.x[g] > 0.5]
    # verify as an exact Lemma-2 certificate: y = 1 on the chosen rows
    resid = {S: Fr(io) for S, io in H.items()}; nrows = 0
    for cs, rws in chosen:
        for ci, m, sg in rws:
            nrows += 1
            for S, w in zip(m, BASE): resid[S] = resid.get(S, Fr(0)) - sg * w
    cert = 2 * nrows + sum(abs(v) for v in resid.values())
    nu = len(chosen); assert cert == len(H) - 2 * nu, (cert, len(H), nu)
    used = [set(cs) for cs, _ in chosen]
    assert all(not (used[a] & used[b]) for a in range(nu) for b in range(a + 1, nu))
    return nu, chosen, len(G)
def analyse(N, mask, do_lp=True, do_pack=True):
    ch = Chi(N, mask); pos, H, cells = structure(ch); R = rows_of(cells); U = len(H); B = Bn(N - 1)
    out = dict(U=U, P=len(pos), ncells=len(cells))
    if do_lp:
        b, f = (Fr(U), float(U)) if U <= B else lp_bound(N, pos, H, cells, R); out['lp'] = b; out['lpf'] = f
    if do_pack:
        nu, ch_, ng = packing(H, cells, R); out['nu'] = nu; out['need'] = max(0, -(-(U - B) // 2)); out['ngad'] = ng; out['packbound'] = U - 2 * nu
    return out
