"""P413 core: lines copied VERBATIM from p410/edge410.py (from 'def det3' up to 'def run('), by p413 setup cell."""
import os, itertools, random
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def to_fr(x): return Fr(x) if isinstance(x, str) else Fr(float(x))

def structure(G):
    N = len(G); pos = {}
    for S in itertools.combinations(range(N), 4):
        a, b, c, d = (G[x] for x in S)
        dep = (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))
        assert all(x != 0 for x in dep), 'non-generic 4-set %s' % (S,)
        if all(x > 0 for x in dep) or all(x < 0 for x in dep):
            sg = 1 if dep[0] > 0 else -1; pos[S] = tuple(sg * x for x in dep)     # alpha_S > 0
    H = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            S = (i - 1, i, j - 1, j)
            if S in pos:
                a, b, c, d = (G[x] for x in S); H[S] = -(1 if det3(b, c, d) > 0 else -1)   # iota = -sigma
    cycles = []
    for T in itertools.combinations(range(N), 6):
        subs = [S for S in itertools.combinations(T, 4) if S in pos]
        if not subs: continue
        edges = {S: tuple(sorted(set(T) - set(S))) for S in subs}
        adj = {}
        for S, e in edges.items():
            for v in e: adj.setdefault(v, []).append(S)
        assert all(len(x) == 2 for x in adj.values()), 'not 2-regular at T = %s' % (T,)
        order = [subs[0]]; cur = edges[subs[0]][1]; used = {subs[0]}
        while len(order) < len(subs):
            nx = [S for S in adj[cur] if S not in used]; assert nx, 'more than one cycle at T = %s' % (T,)
            S = nx[0]; used.add(S); order.append(S); e = edges[S]; cur = e[0] if e[1] == cur else e[1]
        assert cur == edges[subs[0]][0], 'not closed'
        cycles.append(order)
    return pos, H, cycles

def realised_ok(G, pos, cycles, ntest, rng):
    """control c1: random generic heights -> eta_S = sign(alpha_S . h_S); every cycle has <= 2 sign changes"""
    bad = 0
    for _ in range(ntest):
        h = [Fr(rng.randint(-10 ** 6, 10 ** 6), 10 ** 6) for _ in range(len(G))]
        eta = {}
        for S, al in pos.items():
            v = sum(c * h[l] for c, l in zip(al, S)); assert v != 0; eta[S] = 1 if v > 0 else -1
        for cyc in cycles:
            ch = sum(eta[cyc[t]] != eta[cyc[(t + 1) % len(cyc)]] for t in range(len(cyc)))
            if ch > 2: bad += 1; break
    return bad

TLIM = float(os.environ.get('EDGE_TLIM', '600'))
def phi_edge(pos, H, cycles, tlim=None):
    tlim = TLIM if tlim is None else tlim
    Ss = list(pos); ix = {S: n for n, S in enumerate(Ss)}; nS = len(Ss)
    if nS == 0: return 0, 0, None          # no positive 4-set: no variable, Phi_edge = 0 (fix 11:33)
    cyc = [c for c in cycles if len(c) >= 4]
    nC = sum(len(c) for c in cyc); nv = nS + nC
    A = lil_matrix((2 * nC + len(cyc), nv)); lo = []; hi = []; r = 0; off = nS
    for c in cyc:
        m = len(c)
        for t in range(m):
            a, b = ix[c[t]], ix[c[(t + 1) % m]]
            A[r, off + t] = 1; A[r, a] = -1; A[r, b] = 1; lo.append(0); hi.append(np.inf); r += 1
            A[r, off + t] = 1; A[r, a] = 1; A[r, b] = -1; lo.append(0); hi.append(np.inf); r += 1
        for t in range(m): A[r, off + t] = 1
        lo.append(-np.inf); hi.append(2); r += 1; off += m
    cobj = np.zeros(nv)
    for S, io in H.items(): cobj[ix[S]] = -2 * io            # maximise sum io (2y - 1)
    res = milp(cobj, constraints=LinearConstraint(A.tocsr(), np.array(lo), np.array(hi)),
               integrality=np.ones(nv), bounds=Bounds(np.zeros(nv), np.ones(nv)), options=dict(time_limit=tlim, mip_rel_gap=0))
    const = sum(H.values()); db = getattr(res, 'mip_dual_bound', None)
    ub = (-db - const) if db is not None else None      # dual bound of the minimisation -> upper bound on Phi_edge
    if res.x is None: return None, res.status, ub
    val = -res.fun - const
    return int(round(val)), res.status, ub

