"""P412 helpers copied VERBATIM from p412/del412.py (cn, Hof, lin, solve, verify, frG, thmC) for the post-hoc drivers."""
import sys, os, json, time, math, random, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p413"))
from edgecore import det3, structure
def cn(n): return (n - 1) // 2            # ceil((n-2)/2)
def Hof(G, vs, pos):
    """crossing pairs of the path through the labels vs (increasing): dict S -> iota"""
    H = {}
    for i in range(1, len(vs)):
        for j in range(i + 2, len(vs)):
            S = (vs[i - 1], vs[i], vs[j - 1], vs[j])
            if S in pos: H[S] = -(1 if det3(G[S[1]], G[S[2]], G[S[3]]) > 0 else -1)
    return H
def lin(H, Hm):
    """D = X(H) - X(Hm) as dict S -> coefficient of eta_S"""
    c = dict(H)
    for S, io in Hm.items(): c[S] = c.get(S, 0) - io
    return {S: v for S, v in c.items() if v != 0}

def solve(pos, cycles, Ds, tlim=120):
    """max over edge-rule eta of min over the linear forms Ds (dict S -> coeff of eta).  Returns (value, eta dict, status)"""
    Ss = list(pos); ix = {S: q for q, S in enumerate(Ss)}; nS = len(Ss)
    cyc = [c for c in cycles if len(c) >= 4]; nC = sum(len(c) for c in cyc); nv = nS + nC + 1; T = nv - 1
    A = lil_matrix((2 * nC + len(cyc) + len(Ds), nv)); lo = []; hi = []; r = 0; off = nS
    for c in cyc:
        m = len(c)
        for t in range(m):
            a, b = ix[c[t]], ix[c[(t + 1) % m]]
            A[r, off + t] = 1; A[r, a] = -1; A[r, b] = 1; lo.append(0); hi.append(np.inf); r += 1
            A[r, off + t] = 1; A[r, a] = 1; A[r, b] = -1; lo.append(0); hi.append(np.inf); r += 1
        for t in range(m): A[r, off + t] = 1
        lo.append(-np.inf); hi.append(2); r += 1; off += m
    for D in Ds:                       # t <= sum c_S (2 y_S - 1)   <=>   t - 2 sum c_S y_S <= - sum c_S
        A[r, T] = 1
        for S, v in D.items(): A[r, ix[S]] = -2 * v
        lo.append(-np.inf); hi.append(-sum(D.values())); r += 1
    cobj = np.zeros(nv); cobj[T] = -1
    integ = np.ones(nv); integ[T] = 0
    lb = np.zeros(nv); ub = np.ones(nv); lb[T] = -1000; ub[T] = 1000
    res = milp(cobj, constraints=LinearConstraint(A.tocsr(), np.array(lo), np.array(hi)), integrality=integ, bounds=Bounds(lb, ub),
               options=dict(time_limit=tlim, mip_rel_gap=0))
    if res.x is None: return None, None, res.status
    eta = {S: (1 if res.x[ix[S]] > 0.5 else -1) for S in Ss}
    return -res.fun, eta, res.status

def verify(cycles, Ds, eta):
    """integer check: edge rule on every cycle; returns (ok, [D_l values])"""
    ok = all(sum(eta[c[t]] != eta[c[(t + 1) % len(c)]] for t in range(len(c))) <= 2 for c in cycles)
    return ok, [sum(v * eta[S] for S, v in D.items()) for D in Ds]

def frG(g): return [tuple(Fr(float.fromhex(z)) if isinstance(z, str) and 'x' in z else (Fr(z) if isinstance(z, str) else Fr(float(z))) for z in row) for row in g]
def thmC(k):
    V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
    M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    P = C[[1 + l for l in range(V - 1)]]; Gf = P @ B.T; Gf /= np.linalg.norm(Gf, axis=1)[:, None]
    return [tuple(Fr(float(z)) for z in r) for r in Gf]

