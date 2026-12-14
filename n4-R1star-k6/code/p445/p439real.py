# WARNING (2026-12-14): real_check below has a bug (batch-25 E1, thirty-fifth addendum §5): it discards an exact
# realisable(...) == "yes" whenever the float LP rounding fails, so it can never report real heights at |G| ~ 1e4. DO NOT USE IT.
# Only crv() and parse_hex_g() are imported by p445real.py. The corrected check is p445real.real_check2.

import json, numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from fractions import Fraction as Fr
from p439lib import *
from realise17 import realisable

def parse_hex_g(path):
    L = open(path).read().splitlines()
    for i, l in enumerate(L):
        if 'g (hex floats)' in l:
            g = json.loads(L[i + 1]); return [tuple(Fr(float.fromhex(z)) for z in r) for r in g]
    raise ValueError(path)

def crv(G, S):
    a, b, c, d = S
    return [det3(G[b], G[c], G[d]), -det3(G[a], G[c], G[d]), det3(G[a], G[b], G[d]), -det3(G[a], G[b], G[c])]

def heights_lp(G, signs):
    N = len(G); A = []; b = []
    for S, s in signs.items():
        row = np.zeros(N)
        for x, i in zip(crv(G, S), S): row[i] += float(-s * x)
        A.append(-row); b.append(-1.0)
    r = linprog(np.zeros(N), A_ub=np.array(A), b_ub=np.array(b), bounds=[(None, None)] * N, method='highs')
    if r.status != 0: return None
    h = [Fr(x).limit_denominator(10 ** 8) for x in r.x]
    ok = all((1 if -sum(c * h[i] for c, i in zip(crv(G, S), S)) > 0 else -1) == sg for S, sg in signs.items())
    return h if ok else None

def real_check(G, inst, used, cap=20000):
    """enumerate all lifting models of inst projected on 'used'; for each, exact height test on G.
    returns (n_patterns, complete, heights or None, certs) ; certs = list of Gordan certificate sizes for infeasible patterns"""
    chi = inst.chi; n = 0; certs = []
    with Solver(name='cadical153', bootstrap_with=inst.cl) as s:
        while s.solve():
            val = inst.values(s.get_model()); n += 1
            signs = {S: val[S] for S in used}
            h = heights_lp(G, signs)
            if h is not None: return n, False, (signs, h), certs
            pat = {S: -chi[(S[1], S[2], S[3])] * signs[S] for S in used}
            st, w = realisable(G, pat)
            certs.append(len(w) if st == 'no' else st)
            s.add_clause([-inst.lit(S, signs[S]) for S in used])
            if n >= cap: return n, False, None, certs
    return n, True, None, certs
