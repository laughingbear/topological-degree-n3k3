"""Phi_face: max of sum iota*eta over all 2-colourings eta of the facets of the Gale polytope P such that around every edge of P
(the facets containing the edge form a cycle) the colour changes at most twice -- a necessary condition for a hyperplane cut
(restriction of the cut to the 2-face of the dual polytope Q).  Vectorised over all 2^f patterns."""
import numpy as np, itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from galelib import F_of
def edge_cycles(fac):
    Fs = list(fac); idx = {F: t for t, F in enumerate(Fs)}; cyc = []
    verts = sorted(set(v for F in Fs for v in F))
    for e in itertools.combinations(verts, 2):
        around = [F for F in Fs if e[0] in F and e[1] in F]
        if len(around) < 3: continue
        # order cyclically: consecutive share 3 vertices
        order = [around[0]]; rest = set(around[1:])
        while rest:
            nxt = [B for B in rest if len(set(B) & set(order[-1])) == 3]
            assert nxt, 'edge link not a cycle?'
            order.append(nxt[0]); rest.remove(nxt[0])
        assert len(set(order[0]) & set(order[-1])) == 3
        cyc.append([idx[F] for F in order])
    return Fs, cyc
def phi_face(r, N, also_conn=None):
    Fs, cyc = edge_cycles(r['fac']); f = len(Fs); idx = {F: t for t, F in enumerate(Fs)}
    w = np.zeros(f)
    for (i, j) in r['cross']: w[idx[F_of(i, j, N)]] = r['iota'][(i, j)]
    pats = np.arange(1 << f, dtype=np.int64)
    bits = ((pats[:, None] >> np.arange(f)) & 1).astype(np.int8)        # (2^f, f)
    ok = np.ones(len(pats), bool)
    for c in cyc:
        b = bits[:, c]; ch = (b != np.roll(b, -1, axis=1)).sum(axis=1); ok &= ch <= 2
    score = (2 * bits - 1) @ w
    best = score[ok].max(); return int(best), int(ok.sum()), f, len(cyc)
