"""Locate each off-mutation Phi change by bisection; at the change point report: min |3x3 det| (primal genericity), and the smallest
singular value over all (N-3)-subsets of the crossing forms restricted to the quotient h-space (arrangement degeneracy)."""
import sys, os, json, glob, itertools, numpy as np
from scipy.linalg import null_space
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from mutlib import table, phi_lp, chirotope
pat = sys.argv[1]
def forms_q(g):
    N = len(g); T = table(g); L = np.zeros((len(T), N))
    for r, (_, S, al, _) in enumerate(T): L[r, list(S)] = al / np.linalg.norm(al)
    K = null_space(np.asarray(g).T)            # N x (N-3): complement of shear directions
    return L @ K, [t[0] for t in T]
for f in glob.glob(os.path.join(H, 'out', pat)):
    for s in json.load(open(f)):
        if not s['off_mut']: continue
        gA, gB = np.array(s['gA']), np.array(s['gB'])
        for iv in s['intervals']:
            if len(set(iv['phi'])) == 1: continue
            fr = (0.2, 0.5, 0.8); ts = [iv['lo'] + x * (iv['hi'] - iv['lo']) for x in fr]
            k = next(q for q in range(2) if iv['phi'][q] != iv['phi'][q + 1]); a, b = ts[k], ts[k + 1]
            pa = phi_lp((1 - a) * gA + a * gB)
            for _ in range(45):
                m = (a + b) / 2; pm = phi_lp((1 - m) * gA + m * gB)
                if pm == pa: a = m
                else: b = m
            g = (1 - a) * gA + a * gB; g = g / np.linalg.norm(g, axis=1)[:, None]
            Q, prs = forms_q(g); d = Q.shape[1]
            sv = min((np.linalg.svd(Q[list(c)], compute_uv=False)[-1], c) for c in itertools.combinations(range(len(Q)), d))
            md = min(abs(np.linalg.det(g[list(t)])) for t in itertools.combinations(range(len(g)), 3))
            print(os.path.basename(f), 'interval', round(iv['lo'], 6), round(iv['hi'], 6), 'width', iv['hi'] - iv['lo'], 'Phi', iv['phi'],
                  '| change at t =', round(a, 12), 'min|det3| =', '%.2e' % md, 'min sing.value of', d, 'forms =', '%.2e' % sv[0],
                  'pairs', [prs[c] for c in sv[1]], flush=True)
