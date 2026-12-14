"""P415 (prereg 2026-12-12 15:22 PT): independent spot check of P412's Phi_H and Phi_G.  Own code; cycles from p413/edgecore.structure.
usage: python p415/h415.py TAG MODE   (cwd work/)   MODE = game | samples | thmC | grid"""
import sys, os, json, math, time, itertools, glob
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'p413'))
from edgecore import structure, det3
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
TAG, MODE = sys.argv[1], sys.argv[2]
LOGF = open('p415/out/h415_%s.log' % TAG, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOGF.write(s + '\n'); LOGF.flush()
log('# command: python p415/h415.py ' + ' '.join(sys.argv[1:]) + '   (cwd work/)   GRID_SEPARATE=%s' % os.environ.get('GRID_SEPARATE', '0'))
def fx(z): return Fr(float.fromhex(z)) if isinstance(z, str) and 'x' in z else Fr(z) if isinstance(z, (str, int)) else Fr(float(z))
def ij(S): return (S[1], S[3])
def cells(G, grid_only=False):
    pos, H, cycles = structure(G); out = set()
    for cyc in cycles:
        sub = [S for S in cyc if S in H]
        if len(sub) < 4: continue
        if grid_only:
            P = {ij(S) for S in sub}; i = min(p[0] for p in P); j = min(p[1] for p in P)
            if not (len(sub) == 4 and P == {(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)}): continue
            if os.environ.get('GRID_SEPARATE') == '1' and j < i + 4: continue   # P415 note: two SEPARATE runs of three (P412 4.2); j = i+3 is a run of six
        # canonical form of a cyclic sequence (rotation/reflection) so duplicates collapse
        out.add(min(tuple(sub[t:] + sub[:t]) for t in range(len(sub))))
    return H, sorted(out)
def solve(H, cl):
    Hs = sorted(H); ix = {S: n for n, S in enumerate(Hs)}; nH = len(Hs)
    if nH == 0: return 0, 0
    nC = sum(len(c) for c in cl); nv = nH + nC
    A = lil_matrix((2 * nC + len(cl), nv)); lo = []; hi = []; r = 0; off = nH
    for c in cl:
        m = len(c)
        for t in range(m):
            a, b = ix[c[t]], ix[c[(t + 1) % m]]
            A[r, off + t] = 1; A[r, a] = -1; A[r, b] = 1; lo.append(0); hi.append(np.inf); r += 1
            A[r, off + t] = 1; A[r, a] = 1; A[r, b] = -1; lo.append(0); hi.append(np.inf); r += 1
        for t in range(m): A[r, off + t] = 1
        lo.append(-np.inf); hi.append(2); r += 1; off += m
    c = np.zeros(nv)
    for S, io in H.items(): c[ix[S]] = -2 * io
    cons = [LinearConstraint(A.tocsr(), np.array(lo), np.array(hi))] if cl else []
    res = milp(c, constraints=cons, integrality=np.ones(nv), bounds=Bounds(0, 1), options=dict(time_limit=600, mip_rel_gap=0))
    val = int(round(-res.fun - sum(H.values())))
    eta = {S: (1 if res.x[ix[S]] > 0.5 else -1) for S in Hs}                    # integer recheck of the optimum
    for cyc in cl:
        e = [eta[S] for S in cyc]; assert sum(e[t] != e[(t + 1) % len(e)] for t in range(len(e))) <= 2, 'recheck failed'
    assert val == sum(H[S] * eta[S] for S in Hs)
    return val, res.status
def one(G, name, extra=''):
    t0 = time.time(); k = (len(G) - 2) // 2
    H, cl = cells(G); v, st = solve(H, cl)
    log('%s: k %d U %d | cells(>=4 crossing) %d | Phi_H %d (status %d) | k^2 %d | Phi_H - k^2 %+d %s | %.1f s' % (name, k, len(H), len(cl), v, st, k * k, v - k * k, extra, time.time() - t0))
    return dict(name=name, k=k, U=len(H), phi_H=v, status=int(st))
def thmC(k):
    V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
    M = C[0]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    Gf = C[1:] @ B.T; Gf /= np.linalg.norm(Gf, axis=1)[:, None]; return [tuple(Fr(float(z)) for z in r) for r in Gf]
out = []
GAME = [('K6', 'p406/ref15/referee-batch15-2026-12-12/inputs/kill398_k6.json', None)] + [(n, 'p406/ref15/referee-batch15-2026-12-12/inputs/%s.json' % f, None) for n, f in
        (('game2_k7', 'g2cert_k7'), ('game2_k8', 'g2cert_k8'), ('game3_k9', 'g3cert_k9'), ('K9c0', 'g1cert_K9c0'), ('s911', 'g1cert_s911'),
         ('s912', 'g1cert_s912'), ('s913', 'g1cert_s913'), ('s914', 'g1cert_s914'))]
def loadg(fn):
    d = json.load(open(fn))
    if 'certs' in d: d = d['certs'][0]
    return [tuple(fx(x) for x in p) for p in d['g']]
if MODE == 'game':
    for n, fn, _ in GAME: out.append(one(loadg(fn), n))
elif MODE == 'thmC':
    for k in range(3, 8): out.append(one(thmC(k), 'ThmC_k%d' % k))
elif MODE == 'samples':
    for src, ks in (('p407', (4, 5)), ('p408', (4, 5, 6))):
        for k in ks:
            S = json.load(open('%s/out/samples%s_k%d.json' % (src, src[1:], k)))
            for n, s in enumerate(S):
                G = [tuple(fx(z) for z in row) for row in s['g']]
                try: out.append(dict(one(G, '%s_k%d_#%d' % (src, k, n)), src=src, cls=s['cls']))
                except AssertionError as e: log('%s_k%d_#%d: skipped (%s)' % (src, k, n, e))
    over = [r for r in out if r['phi_H'] > r['k'] ** 2]; eq = [r for r in out if r['phi_H'] == r['k'] ** 2]
    log('SUMMARY samples: %d paths; Phi_H > k^2 on %d %s; Phi_H = k^2 on %d (by source: %s)'
        % (len(out), len(over), [r['name'] for r in over], len(eq), {s: sum(r['src'] == s for r in eq) for s in ('p407', 'p408')}))
elif MODE == 'grid':
    for name, src, k, n in (('P408 k4 #67', 'p408', 4, 67), ('P408 k4 #86', 'p408', 4, 86), ('P407 k4 #111', 'p407', 4, 111)):
        s = json.load(open('%s/out/samples%s_k%d.json' % (src, src[1:], k)))[n]; G = [tuple(fx(z) for z in row) for row in s['g']]
        H, cl = cells(G, True); v, st = solve(H, cl)
        log('%s: Phi_G %d (grid cells %d, status %d) | k^2 16' % (name, v, len(cl), st)); out.append(dict(name=name, phi_G=v))
    for n, fn, _ in GAME:
        G = loadg(fn); k = (len(G) - 2) // 2; H, cl = cells(G, True); v, st = solve(H, cl)
        log('%s: Phi_G %d (grid cells %d, status %d) | k^2 %d' % (n, v, len(cl), st, k * k)); out.append(dict(name=n, phi_G=v))
json.dump(out, open('p415/out/h415_%s.json' % TAG, 'w'), indent=0)
