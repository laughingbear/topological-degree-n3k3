"""P409 two-vertex peels (added 2026-12-12 after the one-vertex peel failed; see prereg P409 NOTE).  For each path: exact Phi of
gamma, gamma[1:-1] (both ends dropped), gamma[:-2], gamma[2:], and the inequalities
  (P2both)  Phi(gamma) <= Phi(gamma[1:-1]) + B(n) - B(n-2);   (P2end) with gamma[:-2];   (P2start) with gamma[2:].
usage: python p409/peel409b.py SOURCE TAG MAXIT      (cwd math-lab/)   SOURCE as in peel409.py, or 'json:FILE' = a peel409 output (reuses g)."""
import sys, os, json, time, math
H = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(H)
sys.path.insert(0, os.path.join(ROOT, 'referee-batch15', 'referee-batch15-2026-12-12', 'code'))
sys.argv_saved = list(sys.argv)
from lib15 import *
import numpy as np
SRC, TAG, MAXIT = sys.argv[1], sys.argv[2], int(sys.argv[3])
SH, NS = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
SUF = os.environ.get('PEEL_SUFFIX', '')
log = logger(os.path.join(H, 'out', 'peel409b_%s%s.log' % (TAG, SUF)))
log('# command: python p409/peel409b.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
def B_of(n): return sum((m + 1) // 2 for m in range(1, n - 1))
if SRC.startswith('json:'):
    S = [dict(k=None, cls=r['cls'], par=r['par'], g=r['g'], idx=r['idx']) for r in json.load(open(SRC[5:])) if 'g' in r]
    conv = lambda z: Fr(z)
elif SRC.startswith('rand:'):
    _, N_, CNT, SEED = SRC.split(':'); N_, CNT, SEED = int(N_), int(CNT), int(SEED); rng = np.random.default_rng(SEED); S = []
    while len(S) < CNT:
        g = rng.normal(size=(N_, 3)); g = g / np.linalg.norm(g, axis=1, keepdims=True)
        S.append(dict(cls='rand', par=dict(seed=SEED, idx=len(S)), g=[[float(z).hex() for z in r] for r in g]))
    conv = lambda z: Fr(float.fromhex(z))
else:
    S = json.load(open(SRC)); conv = lambda z: Fr(float.fromhex(z))
def exact(G):
    chirotope(G); F = Flip(G)
    if F.U == 0: return 0, True, F
    X0, h0, st = F.milp_lower(tlimit=30); r = F.exact_phi(maxit=MAXIT, seed_h=h0)
    if not r.get('exact'): return None, False, F
    fmax = (F.U - (r['phi'] + 2)) // 2
    ok, nodes = F.verify_cuts_exact(F.certlist, fmax) if fmax >= 0 else (True, 0)
    x4, _ = check_4d(G, r['h']); assert x4 == r['phi']
    return r['phi'], bool(ok), F
res = []
for idx, s in enumerate(S):
    if idx % NS != SH: continue
    t0 = time.time(); G = [tuple(conv(z) for z in r) for r in s['g']]; N = len(G); n = N - 1; d2 = B_of(n) - B_of(n - 2)
    try:
        ph, ex, F = exact(G); pb, exb, Fb = exact(G[1:-1]); pe, exe, Fe = exact(G[:-2]); ps, exs, Fs = exact(G[2:])
    except (ValueError, AssertionError) as e:
        log('#%d skipped (%s)' % (idx, e)); continue
    if None in (ph, pb, pe, ps): log('#%d UNSOLVED' % idx); continue
    row = dict(idx=s.get('idx', idx), cls=s['cls'], N=N, n=n, U=F.U, phi=ph, d2=d2, Ub=Fb.U, phib=pb, Ue=Fe.U, phie=pe, Us=Fs.U, phis=ps,
               P2both=ph <= pb + d2, P2end=ph <= pe + d2, P2start=ph <= ps + d2, allexact=all((ex, exb, exe, exs)))
    res.append(row)
    log('#%d %s N %d: U %d Phi %d | both-ends U %d Phi %d | last-two U %d Phi %d | first-two U %d Phi %d | d2 %d | P2both %s P2end %s P2start %s | %.1f s'
        % (row['idx'], s['cls'], N, F.U, ph, Fb.U, pb, Fe.U, pe, Fs.U, ps, d2, row['P2both'], row['P2end'], row['P2start'], time.time() - t0))
    json.dump(res, open(os.path.join(H, 'out', 'peel409b_%s%s.json' % (TAG, SUF)), 'w'))
log('summary %s: %d paths; P2both fails %d, P2end fails %d, P2start fails %d, all three fail %d'
    % (TAG, len(res), sum(not r['P2both'] for r in res), sum(not r['P2end'] for r in res), sum(not r['P2start'] for r in res),
       sum(not (r['P2both'] or r['P2end'] or r['P2start']) for r in res)))
log('done')
