"""P409 peeling test (prereg 2026-12-12 11:28 PT).  For each path gamma: exact Phi(gamma), Phi(gamma^-) (drop last vertex),
Phi(^-gamma) (drop first vertex) via lib15 (batch-15 referee library), and the per-h decomposition at the maximising heights h*.
usage: python p409/peel409.py SOURCE TAG MAXIT [SHARD NSHARDS]      (cwd math-lab/)
SOURCE: a samples json (list of {'k','cls','par','g'(hex floats)}), or 'thmC:K', or 'rand:N:COUNT:SEED'."""
import sys, os, json, time, math, itertools
H = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(H)
sys.path.insert(0, os.path.join(ROOT, 'referee-batch15', 'referee-batch15-2026-12-12', 'code'))
from lib15 import *
import numpy as np
SRC, TAG, MAXIT = sys.argv[1], sys.argv[2], int(sys.argv[3])
SH, NS = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
log = logger(os.path.join(H, 'out', 'peel409_%s%s.log' % (TAG, os.environ.get('PEEL_SUFFIX', ''))))
log('# command: python p409/peel409.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')

def thmC_planar(k, v=0):   # copied from p407/gen407.py
    V = 2 * k + 3; C = np.array([[(-1) ** i * f(m * math.pi * i / V) for m, f in ((1, math.cos), (1, math.sin), (3, math.cos), (3, math.sin))] for i in range(V)])
    M = C[v]; Q, _ = np.linalg.qr(np.column_stack([M, np.eye(4)])); B = Q[:, 1:4].T.copy()
    if np.linalg.det(np.vstack([B, M[None, :]])) < 0: B[0] *= -1
    order = [(v + 1 + l) % V for l in range(V - 1)]; P = C[order]; G = P @ B.T; nG = np.linalg.norm(G, axis=1)
    return G / nG[:, None]

def B_of(n): return sum((m + 1) // 2 for m in range(1, n - 1))

if SRC.startswith('thmC:'):
    k = int(SRC.split(':')[1]); g = thmC_planar(k)
    S = [dict(k=k, cls='thmC', par=None, g=[[float(z).hex() for z in r] for r in g])]
elif SRC.startswith('rand:'):
    _, N, CNT, SEED = SRC.split(':'); N, CNT, SEED = int(N), int(CNT), int(SEED)
    rng = np.random.default_rng(SEED); S = []
    while len(S) < CNT:
        g = rng.normal(size=(N, 3)); g = g / np.linalg.norm(g, axis=1, keepdims=True)
        S.append(dict(k=(N - 2) / 2, cls='rand', par=dict(seed=SEED, idx=len(S)), g=[[float(z).hex() for z in r] for r in g]))
else:
    S = json.load(open(SRC))

def exact(G, tag):
    """returns dict(U, phi, exact, h) using the P407 recipe (milp seed, cutting planes, solver-free cut check, R^4 recount)"""
    chirotope(G); F = Flip(G)
    if F.U == 0: return dict(U=0, phi=0, exact=True, h=[Fr(0)] * len(G), F=F)
    X0, h0, st = F.milp_lower(tlimit=30)
    r = F.exact_phi(maxit=MAXIT, seed_h=h0)
    if not r.get('exact'):
        return dict(U=F.U, phi=None, lower=r.get('lower'), exact=False, status=r['status'], F=F)
    fmax = (F.U - (r['phi'] + 2)) // 2
    ok, nodes = F.verify_cuts_exact(F.certlist, fmax) if fmax >= 0 else (True, 0)
    x4, _ = check_4d(G, r['h']); assert x4 == r['phi'], ('R^4 recount mismatch', tag, x4, r['phi'])
    return dict(U=F.U, phi=r['phi'], exact=bool(ok), h=r['h'], F=F)

def column_terms(F, h, col):
    """(count of crossing pairs in column col, their contribution to X(h))"""
    X, eta = X_of_h(F.P, h); m = 0; T = 0
    for (ij, al, io), e in zip(F.P, eta):
        if ij[1] == col: m += 1; T += io * e
    return m, T
def row_terms(F, h, row):
    X, eta = X_of_h(F.P, h); m = 0; T = 0
    for (ij, al, io), e in zip(F.P, eta):
        if ij[0] == row: m += 1; T += io * e
    return m, T

res = []
for idx, s in enumerate(S):
    if idx % NS != SH or idx < int(os.environ.get('PEEL_START', 0)): continue
    t0 = time.time()
    G = [tuple(Fr(float.fromhex(z)) for z in r) for r in s['g']]
    N = len(G); n = N - 1; c = (n - 1) // 2      # ceil((n-2)/2)
    try:
        E = exact(G, 'full'); Em = exact(G[:-1], 'drop-last'); Es = exact(G[1:], 'drop-first')
    except (ValueError, AssertionError) as ex:
        log('#%d %s: skipped (%s)' % (idx, s['cls'], ex)); continue
    row = dict(idx=idx, cls=s['cls'], par=s['par'], N=N, n=n, B=B_of(n), c=c, U=E['U'], phi=E['phi'], ex=E['exact'],
               Um=Em['U'], phim=Em['phi'], exm=Em['exact'], Us=Es['U'], phis=Es['phi'], exs=Es['exact'])
    if None in (E['phi'], Em['phi'], Es['phi']):
        log('#%d %s: UNSOLVED %s' % (idx, s['cls'], {k_: v for k_, v in row.items() if k_ in ('phi', 'phim', 'phis')})); res.append(row); continue
    P1end = E['phi'] <= Em['phi'] + c; P1start = E['phi'] <= Es['phi'] + c
    # per-h decomposition at h* of the full path
    h = E['h']; F = E['F']
    m_n, T_n = column_terms(F, h, n); m_1, T_1 = row_terms(F, h, 1)
    Xm = X_of_h(Em['F'].P, h[:-1])[0] if Em['U'] else 0
    Xs = X_of_h(Es['F'].P, h[1:])[0] if Es['U'] else 0
    assert Xm + T_n == E['phi'] and Xs + T_1 == E['phi']
    row.update(P1end=P1end, P1start=P1start, m_n=m_n, T_n=T_n, e_n=T_n - c, slack_m=Em['phi'] - Xm,
               m_1=m_1, T_1=T_1, e_1=T_1 - c, slack_s=Es['phi'] - Xs,
               h=[str(x) for x in h], g=[[str(x) for x in g] for g in G])
    log('#%d %s N %d: U %d Phi %d%s (B %d) | drop-last U %d Phi %d%s | drop-first U %d Phi %d%s | c %d | P1end %s P1start %s | '
        'col n: m %d T %d e %+d slack %d | row 1: m %d T %d e %+d slack %d | %.1f s'
        % (idx, s['cls'], N, E['U'], E['phi'], '' if E['exact'] else '?', B_of(n), Em['U'], Em['phi'], '' if Em['exact'] else '?',
           Es['U'], Es['phi'], '' if Es['exact'] else '?', c, P1end, P1start, m_n, T_n, T_n - c, Em['phi'] - Xm, m_1, T_1, T_1 - c, Es['phi'] - Xs, time.time() - t0))
    res.append(row)
    json.dump(res, open(os.path.join(H, 'out', 'peel409_%s%s.json' % (TAG, os.environ.get('PEEL_SUFFIX', ''))), 'w'))
ok = [r for r in res if 'P1end' in r]
log('summary %s: %d paths solved; P1end fails %d, P1start fails %d, P1min fails %d'
    % (TAG, len(ok), sum(not r['P1end'] for r in ok), sum(not r['P1start'] for r in ok), sum(not (r['P1end'] or r['P1start']) for r in ok)))
log('done')
