"""P409 adjacent-column test (prereg note 2026-12-12 11:39 PT).  For each path and each column j >= 4: exact max over h of
T_{j-1}(h) + T_j(h) (and of T_j alone), via lib15.Flip restricted to the pairs of those columns.
usage: python p409/ac409.py SOURCE TAG MAXIT [SHARD NSHARDS]     (cwd math-lab/)   SOURCE as in peel409.py."""
import sys, os, json, time, math
H = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(H)
sys.path.insert(0, os.path.join(ROOT, 'referee-batch15', 'referee-batch15-2026-12-12', 'code'))
from lib15 import *
import numpy as np
SRC, TAG, MAXIT = sys.argv[1], sys.argv[2], int(sys.argv[3])
SH, NS = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
SUF = os.environ.get('PEEL_SUFFIX', '')
log = logger(os.path.join(H, 'out', 'ac409_%s%s.log' % (TAG, SUF)))
log('# command: python p409/ac409.py ' + ' '.join(sys.argv[1:]) + '   (cwd math-lab/)')
exec(open(os.path.join(H, 'peel409.py')).read().split('def B_of')[0].split('def thmC_planar')[1].join(['def thmC_planar', '']))  # reuse thmC_planar
def B_of(n): return sum((m + 1) // 2 for m in range(1, n - 1))
if SRC.startswith('thmC:'):
    k = int(SRC.split(':')[1]); g = thmC_planar(k); S = [dict(cls='thmC', par=None, g=[[float(z).hex() for z in r] for r in g])]
elif SRC.startswith('rand:'):
    _, N, CNT, SEED = SRC.split(':'); N, CNT, SEED = int(N), int(CNT), int(SEED); rng = np.random.default_rng(SEED); S = []
    while len(S) < CNT:
        g = rng.normal(size=(N, 3)); g = g / np.linalg.norm(g, axis=1, keepdims=True)
        S.append(dict(cls='rand', par=dict(seed=SEED, idx=len(S)), g=[[float(z).hex() for z in r] for r in g]))
else:
    S = json.load(open(SRC))

class SubFlip(Flip):
    """Flip restricted to a subset of the crossing pairs (same exact machinery; the realisability LPs use the full N heights)"""
    def __init__(self, F, keep):
        self.G = F.G; self.N = F.N; self.P = [p for p in F.P if keep(p[0])]; self.U = len(self.P)
        self.iota = [io for _, _, io in self.P]
        self.vec = [[al.get(r, Fr(0)) for r in range(self.N)] for _, al, _ in self.P]
        A = np.array([[float(x) for x in v] for v in self.vec]).T.reshape(self.N, self.U)
        self.scale = np.abs(A).max(axis=0) if self.U else np.zeros(0); self.Af = A / self.scale[None, :]
        self.rng = np.random.default_rng(15); self.nlp = 0
def exact_sub(F, keep):
    Fs = SubFlip(F, keep)
    if Fs.U == 0: return 0, True, 0
    X0, h0, st = Fs.milp_lower(tlimit=30); r = Fs.exact_phi(maxit=MAXIT, seed_h=h0)
    if not r.get('exact'): return None, False, Fs.U
    fmax = (Fs.U - (r['phi'] + 2)) // 2
    ok, nodes = Fs.verify_cuts_exact(Fs.certlist, fmax) if fmax >= 0 else (True, 0)
    return r['phi'], bool(ok), Fs.U
res = []
for idx, s in enumerate(S):
    if idx % NS != SH: continue
    t0 = time.time(); G = [tuple(Fr(float.fromhex(z)) for z in r) for r in s['g']]; N = len(G); n = N - 1
    try: chirotope(G); F = Flip(G)
    except (ValueError, AssertionError) as e: log('#%d skipped (%s)' % (idx, e)); continue
    row = dict(idx=idx, cls=s['cls'], N=N, U=F.U, cols={}, pairs={}, viol=[])
    for j in range(3, n + 1):
        m, ok, Uj = exact_sub(F, lambda ij, j=j: ij[1] == j); row['cols'][j] = (Uj, m, ok)
    for j in range(4, n + 1):
        m2, ok2, U2 = exact_sub(F, lambda ij, j=j: ij[1] in (j - 1, j)); row['pairs'][j] = (U2, m2, ok2)
        if m2 is not None and m2 > j - 2: row['viol'].append((j, m2, j - 2))
    row['g'] = [[str(x) for x in g] for g in G]
    res.append(row)
    log('#%d %s N %d U %d | single max_h T_j (j=3..n): %s | adjacent max_h T_{j-1}+T_j vs j-2 (j=4..n): %s | AC %s | %.1f s'
        % (idx, s['cls'], N, F.U, [row['cols'][j][1] for j in range(3, n + 1)], [(row['pairs'][j][1], j - 2) for j in range(4, n + 1)],
           'VIOLATED %s' % row['viol'] if row['viol'] else 'ok', time.time() - t0))
    json.dump(res, open(os.path.join(H, 'out', 'ac409_%s%s.json' % (TAG, SUF)), 'w'))
log('summary %s: %d paths; AC violated on %d paths; unsolved cells %d' % (TAG, len(res), sum(bool(r['viol']) for r in res),
    sum(1 for r in res for d in (r['cols'], r['pairs']) for v in d.values() if v[1] is None)))
log('done')
