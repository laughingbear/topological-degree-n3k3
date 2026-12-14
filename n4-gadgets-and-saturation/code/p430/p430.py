"""p430.py: the two P430 notebook cells (p430_cells.ipynb) joined, with only the import paths and the output folder changed
(cwd = this folder; writes results/p430/p430_a.log and p430.log). Run: python3 p430.py"""
import os, sys, itertools, json, collections
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
W = '.'; os.makedirs('results/p430', exist_ok=True)
sys.path.insert(0, 'p420'); sys.path.insert(0, '.')
import lib420, b422
from pysat.solvers import Solver
LOG = []
def P(*a): s = ' '.join(map(str, a)); print(s); LOG.append(s)
P('# p430 (Opus 5.5): spot check of P428 with lib420 (sha 2dce5276...) + b422 + own minors/primal; cloud container')
C2, C3 = lib420.C2, lib420.C3
def minor(m, labels):                       # restriction to labels (sorted), relabelled 0..len-1, same mask convention
    r = 0
    for x, y, z in itertools.combinations(range(len(labels)), 3):
        a, b, c = labels[x], labels[y], labels[z]
        if (m >> (C3(c) + C2(b) + a)) & 1: r |= 1 << (C3(z) + C2(y) + x)
    return r
def phi_bounds(N, m):
    ch = lib420.Chi(N, m); pos, H, cells = lib420.structure(ch); R = lib420.rows_of(cells)
    ub, fl = lib420.lp_bound(N, pos, H, cells, R)          # exact certified upper bound (Lemma 2)
    # exact lower bound: own LP solve, rationalise x, check every row and box exactly
    keys = sorted(pos); ix = {S: i for i, S in enumerate(keys)}; c = np.zeros(len(keys))
    for S, io in H.items(): c[ix[S]] = io
    A = []; 
    for ci, mem in R:
        for sg in (1, -1):
            row = np.zeros(len(keys))
            for S, w in zip(mem, lib420.BASE): row[ix[S]] += sg * w
            A.append(row)
    if A:
        res = linprog(-c, A_ub=np.array(A), b_ub=2 * np.ones(len(A)), bounds=[(-1, 1)] * len(keys), method='highs'); x = res.x
    else: x = np.sign(c)
    best = None
    for den in (6, 12, 30, 60, 210, 2520, 10**6):
        xr = [max(Fr(-1), min(Fr(1), Fr(v).limit_denominator(den))) for v in x]
        ok = all(abs(sum(sg * w * xr[ix[S]] for S, w in zip(mem, lib420.BASE))) <= 2 for ci, mem in R for sg in (1,))
        if ok:
            val = sum(io * xr[ix[S]] for S, io in H.items())
            if best is None or val > best: best = val
    return best, ub, len(H), sorted((S[1], S[3]) for S in H)
CE = ['0xaa95c535a9f0e751d652b078caaab55a7352b078ca74b9968c6ccca', '0xaa95c535a9f0e751d652b078caaad4da7352b078ca7cf9964c6ccca',
      '0xaa95c535a9f0e7519652b078caaab45a7352b078ca74b9960c6ccca', '0xaa954d35a9b0e755ba52b068caaaf4da7352b268ca7cf9960c6ccca']
N = 12; n = 11; ok_all = True
for k, h in enumerate(CE):
    m = int(h, 16)
    lo, ub, U, T = phi_bounds(N, m)
    loL, ubL, UL, _ = phi_bounds(10, minor(m, list(range(2, 12))))
    loR, ubR, UR, _ = phi_bounds(10, minor(m, list(range(0, 10))))
    dL, dR = lo - ubL, lo - ubR                             # rigorous lower bounds on d_L, d_R
    ok = dL > n - 2 and dR > n - 2; ok_all &= ok
    P('(a) chi %d: U %d; Phi(g) in [%s, %s]; Phi(gL) in [%s, %s]; Phi(gR) in [%s, %s]; d_L >= %s, d_R >= %s; both > 9: %s'
      % (k + 1, U, lo, ub, loL, ubL, loR, ubR, dL, dR, ok))
    if k == 0: P('    table:', ' '.join('(%d,%d)' % p for p in T))
P('(a) all four confirmed:', ok_all)
open(os.path.join(W, 'results/p430/p430_a.log'), 'w').write('\n'.join(LOG) + '\n')

def satisfies(N, m):
    e = b422.Enc(N); val = {}
    for t, v in e.x.items():
        a, b, c = t; val[v] = -1 if (m >> (C3(c) + C2(b) + a)) & 1 else 1
    lits = lambda cl: any((val.get(abs(l)) == (1 if l > 0 else -1)) for l in cl if abs(l) in val)
    gp = [cl for cl in e.cl if all(abs(l) <= len(e.T) for l in cl)]
    return all(lits(cl) for cl in gp), len(gp)
for k, h in enumerate(CE):
    okc, ng = satisfies(12, int(h, 16)); P('(a) chi %d satisfies all %d 3-term GP clauses of b422 (incl. chi(012)=+): %s' % (k + 1, ng, okc))
# (b) Lemma R6 on all chirotopes on 6 labels
e6 = b422.Enc(6); s = Solver(name='cadical153', bootstrap_with=e6.cl); allm = []
while s.solve():
    M = s.get_model(); allm.append(e6.mask(M)); s.add_clause([-v for v in M[:len(e6.T)]])
P('(b) chirotopes on 6 labels with chi(012)=+ (b422):', len(allm))
G = {'G1': [(1,3),(1,4),(1,5),(2,5)], 'G2': [(1,3),(1,5),(2,4),(2,5)], 'block': [(1,4),(1,5),(2,4),(2,5)],
     "G2'": [(1,4),(1,5),(2,4),(3,5)], "G1'": [(1,4),(1,5),(2,5),(3,5)]}
cnt = collections.Counter(); bad = collections.Counter(); five = 0; f3 = 0
for m in allm:
    pos, H, cells = lib420.structure(lib420.Chi(6, m))
    Hp = {(S[1], S[3]): io for S, io in H.items()}
    if all(p in Hp for p in [(1,3),(1,4),(1,5),(2,4),(2,5)]): five += 1
    if all(p in Hp for p in [(1,3),(1,4),(2,4)]): f3 += 1
    for name, g in G.items():
        if not all(p in Hp for p in g): continue
        cnt[name] += 1
        sets = [(i - 1, i, j - 1, j) for i, j in g]
        cyc = [c for T, c in cells if T == (0,1,2,3,4,5)]
        if not cyc or not all(S in cyc[0] for S in sets): bad[name] += 1; continue
        order = sorted(sets, key=lambda S: cyc[0].index(S)); coef = [H[S] for S in order]
        if not (coef == list(lib420.BASE) or coef == [-x for x in lib420.BASE]): bad[name] += 1
P('(b) chirotopes containing each gadget:', dict(cnt), '; not one alternating row with coefficients iota:', dict(bad) or 0)
P('(b) all five corner pairs cross on:', five, '; (1,3),(1,4),(2,4) all cross on:', f3)
open(os.path.join(W, 'results/p430/p430.log'), 'w').write('\n'.join(LOG) + '\n')
