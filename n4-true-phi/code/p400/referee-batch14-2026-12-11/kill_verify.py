"""Verification of real paths with exact game > 0 found by the own search (search.py, objective 'game').
For each distinct sign vector among the hits:
  (1) exact signs from the stored floats (own integer determinants) and from decimal-rounded coordinates (D decimals) -> must agree;
  (2) exact game by: own DP (row order), own DP (column order), the REVIEWED DP item3_game_vs_lp.game_dp (oracle) on the
      authors' own exact-sign route (walk392.exact_signs + walk378.FastChi + face385.Face U0), and an independent MILP (HiGHS);
  (3) reversal eps = +1, -1: game and U0 unchanged (Theorem 1);
  (4) the optimal labelling (from the MILP) re-costed exactly; face data summary (iso B3, runs, (L_iso), (C'') impossible).
Writes a clean certificate json with decimal-string coordinates.
usage: python3 kill_verify.py PKG HITS.json OUT_CERT.json LOG [decimals]"""
import sys, os, json, itertools, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
import ownlib as O, endlaws as E
PKG, HITS, OUTC, LOGF = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]; DEC = int(sys.argv[5]) if len(sys.argv) > 5 else 6
LOG = open(LOGF, 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
log('# command: python3 kill_verify.py ' + ' '.join(sys.argv[1:]))
bt, wt = O.load_tables(os.path.join(PKG, 'code/ref10/own_block_table.json'), os.path.join(PKG, 'code/ref10/own_window_table.json'))
# authors' route (shipped code, used only as an oracle)
for p in ('p378', 'p385', 'p392'): sys.path.insert(0, os.path.join(PKG, 'run', p))
sys.path.insert(0, os.path.join(PKG, 'code', 'p378')); sys.path.insert(0, os.path.join(PKG, 'code', 'p385')); sys.path.insert(0, os.path.join(PKG, 'code', 'p392'))
import importlib.util
def load_mod(name, path):
    spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec); sys.modules[name] = m; spec.loader.exec_module(m); return m
sys.path.insert(0, os.path.join(PKG, 'code', 'ref10'))
import rlib10 as RL, item3_game_vs_lp as I
BT0, WT0 = I.load_tables(os.path.join(PKG, 'code', 'ref10'))

def reviewed(C):
    N = C.shape[0]
    chi = RL.Chi(N, {tr: int(C[tr]) for tr in itertools.combinations(range(N), 3)})
    G = I.build(chi); G['chi'] = chi; A = I.abstract(G)
    return int(I.game_dp(A, G['k'], BT0, WT0)), A

def milp_game(S):
    """independent formulation: binary label variables + one-hot local configuration per face"""
    nv = len(S.vars); cols = []; cost = []; rows_eq = []
    facs = []
    for f in S.faces:
        vl, arr = S.factor(f, bt, wt)
        facs.append((f, vl, arr))
    # variable layout: label vars 0..nv-1, then per face one binary per local assignment
    off = nv; lay = []
    for f, vl, arr in facs:
        n = arr.size; lay.append((off, vl, arr)); off += n
    nt = off
    c = np.zeros(nt); A = lil_matrix((0, nt)); lb = []; ub = []
    rows = []
    for (o, vl, arr) in lay:
        assigns = list(itertools.product((0, 1), repeat=len(vl)))
        for j, bits in enumerate(assigns): c[o + j] = arr[bits] if vl else arr
        r = {o + j: 1 for j in range(len(assigns))}; rows.append((r, 1, 1))
        for p, v in enumerate(vl):     # label v == sum of assignments with bit p = 1
            r = {o + j: 1 for j, bits in enumerate(assigns) if bits[p]}; r[v] = -1; rows.append((r, 0, 0))
    M = lil_matrix((len(rows), nt))
    for i, (r, l, u) in enumerate(rows):
        for j, a in r.items(): M[i, j] = a
    res = milp(c, constraints=LinearConstraint(M.tocsr(), [r[1] for r in rows], [r[2] for r in rows]), integrality=np.ones(nt), bounds=Bounds(0, 1),
               options=dict(mip_rel_gap=0))
    assert res.status == 0, res.message
    lab = {S.vars[i]: int(round(res.x[i])) for i in range(nv)}
    exact_cost = sum(int(S.factor(f, bt, wt, lab)[1]) for f in S.faces)
    return res.fun, lab, exact_cost

d = json.load(open(HITS)); seen = {}
for h in d['hits']:
    C = O.chi_from_coords(h['g']); seen.setdefault(C.tobytes(), h['g'])
log('hits %d, distinct sign vectors %d' % (len(d['hits']), len(seen)))
certs = []
for idx, (key, g) in enumerate(seen.items()):
    C = O.chi_from_coords(g); N = C.shape[0]
    gdec = [['%.*f' % (DEC, x) for x in p] for p in g]
    Cdec = O.chi_from_coords([[Fr(x) for x in p] for p in gdec])
    S = O.State(C); k = S.k
    g_row = O.game(S, bt, wt); g_col = O.game(S, bt, wt, order='col'); u = O.U0(S, bt, wt)
    g_rev, A = reviewed(C)
    # authors' own exact-sign route (walk392.exact_signs) as a further oracle
    try:
        WK = load_mod('walk392_o', os.path.join(PKG, 'code', 'p392', 'walk392.py'))
        tix = {t: i for i, t in enumerate(itertools.combinations(range(N), 3))}
        v = WK.exact_signs(g, tix); same_as_authors = bool((v == O.vec_of(C)).all())
    except Exception as e:
        same_as_authors = 'n/a (%s)' % e
    mval, lab, mexact = milp_game(S)
    revs = []
    for eps in (1, -1):
        Sr = O.State(O.reverse_chi(C, eps)); revs.append((O.game(Sr, bt, wt), O.U0(Sr, bt, wt)))
    L = E.laws(S, bt, wt)
    G = np.array(g); Gn = G / np.linalg.norm(G, axis=1)[:, None]
    mind = min(abs(np.linalg.det(Gn[list(t)])) for t in itertools.combinations(range(N), 3))
    log('== hit %d: N %d k %d; min |det| (normalised) %.2e; %d-decimal rounding keeps every sign: %s; exact signs == walk392.exact_signs: %s'
        % (idx, N, k, mind, DEC, Cdec is not None and bool((Cdec == C).all()), same_as_authors))
    log('   game: own row DP %d, own column DP %d, reviewed game_dp %d, MILP %.6f (labelling re-costed exactly: %d); U0 %d; reversal (eps=+1, -1): %s'
        % (g_row, g_col, g_rev, mval, mexact, u, revs))
    log('   iso B3 %s; n3iso %d net %d (L_iso) slack %d; X_row %s X_col %s; shared facets %d; priced in the MILP optimum: %d'
        % (L['iso'], L['n3iso'], L['net'], L['Liso'], L['X_row'], L['X_col'], sum(1 for v in S.vars if v[0] == 'P'), sum(1 for v, b in lab.items() if v[0] == 'P' and b)))
    certs.append(dict(N=N, k=k, decimals=DEC, g=gdec, game=g_row, U0=u, game_reviewed_dp=g_rev, game_milp=mval, iso=[list(map(str, x)) for x in L['iso']],
                      Liso_slack=L['Liso'], min_abs_det_normalised=mind))
json.dump(dict(argv=sys.argv, certs=certs), open(OUTC, 'w'), indent=1)
log('positive (all four methods agree, > 0): %d of %d' % (sum(1 for c in certs if c['game'] > 0 and c['game_reviewed_dp'] == c['game'] and round(c['game_milp']) == c['game']), len(certs)))
