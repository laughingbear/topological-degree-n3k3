"""P383 (2): for every non-additive outcome class of auto383 with two single-port window ends at distance >= 2, take the witness key chain,
(a) recompute d1, d2, d12 independently (brute force over all mu, chain ends with sigma = 1), (b) test joint SAT of the whole chain
(window j on labels 2j..2j+5) over all 3-term GP relations, (c) try to realise the SAT witness with real vectors and recompute keys
(rlib10, exact signs) and the four chain minima from the realised configuration.
usage: python3 viol383.py TABLES_DIR REF10_CODE AUTO.json OUT.json LOG"""
import sys, os, json, itertools, collections, time
import numpy as np
from fractions import Fraction as Fr
from pysat.solvers import Cadical153
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'p382'))
import pair382 as PR
tabdir, code10, autof, outj, logf = sys.argv[1:6]
sys.path.insert(0, code10)
import rlib10 as L
log = open(logf, 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
P('# command: python3 ' + ' '.join(sys.argv))
WT = {}
for k, v in json.load(open(os.path.join(tabdir, 'own_window_table.json'))):
    WT[(frozenset(k[0]), frozenset(k[1]), frozenset(k[2]), frozenset(k[3]), k[4], k[5])] = Fr(v)
def unks(s):
    t, sg, p = s.split('|')
    return (frozenset(x for x in t.split(',') if x), frozenset(x for x in sg.split(',') if x), frozenset(x for x in p.split(',') if x))
def F(keys, prs):
    n = len(keys); best = None
    for bits in itertools.product((0, 1), repeat=n - 1):
        v = 0
        for j, K in enumerate(keys):
            sl = 1 if j == 0 else bits[j - 1]; su = 1 if j == n - 1 else 1 - bits[j]
            v += WT[(K[0], K[1], K[2], prs.get(j, frozenset()), sl, su)]
        best = v if best is None else min(best, v)
    return best
def four(keys, A, B):
    f0 = F(keys, {}); return (F(keys, A) - f0, F(keys, B) - f0, F(keys, {**A, **B}) - f0)
def key_of(c6):
    d = L.face_data6(c6, 'W'); names = {v[0] for v in d['H'].values()}
    return (frozenset(x for x in names if x[0] in 'ab'), frozenset(x for x in names if x[0] == 'S'), frozenset(L.WIN_PORT[e][0] for e in d['ports']))
def realise(chi, N, tries=10, seed=0):
    from scipy.optimize import minimize
    TT = list(itertools.combinations(range(N), 3)); T = np.array(TT); s = np.array([chi[t] for t in TT], dtype=float); r = np.random.default_rng(seed)
    def f(x):
        G = x.reshape(N, 3); nr = np.linalg.norm(G, axis=1)[:, None]; G = G / nr
        A_, B_, C_ = G[T[:, 0]], G[T[:, 1]], G[T[:, 2]]
        d = np.einsum('ij,ij->i', A_, np.cross(B_, C_)); m = 0.02 - s * d; act = m > 0
        gd = np.zeros_like(G); wgt = (-2 * s * m * act)[:, None]
        np.add.at(gd, T[:, 0], wgt * np.cross(B_, C_)); np.add.at(gd, T[:, 1], wgt * np.cross(C_, A_)); np.add.at(gd, T[:, 2], wgt * np.cross(A_, B_))
        gd = (gd - np.sum(gd * G, axis=1)[:, None] * G) / nr
        return np.sum(m[act] ** 2), gd.ravel()
    for t in range(tries):
        res = minimize(f, r.normal(size=N * 3), jac=True, method='L-BFGS-B', options=dict(maxiter=8000))
        G = res.x.reshape(N, 3)
        try:
            ch = L.Chi.from_coords([tuple(float(v) for v in g) for g in G])
        except ValueError:
            continue
        if all(ch.t[t] == chi[t] for t in TT): return G
    return None
D = json.load(open(autof))
cases = [r for r in D['rows'] if r['phase'] == 2 and r['dist'] >= 2 and r['d12'] != r['d1'] + r['d2']]
P('non-additive outcome classes at distance >= 2:', len(cases))
tal = collections.Counter(); out = []; t0 = time.time()
for r in cases:
    keys = [unks(k) for k, role in r['chain']]
    A = {j: frozenset(role.split(':')[1].split(',')) for j, (k, role) in enumerate(r['chain']) if role.startswith('P1')}
    B = {j: frozenset(role.split(':')[1].split(',')) for j, (k, role) in enumerate(r['chain']) if role.startswith('P2')}
    re_ = four(keys, A, B); ok = (re_ == (r['d1'], r['d2'], r['d12']))
    N = 2 * len(keys) + 4; enc = PR.Enc(N)
    cl = []
    for j, K in enumerate(keys): cl += PR.key_clauses(enc, list(range(2 * j, 2 * j + 6)), K)
    with Cadical153(bootstrap_with=enc.clauses + cl) as s:
        sat = s.solve(); m = s.get_model() if sat else None
    row = dict(case=r, recomputed=[str(x) for x in re_], recompute_ok=ok, windows=len(keys), labels=N, joint_sat=bool(sat))
    tag = 'nA=%d nB=%d (d1,d2,d12)=%s' % (len(next(iter(A.values()))), len(next(iter(B.values()))), (r['d1'], r['d2'], r['d12']))
    tal['recompute ok' if ok else 'RECOMPUTE MISMATCH'] += 1
    tal['joint SAT' if sat else 'joint UNSAT'] += 1
    if sat:
        chi = {t: (1 if m[enc.var[t] - 1] > 0 else -1) for t in itertools.combinations(range(N), 3)}
        G = realise(chi, N, seed=len(out))
        if G is not None:
            ch = L.Chi.from_coords([tuple(float(v) for v in g) for g in G])
            kk = [key_of(ch.restrict(list(range(2 * j, 2 * j + 6)))) for j in range(len(keys))]
            re2 = four(kk, A, B) if kk == keys else None
            row['coords'] = G.tolist(); row['realised_keys_ok'] = (kk == keys); row['realised_vals'] = [str(x) for x in re2] if re2 else None
            tal['realised, keys re-verified' if kk == keys else 'realised, keys differ'] += 1
            if re2 is not None and re2[2] != re2[0] + re2[1]: tal['REAL non-additive witness'] += 1
        else:
            tal['realisation not found'] += 1
    P('%-48s dist %s windows %d: recompute %s, joint %s, %s' % (tag, r['dist'], len(keys), ok, 'SAT' if sat else 'UNSAT',
      ('realised ' + str(row.get('realised_vals'))) if 'coords' in row else ('' if not sat else 'not realised')))
    out.append(row)
for kk, v in sorted(tal.items()): P('%-40s %d' % (kk, v))
json.dump(dict(argv=sys.argv, tally=dict(tal), rows=out), open(outj, 'w'))
P('elapsed %.0f s' % (time.time() - t0))
