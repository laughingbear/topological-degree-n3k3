"""P382 (3): for a random sample of the UNDECIDED radius-2 contexts of lemma382 (interior: both sides open), ask whether the whole
5-window key chain (labels 0..13; window j on labels 2j..2j+5) is realised by a uniform rank-3 chirotope (joint SAT over all 3-term GP
relations on 14 labels), and if so try to realise the witness with real vectors (hinge-loss descent).  Every realised witness is
re-checked independently: exact signs from the coordinates, window keys by rlib10.face_data6, and the outer-bit dependence of the
centre's chain change recomputed from the table.
usage: python3 ctx382.py TABLES_DIR REF10_CODE LEMMA.json OUT.json LOG NSAMPLE SEED"""
import sys, os, json, itertools, random, time, collections
import numpy as np
from fractions import Fraction as Fr
from pysat.solvers import Cadical153
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import pair382 as PR
tabdir, code10, lemf, outj, logf, NS, SEED = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6]), int(sys.argv[7])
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
def w(K, pr, sl, su): return WT[(K[0], K[1], K[2], frozenset(pr), sl, su)]
def chain_delta(keys, c, port):
    """outer-bit dependence of the chain change at window c of a 5-window segment (both ends open): set of values over outer bits"""
    n = len(keys); vals = set()
    for xl in (0, 1):
        for xr in (0, 1):
            def tot(pc):
                best = None
                for bits in itertools.product((0, 1), repeat=n - 1):
                    v = 0
                    for j, K in enumerate(keys):
                        sl = xl if j == 0 else bits[j - 1]; su = xr if j == n - 1 else 1 - bits[j]
                        v += w(K, (port,) if (j == c and pc) else (), sl, su)
                    best = v if best is None else min(best, v)
                return best
            vals.add(tot(True) - tot(False))
    return vals
D = json.load(open(lemf))
und = [u for u in D['undecided'] if u['tag'] == ['L2o', 'R2o'] or u['tag'] == ('L2o', 'R2o')]
P('undecided interior entries stored:', len(und))
rng = random.Random(SEED); samp = rng.sample(und, min(NS, len(und)))
enc = PR.Enc(14); P('14-label encoding: %d vars, %d GP clauses' % (len(enc.var), len(enc.clauses)))
T14 = list(itertools.combinations(range(14), 3))
def realise(chi, tries=8, seed=0):
    from scipy.optimize import minimize
    N = 14; T = np.array(T14); s = np.array([chi[t] for t in T14], dtype=float); r = np.random.default_rng(seed)
    def f(x):
        G = x.reshape(N, 3); nr = np.linalg.norm(G, axis=1)[:, None]; G = G / nr
        A, B, C = G[T[:, 0]], G[T[:, 1]], G[T[:, 2]]
        d = np.einsum('ij,ij->i', A, np.cross(B, C)); m = 0.02 - s * d; act = m > 0
        gd = np.zeros_like(G); wgt = (-2 * s * m * act)[:, None]
        np.add.at(gd, T[:, 0], wgt * np.cross(B, C)); np.add.at(gd, T[:, 1], wgt * np.cross(C, A)); np.add.at(gd, T[:, 2], wgt * np.cross(A, B))
        gd = (gd - np.sum(gd * G, axis=1)[:, None] * G) / nr
        return np.sum(m[act] ** 2), gd.ravel()
    for t in range(tries):
        res = minimize(f, r.normal(size=N * 3), jac=True, method='L-BFGS-B', options=dict(maxiter=5000))
        G = res.x.reshape(N, 3)
        try:
            ch = L.Chi.from_coords([tuple(float(v) for v in g) for g in G])
        except ValueError:
            continue
        if all(ch.t[t] == chi[t] for t in T14):
            return G
    return None
tal = collections.Counter(); outrows = []; t0 = time.time()
for u in samp:
    keys = [unks(x) for x in u['left'] + [u['centre']] + u['right']]
    cl = []
    for j, K in enumerate(keys):
        cl += PR.key_clauses(enc, list(range(2 * j, 2 * j + 6)), K)
    with Cadical153(bootstrap_with=enc.clauses + cl) as s:
        ok = s.solve(); m = s.get_model() if ok else None
    tal['joint SAT' if ok else 'joint UNSAT'] += 1
    row = dict(u, joint_sat=bool(ok))
    if ok:
        chi = {t: (1 if m[enc.var[t] - 1] > 0 else -1) for t in T14}
        G = realise(chi, seed=len(outrows))
        if G is None:
            tal['realisation not found'] += 1
        else:
            ch = L.Chi.from_coords([tuple(float(v) for v in g) for g in G])
            def key_of(c6):
                d = L.face_data6(c6, 'W'); names = {v[0] for v in d['H'].values()}
                return (frozenset(x for x in names if x[0] in 'ab'), frozenset(x for x in names if x[0] == 'S'), frozenset(L.WIN_PORT[e][0] for e in d['ports']))
            kk = [key_of(ch.restrict(list(range(2 * j, 2 * j + 6)))) for j in range(5)]
            same = (kk == keys); vals = chain_delta(kk, 2, u['port'])
            tal['realised, keys re-verified' if same else 'realised but keys differ'] += 1
            if same and len(vals) > 1: tal['realised AND independently undecided'] += 1
            row['coords'] = G.tolist(); row['recheck_vals'] = sorted(int(v) for v in vals)
    outrows.append(row)
for kk, v in sorted(tal.items()): P('%-40s %d' % (kk, v))
json.dump(dict(argv=sys.argv, tally=dict(tal), rows=outrows), open(outj, 'w'))
P('elapsed %.0f s' % (time.time() - t0))
