"""P382 check: (1) every SAT witness is a uniform rank-3 chirotope (redundant GP test over ALL orderings, independent of the encoding)
whose two windows have the claimed keys (keys recomputed with the reviewed rlib10.face_data6); (2) every consecutive window pair in the
census states is SAT; (3) every consecutive pair in random real 8-vector configurations is SAT.
usage: python3 check382.py PAIRTABLE.json REF10_CODE_DIR DATA_DIR LOG [nrandom]"""
import sys, os, json, itertools, time, collections, random
import numpy as np
from fractions import Fraction as Fr
pt, codedir, datadir, logf = sys.argv[1:5]; nrand = int(sys.argv[5]) if len(sys.argv) > 5 else 20000
sys.path.insert(0, codedir)
import rlib10 as L
log = open(logf, 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()
P('# command: python3 ' + ' '.join(sys.argv))
D = json.load(open(pt)); sat = set((a, b) for a, b in D['sat']); keys = set(D['keys'])
def ks(tile, sing, ports): return '|'.join(','.join(sorted(p)) for p in (tile, sing, ports))
def key_of(chi6):
    d = L.face_data6(chi6, 'W')
    names = {v[0] for v in d['H'].values()}
    ports = {L.WIN_PORT[e][0] for e in d['ports']}
    return ks({x for x in names if x[0] in 'ab'}, {x for x in names if x[0] == 'S'}, ports)
def gp_all_orders(chi, N):
    for x in range(N):
        rest = [u for u in range(N) if u != x]
        for a, b, c, d in itertools.permutations(rest, 4):
            t = (chi(x, a, b) * chi(x, c, d), -chi(x, a, c) * chi(x, b, d), chi(x, a, d) * chi(x, b, c))
            if t[0] == t[1] == t[2]:
                return False
    return True
t0 = time.time()
# (1) witnesses
T8 = list(itertools.combinations(range(8), 3)); bad = 0; n = 0
for kk, w in D['witness'].items():
    a, b = kk.split(' || ')
    chi = L.Chi(8, {t: v for t, v in zip(T8, w)})
    ok = gp_all_orders(chi, 8) and key_of(chi.restrict([0, 1, 2, 3, 4, 5])) == a and key_of(chi.restrict([2, 3, 4, 5, 6, 7])) == b
    n += 1; bad += (not ok)
P('(1) witnesses checked %d, failures %d  (%.0fs)' % (n, bad, time.time() - t0))
# (2) census / data states: consecutive window pairs
def states():
    for fn in ['bw369_stored.json', 'bw369_walks.json', 'p372/selA.json', 'p372/selA2.json'] + ['p368_walks/' + x for x in sorted(os.listdir(os.path.join(datadir, 'p368_walks')))]:
        Dd = json.load(open(os.path.join(datadir, fn)))
        if isinstance(Dd, dict): Dd = Dd.get('states', [])
        for r in Dd: yield ('g', r['g'])
    for fn in sorted(os.listdir(os.path.join(datadir, 'p373'))):
        Dd = json.load(open(os.path.join(datadir, 'p373', fn)))
        for r in Dd.get('kept', []): yield ('chi', (Dd['N'], r['chi']))
def chi_of(kind, data):
    if kind == 'g': return L.Chi.from_coords(data)
    return L.Chi.from_list(*data)
seen = collections.Counter(); unsat_seen = collections.Counter(); ns = 0
for kind, data in states():
    chi = chi_of(kind, data); N = chi.N; k = (N - 2) // 2; ns += 1
    wk = [key_of(chi.restrict(list(L.T_of(2 * s - 1, 2 * s + 2)))) for s in range(1, k)]
    for x, y in zip(wk, wk[1:]):
        seen[(x, y)] += 1
        if (x, y) not in sat: unsat_seen[(x, y)] += 1
P('(2) data states %d, distinct consecutive pairs seen %d, of which NOT in the SAT table: %d' % (ns, len(seen), len(unsat_seen)))
# (3) random real 8-vector configurations (exact signs)
rng = np.random.default_rng(382); seen3 = set(); bad3 = 0
for i in range(nrand):
    m = i % 3
    if m == 0: G = rng.normal(size=(8, 3))
    elif m == 1:
        th = np.sort(rng.uniform(0, 2 * np.pi, 8)); G = np.array([((-1) ** j) * np.array([np.cos(t), np.sin(t), 1.0]) for j, t in enumerate(th)]) + 0.15 * rng.normal(size=(8, 3))
    else:
        th = rng.uniform(0, 2 * np.pi, 8); G = np.array([((-1) ** j) * np.array([np.cos(t), np.sin(t), 1.0]) for j, t in enumerate(th)]) + 0.4 * rng.normal(size=(8, 3))
    try:
        chi = L.Chi.from_coords([tuple(float(x) for x in v) for v in G])
    except ValueError:
        continue
    pr = (key_of(chi.restrict([0, 1, 2, 3, 4, 5])), key_of(chi.restrict([2, 3, 4, 5, 6, 7])))
    seen3.add(pr); bad3 += pr not in sat
P('(3) random real configurations %d: distinct pairs %d, NOT in SAT table: %d' % (nrand, len(seen3), bad3))
P('coverage: SAT pairs %d; seen in data %d; seen in random %d; union %d' % (len(sat), len(seen), len(seen3), len(set(seen) | seen3)))
P('elapsed %.0f s' % (time.time() - t0))
