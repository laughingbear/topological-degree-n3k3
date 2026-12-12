"""Clean integral certificates: weight-1 F* relations, each H-facet in at most one relation and with matching sign, every non-H facet
exactly cancelled (sum of signs 0).  Saving = sum over chosen relations (nH - 2).  Cost = U - 2*saving... (each relation costs 2, covers nH).
Reports max saving S*, and whether U - 2 S* <= k^2.  Also nu_Q (quads only) and nu_2 (quads + 2-chains)."""
import sys, json, collections, itertools, time, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from lib361 import *
def relations(X):
    out = []
    for (a, b), e in X.cyc.items():
        m = len(e)
        if m < 4: continue
        for sub in itertools.combinations(range(m), 4):
            for s in (1, -1):
                ok = True; H = []; NH = []
                for p, i in enumerate(sub):
                    sg = s * (-1) ** p; x = e[i]
                    if x['H']:
                        if X.sig[x['t']] != sg: ok = False; break
                        H.append(x['t'])
                    else: NH.append((x['t'], sg))
                if ok: out.append(dict(ab=(a, b), H=H, NH=NH))
    return out
def best(X, mode):
    R = relations(X)
    if mode == 'Q': R = [r for r in R if not r['NH']]
    if mode == '2': R = [r for r in R if len(r['NH']) <= 1]
    if not R: return 0, []
    Hs = sorted({t for r in R for t in r['H']}); Ns = sorted({t for r in R for t, s in r['NH']})
    hi = {t: i for i, t in enumerate(Hs)}; ni = {t: i for i, t in enumerate(Ns)}
    A = np.zeros((len(Hs) + len(Ns), len(R)))
    for j, r in enumerate(R):
        for t in r['H']: A[hi[t], j] += 1
        for t, s in r['NH']: A[len(Hs) + ni[t], j] += s
    lo = np.r_[np.zeros(len(Hs)), np.zeros(len(Ns))]; up = np.r_[np.ones(len(Hs)), np.zeros(len(Ns))]
    c = -np.array([len(r['H']) - 2 for r in R], float)
    res = milp(c, constraints=LinearConstraint(A, lo, up), integrality=np.ones(len(R)), bounds=Bounds(0, 1))
    assert res.status == 0
    ch = [R[j] for j in range(len(R)) if res.x[j] > 0.5]
    return int(round(-res.fun)), ch
if __name__ == '__main__':
    N = int(sys.argv[1]); files = sys.argv[2:]; k2 = ((N - 2) // 2) ** 2
    states = []
    for f in files:
        d = json.load(open(f))
        L = d if isinstance(d, list) else d.get('states', d.get('items'))
        for s in L: states.append(s['facets'])
    seen = set(); tab = collections.Counter(); bad = collections.Counter(); t0 = time.time(); worst = {}
    for fs in states:
        key = frozenset(fs)
        if key in seen: continue
        seen.add(key); X = Cx(N, fs)
        if X.U <= k2: continue
        r = []
        for mode in ('Q', '2', 'all'):
            S, ch = best(X, mode); r.append(X.U - S)
        tab[(X.U,) + tuple(r)] += 1
        for mi, mode in enumerate(('Q', '2', 'all')):
            if r[mi] > k2: bad[mode] += 1
    print('N', N, 'states', len(seen), 'time', round(time.time() - t0, 1))
    print('cost = U - saving > k^2 counts:', dict(bad))
    agg = collections.defaultdict(lambda: [0, 0, 0])
    for (U, a, b, cc), m in tab.items():
        g = agg[U]; g[0] = max(g[0], a); g[1] = max(g[1], b); g[2] = max(g[2], cc)
    for U in sorted(agg): print(' U', U, 'max costQ', agg[U][0], 'max cost2', agg[U][1], 'max cost*', agg[U][2])
