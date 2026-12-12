"""P377: the local price table of a parity WINDOW over all uniform rank-3 chirotopes on its 6 labels t0..t5 = a-1..a+4.
Window pairs (P370 dictionary): Sl=(a,a+2) edge t4t5, a3=(a,a+3) t2t5, a4=(a,a+4) t2t3, b3=(a+1,a+3) t0t5, b4=(a+1,a+4) t0t3,
Su=(a+2,a+4) t0t1; iota(i,j) = -chi(g_i, g_{j-1}, g_j) with g_{a+m} = t_{m+1}.  Ports: X-upper t1t2 (D_X = chi(t3,t4,t5), price +tau D_X),
Y-lower t3t4 (D_Y = chi(t0,t1,t2), price -tau D_Y).  Singleton assignment bits sigma_l, sigma_u in {0,1}: Sl carries weight
iota*sigma_l, Su carries iota*sigma_u (an interior singleton is assigned to exactly one of its two windows; end singletons always 1).
Window nominal = 2 + sigma_l + sigma_u.  Table: excess = local LP - nominal, per (tile crossing set, singleton crossings, ports on the
cycle, tau, sigma), distribution over chirotopes.
usage: python3 table377w.py OUT.json OUT.log"""
import sys, os, json, itertools, collections
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R
ARGV = list(sys.argv)
TR = list(itertools.combinations(range(6), 3)); TI = {t: i for i, t in enumerate(TR)}
def ps(p):
    p = list(p); s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
M = 1 << 20
X = 1 - 2 * (((np.arange(M, dtype=np.uint32)[:, None] >> np.arange(20, dtype=np.uint32)) & 1).astype(np.int8))
def col(ch, a, b, c):
    t = tuple(sorted((a, b, c))); return ps((a, b, c)) * ch[:, TI[t]]
ok = np.ones(M, dtype=bool)
for sg in range(6):
    rest = [x for x in range(6) if x != sg]
    for a, b, c, d in itertools.combinations(rest, 4):
        t1 = col(X, sg, a, b) * col(X, sg, c, d); t2 = -col(X, sg, a, c) * col(X, sg, b, d); t3 = col(X, sg, a, d) * col(X, sg, b, c)
        ok &= ~((t1 == t2) & (t2 == t3))
CH = X[ok]
print('chirotopes', len(CH), flush=True)
HED = {(4, 5): ('Sl', lambda c: -c(1, 2, 3)), (2, 5): ('a3', lambda c: -c(1, 3, 4)), (2, 3): ('a4', lambda c: -c(1, 4, 5)),
       (0, 5): ('b3', lambda c: -c(2, 3, 4)), (0, 3): ('b4', lambda c: -c(2, 4, 5)), (0, 1): ('Su', lambda c: -c(3, 4, 5))}
SHE = {(1, 2): ('Xup', 'up', 'X'), (3, 4): ('Ylo', 'lo', 'Y')}

def local_lp(cycle, obj):
    n = len(cycle)
    if n == 0: return 0.0
    rows = []
    for sub in itertools.combinations(range(n), 4):
        for sg in (1, -1):
            r = np.zeros(n)
            for p, s in enumerate(sub): r[s] = sg * (-1) ** p
            rows.append(r)
    c = -np.array([obj.get(e, 0.0) for e in cycle])
    if rows:
        res = linprog(c, A_ub=np.array(rows), b_ub=2 * np.ones(len(rows)), bounds=[(-1, 1)] * n, method='highs')
    else:
        res = linprog(c, bounds=[(-1, 1)] * n, method='highs')
    return -res.fun

cache = {}; tal = collections.Counter()
for ch in CH:
    chi = lambda a, b, c: ps((a, b, c)) * int(ch[TI[tuple(sorted((a, b, c)))]])
    def crossing(Q):
        a, b, c, d = sorted(Q)
        s = (chi(b, c, d), -chi(a, c, d), chi(a, b, d), -chi(a, b, c))
        return s[0] == s[1] == s[2] == s[3]
    edges = [(u, v) for u, v in itertools.combinations(range(6), 2) if crossing(tuple(x for x in range(6) if x not in (u, v)))]
    cycle = R.order_edges(edges) if edges else []
    cyc = [tuple(sorted(e)) for e in cycle]
    Hs = {e: HED[e][1](chi) for e in cyc if e in HED}
    Sh = [e for e in cyc if e in SHE]
    DX, DY = chi(3, 4, 5), chi(0, 1, 2)
    key = (tuple(cyc), tuple(sorted(Hs.items())), DX, DY)
    if key not in cache:
        vals = {}
        for taus in itertools.product((0, 1), repeat=len(Sh)):
            for sl, su in itertools.product((0, 1), repeat=2):
                obj = {}
                for e, io in Hs.items():
                    nm = HED[e][0]
                    obj[e] = io * (sl if nm == 'Sl' else su if nm == 'Su' else 1)
                for e, t in zip(Sh, taus):
                    name, role, kind = SHE[e]; D = DX if kind == 'X' else DY
                    obj[e] = obj.get(e, 0) + (-t * D if role == 'lo' else t * D)
                vals[(taus, sl, su)] = round(local_lp(cyc, obj) - (2 + sl + su), 6)
        cache[key] = vals
    vals = cache[key]
    names = [SHE[e][0] for e in Sh]
    tile = ''.join(n_ for e, (n_, _) in HED.items() if e in Hs and n_ not in ('Sl', 'Su')) or '-'
    sing = ''.join(n_ for e, (n_, _) in HED.items() if e in Hs and n_ in ('Sl', 'Su')) or '-'
    for (taus, sl, su), v in vals.items():
        tag = ','.join('%s=%d' % (n_, t) for n_, t in zip(names, taus)) or '-'
        tal['tile=%s sing=%s ports=[%s] tau=[%s] sigma=(%d,%d) excess=%s' % (tile, sing, ','.join(names), tag, sl, su, round(v, 3))] += 1
summary = collections.defaultdict(collections.Counter)
for kk, n in tal.items():
    head, val = kk.rsplit(' excess=', 1)
    summary[head][val] += n
with open(sys.argv[2], 'w') as fh:
    fh.write('# command: python3 %s\n# chirotopes %d, distinct (cycle, iota, D) patterns %d\n' % (' '.join(ARGV), len(CH), len(cache)))
    fh.write('# per (window tile crossing set, singleton crossings, ports on the cycle, tau, sigma): distribution of excess over chirotopes\n')
    for head in sorted(summary):
        fh.write('%s :: %s\n' % (head, dict(sorted(summary[head].items()))))
json.dump({repr(k): {repr(t): v for t, v in vals.items()} for k, vals in cache.items()}, open(sys.argv[1], 'w'))
print(open(sys.argv[2]).read()[:12000])
