"""P375: the local price table of a parity BLOCK over all uniform rank-3 chirotopes on its 6 labels t0..t5.
For each chirotope: crossing 4-subsets (Cramer), the face cycle (edges uv with T - {u,v} crossing), the tile H-edges
(a,b)=t2t5, (a,b+1)=t2t3, (a+1,b)=t0t5, (a+1,b+1)=t0t3 with iota(a,b) = -chi(t1,t3,t4), iota(a,b+1) = -chi(t1,t4,t5),
iota(a+1,b) = -chi(t2,t3,t4), iota(a+1,b+1) = -chi(t2,t4,t5); the possible shared edges X-lower t0t1, X-upper t1t2, Y-lower t3t4,
Y-upper t4t5 with D_X = chi(t3,t4,t5), D_Y = chi(t0,t1,t2).  For every 0/1 price vector tau on the shared edges present on the cycle,
the local LP  max sum_H iota eta_H + sum_Q lambda_Q eta_Q  (lambda = -tau D on a lower role, +tau D on an upper role) over the
face's 4-term relations.  Distinct (cycle, iota, D) patterns are solved once.
usage: python3 table375.py OUT.json OUT.log"""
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
HED = {(2, 5): ('ab', lambda c: -c(1, 3, 4)), (2, 3): ('ab1', lambda c: -c(1, 4, 5)), (0, 5): ('a1b', lambda c: -c(2, 3, 4)),
       (0, 3): ('a1b1', lambda c: -c(2, 4, 5))}
SHE = {(0, 1): ('Xlo', 'lo', 'X'), (1, 2): ('Xup', 'up', 'X'), (3, 4): ('Ylo', 'lo', 'Y'), (4, 5): ('Yup', 'up', 'Y')}

def local_lp(cycle, obj):
    n = len(cycle)
    if n == 0:
        return 0.0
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

cache = {}; tal = collections.Counter(); examples = {}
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
    c = len(Hs)
    key = (tuple(cyc), tuple(sorted(Hs.items())), DX, DY)
    if key not in cache:
        vals = {}
        for taus in itertools.product((0, 1), repeat=len(Sh)):
            obj = dict(Hs)
            for e, t in zip(Sh, taus):
                name, role, kind = SHE[e]; D = DX if kind == 'X' else DY
                obj[e] = obj.get(e, 0) + (-t * D if role == 'lo' else t * D)
            vals[taus] = round(local_lp(cyc, obj), 6)
        cache[key] = vals
    vals = cache[key]
    names = [SHE[e][0] for e in Sh]
    for taus, v in vals.items():
        tag = ','.join('%s=%d' % (n_, t) for n_, t in zip(names, taus)) or '-'
        tal['c=%d shared=[%s] tau=[%s] v-2=%s' % (c, ','.join(names), tag, round(v - 2, 3))] += 1
summary = collections.defaultdict(collections.Counter)
for kk, n in tal.items():
    head, val = kk.rsplit(' v-2=', 1)
    summary[head][val] += n
with open(sys.argv[2], 'w') as fh:
    fh.write('# command: python3 %s\n# chirotopes %d, distinct (cycle, iota, D) patterns %d\n' % (' '.join(ARGV), len(CH), len(cache)))
    fh.write('# per (c, shared edges on the cycle, tau): distribution of local value - 2 over chirotopes\n')
    for head in sorted(summary):
        fh.write('%s :: %s\n' % (head, dict(sorted(summary[head].items()))))
json.dump({repr(k): {repr(t): v for t, v in vals.items()} for k, vals in cache.items()}, open(sys.argv[1], 'w'))
print(open(sys.argv[2]).read()[:9000])
