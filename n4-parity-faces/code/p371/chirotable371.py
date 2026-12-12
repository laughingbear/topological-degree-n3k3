"""P371: lookup table, from the exhaustive list of uniform rank-3 chirotopes on 6 labelled elements (see chiro6_371.py):
key = the face's 15-bit crossing pattern (bit i = i-th 4-subset of t0..t5 in itertools.combinations order is crossing),
value = the set of possible D_X * D_Y (D_X = chi(t3,t4,t5), D_Y = chi(t0,t1,t2)) over all chirotopes with that pattern.
A product forced to one value lets the sign law propagate between an X-kind and a Y-kind shared facet that are relation-neighbours.
usage: python3 chirotable371.py OUT.json"""
import sys, itertools, json, collections
import numpy as np
TR = list(itertools.combinations(range(6), 3)); TI = {t: i for i, t in enumerate(TR)}
def sgnperm(p):
    p = list(p); s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
M = 1 << 20
X = 1 - 2 * (((np.arange(M, dtype=np.uint32)[:, None] >> np.arange(20, dtype=np.uint32)) & 1).astype(np.int8))
def col(ch, a, b, c):
    t = tuple(sorted((a, b, c))); return sgnperm((a, b, c)) * ch[:, TI[t]]
ok = np.ones(M, dtype=bool)
for sg in range(6):
    rest = [x for x in range(6) if x != sg]
    for a, b, c, d in itertools.combinations(rest, 4):
        t1 = col(X, sg, a, b) * col(X, sg, c, d); t2 = -col(X, sg, a, c) * col(X, sg, b, d); t3 = col(X, sg, a, d) * col(X, sg, b, c)
        ok &= ~((t1 == t2) & (t2 == t3))
ch = X[ok]
Q4 = list(itertools.combinations(range(6), 4))
pat = np.zeros(len(ch), dtype=np.int64)
for i, (a, b, c, d) in enumerate(Q4):
    s0, s1, s2, s3 = col(ch, b, c, d), -col(ch, a, c, d), col(ch, a, b, d), -col(ch, a, b, c)
    cr = (s0 == s1) & (s1 == s2) & (s2 == s3)
    pat |= (cr.astype(np.int64) << i)
prod = col(ch, 3, 4, 5) * col(ch, 0, 1, 2)
table = collections.defaultdict(set)
for p, v in zip(pat.tolist(), prod.tolist()):
    table[p].add(v)
json.dump({str(p): sorted(v) for p, v in table.items()}, open(sys.argv[1], 'w'))
forced = sum(1 for v in table.values() if len(v) == 1)
print('chirotopes %d, crossing patterns %d, patterns with forced D_X*D_Y %d' % (len(ch), len(table), forced))
