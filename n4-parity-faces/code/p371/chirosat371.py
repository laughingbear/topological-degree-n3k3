"""P371 control: random generic 6-vector configurations in R^3 -> chirotope (signs of the 20 3x3 determinants, triples in
itertools.combinations order).  Checks that every sampled chirotope lies in the enumerated list (3-term GP) and counts how many
distinct ones are hit (saturation towards 23,808 supports that the list is exactly the realisable set).
usage: python3 chirosat371.py SAMPLES SEED OUT.log"""
import sys, itertools
import numpy as np
n, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
TR = list(itertools.combinations(range(6), 3))
def sgnperm(p):
    p = list(p); s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
TI = {t: i for i, t in enumerate(TR)}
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
listed = set(np.nonzero(ok)[0].tolist())
rng = np.random.default_rng(seed)
hit = set(); bad = 0; tot = 0
for chunk in range(n // 20000 + 1):
    m = min(20000, n - chunk * 20000)
    if m <= 0: break
    G = rng.normal(size=(m, 6, 3))
    code = np.zeros(m, dtype=np.int64)
    for i, (a, b, c) in enumerate(TR):
        d = np.einsum('ij,ij->i', G[:, a], np.cross(G[:, b], G[:, c]))
        code |= ((d < 0).astype(np.int64) << i)
    for c in code.tolist():
        tot += 1
        if c not in listed: bad += 1
        hit.add(c)
txt = 'listed %d; sampled %d configurations; outside the list %d; distinct chirotopes hit %d' % (len(listed), tot, bad, len(hit))
open(out, 'w').write(txt + '\n'); print(txt)
