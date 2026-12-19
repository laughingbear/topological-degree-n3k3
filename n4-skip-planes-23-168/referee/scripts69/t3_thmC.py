import sys, random, json
from r69 import *
from band import band
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
rows = []; cnt = 0; viol = []
for V in range(8, 21, 2):
    for it in range(N):
        fac = rng.choice([0.7, 1.0, 1.5, 2.0]); K = rng.choice([0, 1, 2, 3, 4]); amp = rng.choice([0.1, 0.3, 0.5])
        P = band(V, rng, fac, K, amp, jit=rng.choice([0, 0.05, 0.15]))
        try:
            A, B = AB_counts(P)
            if sum(B): continue
            R = full(P, rng); U = altQ(P); h = hemisphere(U)[0]
        except Degenerate: continue
        cnt += 1
        x, z, wt = abs(R['x']), R['z'], R['wt']
        rows.append((V, R['x'], R['y'], z, wt, R['x2'], R['y2'], h is not None))
        if abs(z) > 4*V or x > V*V/4 + 2*V or h is None: viol.append(rows[-1])
print('B==0 even-V band polygons tested:', cnt, 'violations (|z|>4V or x>V^2/4+2V or U not in hemisphere):', viol)
import collections
by = collections.defaultdict(list)
for r in rows: by[r[0]].append(r)
for V in sorted(by):
    L = by[V]
    print(V, len(L), 'max|x|', max(abs(r[1]) for r in L), 'V^2/4', V*V/4, 'max|y|', max(abs(r[2]) for r in L), 'max|z|', max(abs(r[3]) for r in L),
          'z range', (min(r[3] for r in L), max(r[3] for r in L)), 'wt range', (min(r[4] for r in L), max(r[4] for r in L)),
          'max|x2|', max(abs(r[5]) for r in L), 'max|y2|', max(abs(r[6]) for r in L))
json.dump(rows, open(f't3_rows_{sys.argv[1]}.json', 'w'))
