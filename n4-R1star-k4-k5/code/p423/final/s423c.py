"""s423c.py -- P423 S3: totals of the N = 12 phase-2 parts.  usage: python s423c.py [N] [P]   (cwd work/p423)  -> out/s423c_N.log"""
import sys, json, collections
from fractions import Fraction as Fr
N = int(sys.argv[1]) if len(sys.argv) > 1 else 12; P = int(sys.argv[2]) if len(sys.argv) > 2 else 4
sys.path.insert(0, '.'); from b422 import Bn
B = Bn(N - 1); hard = json.load(open('out/t423_%d_hard.json' % N)); NT = len(hard)
L = open('out/s423c_%d.log' % N, 'w')
def log(*a):
    s = ' '.join(map(str, a)); print(s); L.write(s + '\n')
log('# command: python s423c.py %d %d   (cwd work/p423)' % (N, P))
seen = collections.Counter(); chi = calls = bad = 0; worst = None; byU = collections.defaultdict(lambda: [0, 0, None])
for R in range(P):
    for ln in open('out/t423c_%d_part%d.jsonl' % (N, R)):
        if not ln.endswith('\n'): continue
        d = json.loads(ln); k = d['k']; seen[k] += 1
        assert k % P == R
        chi += d['chi']; calls += d['calls']; bad += d['bad']; U = sum(hard[k])
        b = byU[U]; b[0] += 1; b[1] += d['chi']
        if d['max'] is not None:
            m = Fr(d['max'])
            if b[2] is None or m > b[2]: b[2] = m
            if worst is None or m > worst[0]: worst = (m, d['mask'], d['U'], k)
missing = [k for k in range(NT) if seen[k] == 0]; dup = [k for k, c in seen.items() if c > 1]
log('N = %d, B(n) = %d: hard tables %d; done %d; missing %d; done twice %d' % (N, B, NT, len(seen), len(missing), len(dup)))
log('certificate classes %d (solver calls %d); failures (bound > B) %d' % (chi, calls, bad))
log('max exact LP bound %s on chi %s (U %s, table index %s)' % worst if worst else 'no bound')
for U in sorted(byU): log('  U %d: tables %d, classes %d, max bound %s' % (U, byU[U][0], byU[U][1], byU[U][2]))
log('VERDICT: (E_LP) holds on every chirotope with a hard table at N = %d' % N if not missing and not dup and bad == 0 and worst and worst[0] <= B
    else 'VERDICT: NOT COMPLETE OR FAILED (see above)')
