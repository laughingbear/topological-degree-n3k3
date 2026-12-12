"""P368: cross-check check368.py's primitives against the referee's reflib8 (crossing pairs, iota, face cycles of every conflict
pair's two faces) on stored states.  usage: python3 cross368.py STATES.json [...]"""
import sys, os, json, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'referee-batch8', 'referee-batch8-2026-12-11'))
import reflib8 as R
import check368 as C
tally = collections.Counter()
for fn in sys.argv[1:]:
    for st in C.load_states(fn):
        g = [tuple(Fr(x) for x in v) for v in st['g']]
        N = len(g)
        mine = {(i, j) for i in range(1, N) for j in range(i + 2, N) if C.crosses(g, (i, j))}
        tally['states'] += 1
        tally['crossing-pair sets agree'] += mine == R.crossing_pairs(g)
        tally['iota agree on all pairs'] += all(C.iota(g, i, j) == R.iota(g, i, j) for i in range(1, N) for j in range(i + 2, N))
        cps, _ = C.conflict_pairs(g)
        for (kind, s, t) in cps:
            faces, Q = C.faces_of(kind, s, t)
            for (a, b, _, _) in faces:
                T = [a - 1, a, a + 1, b - 1, b, b + 1]
                c1 = C.face_cycle(g, T)
                c2 = [frozenset(e) for e in R.cycle_from_path(g, T)]
                m = len(c1)
                same = any(c2 == [c1[(r + d * x) % m] for x in range(m)] for r in range(m) for d in (1, -1))
                tally['face cycles agree (as cyclic sequences)'] += same
                tally['faces compared'] += 1
print(dict(tally))
