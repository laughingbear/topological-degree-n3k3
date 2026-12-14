
"""t5.py -- P437 PH4 (post-hoc): inclusion-minimal label subsets T (|T| >= 6) of the 69 C_max N=9 masks on which
'all crossing dominoes of gamma inside T have sign +' is not an oriented-matroid lifting.  usage: python3 t5.py out.jsonl"""
import sys, os, json, itertools
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rlib22 as R, t3
from pysat.solvers import Solver
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.loads(open(HERE + '/data/freecmax22_N9.log').read().strip().splitlines()[0])
N = 9; sizes = Counter(); shapes = Counter(); nomin = 0
with open(sys.argv[1], 'w') as f:
    for e in d['free_list']:
        mask = int(e['m'], 16); ch = R.mask_to_chi(N, mask); C = R.Chiro(N, ch, cells=False)
        unsat = []
        for k in (6, 7, 8):
            for T in itertools.combinations(range(N), k):
                if any(set(u) <= set(T) for u in unsat): continue
                inside = [(p, S) for p, S in C.pairs.items() if set(S) <= set(T)]
                if len(inside) < 2: continue
                idx = {x: i for i, x in enumerate(T)}
                var, cl = t3.encode(k, R.restrict_chi(ch, list(T)))
                units = [[var[tuple(idx[x] for x in S)]] for p, S in inside]
                with Solver(name='cadical153', bootstrap_with=cl + units) as s: r = s.solve()
                if not r:
                    for nm in ('glucose4', 'minisat22'):
                        with Solver(name=nm, bootstrap_with=cl + units) as s2: assert s2.solve() is False
                    unsat.append(T)
        if not unsat: nomin += 1
        ms = min((len(T) for T in unsat), default=None); sizes[ms] += 1
        rec = {'mask': hex(mask), 'minimal_unsat': [{'T': T, 'pairs': sorted(p for p, S in C.pairs.items() if set(S) <= set(T))} for T in unsat]}
        for T in unsat:
            if len(T) == ms: shapes[(T, tuple(sorted(p for p, S in C.pairs.items() if set(S) <= set(T))))] += 1
        f.write(json.dumps(rec) + '\n')
print('PH4 masks', len(d['free_list']), '| smallest UNSAT |T| -> count', dict(sizes), '| masks with no proper UNSAT subset', nomin)
for (T, prs), c in shapes.most_common(8): print(' ', c, 'masks: T =', T, 'pairs', prs)
