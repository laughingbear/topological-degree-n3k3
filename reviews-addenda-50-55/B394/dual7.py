# Lemma used in the hand proof: on 7 elements (rank 5), the relations whose triple A avoids a fixed element z imply all 35 relations.
import itertools, sys
from pysat.solvers import Solver
from lib import psign, relations
n = 7; keys = list(itertools.combinations(range(n), 5)); var = {t: i+1 for i, t in enumerate(keys)}; cnt = [len(keys)]
def new(): cnt[0] += 1; return cnt[0]
def lit(seq): return psign(seq) * var[tuple(sorted(seq))]
for z in range(n):
    cl = []; viol = []
    for A, X in relations(n):
        x1, x2, x3, x4 = X; ts = []
        for (p, q), sg in ((((x1, x2), (x3, x4)), 1), (((x1, x3), (x2, x4)), -1), (((x1, x4), (x2, x3)), 1)):
            l1, l2 = lit(A + p), lit(A + q); t = new(); cl.extend([[-t, -l1, l2], [-t, l1, -l2], [t, l1, l2], [t, -l1, -l2]]); ts.append(sg * t)
        if z not in A: cl.extend([ts, [-x for x in ts]])
        else:
            w = new(); viol.append(w); t1, t2, t3 = ts; cl.extend([[-w, -t1, t2], [-w, t1, -t2], [-w, -t2, t3], [-w, t2, -t3]])
    cl.append(viol)
    with Solver(name='cadical153', bootstrap_with=cl) as S: print("z =", z, ": relations with z not in A hold (", 35 - len(viol), ") and one with z in A fails (", len(viol), "):", "SAT" if S.solve() else "UNSAT")
