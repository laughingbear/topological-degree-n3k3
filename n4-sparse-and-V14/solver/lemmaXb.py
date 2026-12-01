# lead: general X (adjacent vertices allowed, still X disjoint from {y-1,y,y+1}):  w + w^X <= V-3-blocks(X) ?
import itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pat import Enc
def sat(V, X, K):
    E = Enc(V); P0, M0 = E.fan(0, (), 1); P1, M1 = E.fan(0, tuple(X), 1)
    lits = P0 + P1 + [-m for m in M0 + M1]; bound = K + len(M0) + len(M1)
    if bound > len(lits): return False
    cnf = CardEnc.atleast(lits=lits, bound=bound, top_id=E.n, encoding=EncType.totalizer); E.cl += cnf.clauses
    s = Cadical153(bootstrap_with=E.cl); r = s.solve(); s.delete(); return r
for V in (8, 9, 10, 11):
    cand = list(range(2, V - 1)); n = bad = tight = 0
    for k in range(1, len(cand) + 1):
        for X in itertools.combinations(cand, k):
            blocks = 1 + sum(X[i + 1] - X[i] > 1 for i in range(k - 1)); n += 1
            bad += sat(V, X, V - 2 - blocks); tight += sat(V, X, V - 3 - blocks)
    print(f'V={V}: all X disjoint from y, y+-1: {n} sets; "w + w^X >= V-2-blocks" satisfiable: {bad}; "= V-3-blocks" attainable: {tight}', flush=True)
