# pattern-level SAT check of beta(y,X) from the DP model, for EVERY X not containing y (neighbours allowed), both fans
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'n4-sparse-and-V14', 'solver'))
import itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pat import Enc
from model import beta
def sat(V, X, K, side):
    E = Enc(V); P0, M0 = E.fan(0, (), side); P1, M1 = E.fan(0, tuple(X), side)
    lits = P0 + P1 + [-m for m in M0 + M1]; bound = K + len(M0) + len(M1)
    if bound > len(lits): return False
    if bound <= 0: return True
    cnf = CardEnc.atleast(lits=lits, bound=bound, top_id=E.n, encoding=EncType.totalizer); E.cl += cnf.clauses
    s = Cadical153(bootstrap_with=E.cl); r = s.solve(); s.delete(); return r
for V in (int(a) for a in sys.argv[1:]):
    n = bad = 0
    for k in range(0, V):
        for X in itertools.combinations(range(1, V), k):
            B = beta(V, set(X)); n += 1
            for side in (1, -1):
                if not (sat(V, X, B, side) and not sat(V, X, B + 1, side)): bad += 1
    print(f'V={V}: {n} sets X (all subsets of the other vertices); DP value = exact pattern maximum for both fans in all but {bad}', flush=True)
