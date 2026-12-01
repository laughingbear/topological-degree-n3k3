# Lemma X, pattern-only, ALL sparse X: is  w_y(C) + w_y(C^(X)) + |X| >= V-2  satisfiable?  (and tightness: >= V-3)
import itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pat import Enc
def sat(V, X, K, side=1):
    E = Enc(V); P0, M0 = E.fan(0, (), side); P1, M1 = E.fan(0, tuple(X), side)
    lits = P0 + P1 + [-m for m in M0 + M1]; bound = K - len(X) + len(M0) + len(M1)
    if bound > len(lits): return False
    if bound <= 0: return True
    cnf = CardEnc.atleast(lits=lits, bound=bound, top_id=E.n, encoding=EncType.totalizer); E.cl += cnf.clauses
    s = Cadical153(bootstrap_with=E.cl); r = s.solve(); s.delete(); return r
for V in (int(a) for a in sys.argv[1:]):
    cand = list(range(2, V - 1)); n = bad = tight = 0; nadj = badadj = 0
    for k in range(1, len(cand) + 1):
        for X in itertools.combinations(cand, k):
            sparse = all(X[i + 1] - X[i] >= 2 for i in range(k - 1))
            if sparse:
                n += 1
                for side in (1, -1): bad += sat(V, X, V - 2, side)
                tight += sat(V, X, V - 3)
            elif k <= 3:
                nadj += 1; badadj += sat(V, X, V - 2)
    print(f'V={V}: sparse X not adjacent to y: {n} sets; "w + w^X + |X| >= V-2" satisfiable (either fan): {bad}; "= V-3" attainable: {tight} | control, X with an adjacent pair (|X|<=3): {nadj} sets, bound broken in {badadj}', flush=True)
