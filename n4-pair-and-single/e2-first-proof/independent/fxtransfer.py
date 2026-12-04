# fxtransfer.py -- P46/P47 (2026-12-03): the "transfer relaxation" for rule E's second unit.
# U = (0,1,t), odd V, ordering (0,1,t), fan side +1. F7 = {y-1,y,x,x+1,t-1,t,t+1} = {V-1,0,1,2,t-1,t,t+1}.
# Relations kept: (R) on five-sets meeting U and three-term GP relations whose pair meets U, but ONLY those lying inside
# F7 u {j, j+1} for some j (one consecutive pair of points at a time). Demands: w_t^{0,1} >= b and w_0 + w_1^{0} >= 2b - 4.
# Expected (rule E): UNSAT iff both free arcs (t-2, V-t-1) are even and >= 4.
# Usage: python3 fxtransfer.py 19        (runs t = 3 .. (V+1)/2, two solvers)
import itertools, sys, json
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import refenc as rf
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def build(V, t):
    b = (V - 3) // 2; U = (0, 1, t); Us = set(U); N = (0, 1)
    F = {V - 1, 0, 1, 2, t - 1, t, t + 1}
    E = rf.Ref(V); done5 = set(); done6 = set()
    for j in range(V):
        P = sorted(F | {j, (j + 1) % V})
        for Q in itertools.combinations(P, 5):
            if Q in done5 or not set(Q) & Us: continue
            done5.add(Q); E.add_R(Q)
        for six in itertools.combinations(P, 6):
            if six in done6: continue
            done6.add(six)
            for pr in itertools.combinations(six, 2):
                if set(pr) & Us: E.add(E.GP_clauses(six, pr))
    for terms, K in (([(t, N, j) for j in rf.fan_slots(V, t)], b),
                     ([(0, (), j) for j in rf.fan_slots(V, 0)] + [(1, (0,), j) for j in rf.fan_slots(V, 1)], 2 * b - 4)):
        L, m = E.count_lits(terms)
        c = CardEnc.atleast(lits=L, bound=K + m, top_id=E.nv, encoding=EncType.seqcounter)
        E.nv = max(E.nv, c.nv); E.cl += c.clauses
    return E

def decide(V, t):
    E = build(V, t); res = {}
    for nm in ('cadical195', 'glucose4'):
        with Solver(name=nm, bootstrap_with=E.cl) as S: res[nm] = 'SAT' if S.solve() else 'UNSAT'
    assert len(set(res.values())) == 1, res
    return res['cadical195']

if __name__ == '__main__':
    V = int(sys.argv[1])
    for t in range(3, (V + 1) // 2 + 1):
        a1, a2 = t - 2, V - t - 1
        pred = 'UNSAT' if (a1 % 2 == 0 and a2 % 2 == 0 and min(a1, a2) >= 4) else 'SAT'
        r = decide(V, t)
        print(json.dumps({'V': V, 't': t, 'arcs': [a1, a2], 'result': r, 'ruleE_predicts': pred, 'match': r == pred}), flush=True)
