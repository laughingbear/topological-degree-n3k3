# direct7b.py -- P120. Every kept case of both levels on REAL transfer instances (no chain), V = 11, 13, 15, 17:
# cube + FIX >= LEVEL  =>  exact ARC <= 2m - LEVEL (m = V - 7). (The direct attack S >= law - 1 is in the referee's t6_attack.py.)
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chaingen as G
from pysat.solvers import Solver
from pysat.card import ITotalizer
out = sys.argv[1]; U = (0, 1, 3, 4); R = {'checks': 0, 'violations': 0, 'infeasible': 0, 'attained': 0}
L1 = json.load(open('logs/p120_level1_merged.json'))['cases']; L2 = json.load(open('logs/p120_level2_merged.json'))['cases']
for Vr in (11, 13, 15, 17):
    sh = G.Shape(Vr, U); E = tp.build(Vr, U, 'transfer'); T_ = E.terms(); fe = set(sh.fix_edges)
    Fs = [E.slot(u, j) for (u, j) in T_ if j in fe]; A = [E.slot(u, j) for (u, j) in T_ if j not in fe]
    fn = [l for p, m in Fs for l in (-p, m)]; an = [l for p, m in A for l in (-p, m)]
    ft = ITotalizer(lits=fn, ubound=len(fn), top_id=E.nv); at = ITotalizer(lits=an, ubound=len(an), top_id=ft.top_id)
    S = Solver(name='glucose4', bootstrap_with=E.cl + ft.cnf.clauses + at.cnf.clauses); m = Vr - 7
    fge = lambda f: [-ft.rhs[len(fn) - (f + len(Fs))]]; age = lambda K: [-at.rhs[len(an) - (K + len(A))]]
    for LEVEL, cases in ((1, L1), (2, L2)):
        for c in cases:
            cl = [E.var([x % Vr for x in f]) * s for f, s in c['cube']]
            if not S.solve(assumptions=fge(LEVEL) + cl): R['infeasible'] += 1; continue
            R['checks'] += 1
            if S.solve(assumptions=fge(LEVEL) + cl + age(2 * m - LEVEL + 1)): R['violations'] += 1
            if S.solve(assumptions=fge(LEVEL) + cl + age(2 * m - LEVEL)): R['attained'] += 1
    S.delete()
json.dump(R, open(out, 'w'), indent=1); print(json.dumps(R))
