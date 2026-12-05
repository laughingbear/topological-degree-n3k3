# gpcore.py -- P133 (2026-12-04, Fable 5.1): WHICH GP six-sets carry the growth loss? (R) on all 5-sets unconditionally (P132: (R) adds nothing to the
# sign patterns); every GP relation of a six-set is guarded by one selector per six-set. Ask "S >= T + 1" with all selectors on (must be UNSAT when T is the
# true maximum), read the UNSAT core, shrink it by deletion. Output: the six-sets in the core, described by (six & U, offsets of the free points).
# Usage: python3 gpcore.py out.json V U T
import sys, json, time, itertools
import tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
out, V, Us, T = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]); U = tuple(int(x) for x in Us.split(',')); t0 = time.time()
E = tp.Enc(V, U); E.relations(range(V), meetU=False, gp=False)        # (R) everywhere, no GP
sel = {}
for six in itertools.combinations(range(V), 6):
    if not set(six) & E.U: continue
    s = E.new(); sel[six] = s; n0 = len(E.cl)
    for pr in itertools.combinations(six, 2):
        if set(pr) & E.U: E.add_GP(six, pr)
    for i in range(n0, len(E.cl)): E.cl[i] = E.cl[i] + [-s]
Tm = E.terms(); L = []
for (u, j) in Tm: p, m = E.slot(u, j); L += [-p, m]
tot = ITotalizer(lits=L, ubound=len(L), top_id=E.nv); S = Solver(name='cadical195', bootstrap_with=E.cl + tot.cnf.clauses)
k = len(Tm) - (T + 1); assume = [-tot.rhs[k]]
r_all = S.solve(assumptions=assume + list(sel.values())); r_none = S.solve(assumptions=assume)
R = {'V': V, 'U': list(U), 'T': T, 'S_ge_T+1_all_GP': r_all, 'S_ge_T+1_no_GP': r_none, 'nsix': len(sel)}
if not r_all:
    S.solve(assumptions=assume + list(sel.values())); core0 = set(S.get_core() or [])
    cur = [six for six, s in sel.items() if s in core0]; R['core0'] = len(cur)
    for six in list(cur):
        trial = [x for x in cur if x != six]
        if not S.solve(assumptions=assume + [sel[x] for x in trial]): cur = trial
    def desc(six): return {'inU': [x for x in six if x in E.U], 'free': [x for x in six if x not in E.U]}
    R['minimal'] = [desc(s) for s in cur]; R['nminimal'] = len(cur)
    R['free_spreads'] = sorted(set(max(d['free']) - min(d['free']) for d in R['minimal'] if d['free']))
R['sec'] = round(time.time() - t0, 1); json.dump(R, open(out, 'w'), indent=1); print(json.dumps(R)[:3000])
