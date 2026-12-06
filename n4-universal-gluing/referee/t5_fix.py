# t5_fix.py -- FIX range of the fixed model in family G, scanned over the FULL possible range (-nfix..nfix), with two solvers, at two label
# sizes, by the referee's encoder. The fixed model: points F = F_U, GP relations (pair meeting U) inside F, the slots on edges with both ends in F.
# Also the exact min and max of FIX. Usage: python3 -I t5_fix.py OUT.json U V1 V2 ...
import sys, json, itertools
sys.path.insert(0, '/home/claude/ref'); import refenc
from pysat.solvers import Solver
from pysat.card import ITotalizer
out = sys.argv[1]; U = tuple(int(x) for x in sys.argv[2].split(',')); R = {'U': U}
for V in [int(x) for x in sys.argv[3:]]:
    F = sorted(refenc.fixed_block(V, U)); Fs = set(F)
    start = [x for x in F if (x - 1) % V not in Fs]; a0 = start[0]; block = [(a0 + i) % V for i in range(len(F))]; fix_edges = block[:-1]
    E = refenc.RefEnc(V); E.window_relations(Fs, set(U), with_R=False, with_GP=True)
    fs = []
    for e in fix_edges:
        for i, u in enumerate(U):
            if e % V in E.fan_slots(u): fs.append(E.slot(u, e % V, set(U[:i])))
    n = len(fs); neg = [l for (p, m) in fs for l in (-p, m)]
    pos = [-l for l in neg]
    tot = ITotalizer(lits=neg, ubound=len(neg), top_id=E.n); tot2 = ITotalizer(lits=pos, ubound=len(pos), top_id=tot.top_id)
    # pysat's totalizer is one-directional (negating rhs[k] = 'at most k'), so 'at least' is encoded as 'at most' on the negated literals.
    for solver in ('cadical195', 'glucose4', 'minisat22'):
        S = Solver(name=solver, bootstrap_with=E.cl + tot.cnf.clauses + tot2.cnf.clauses); sat = {}
        for f in range(-n, n + 1):
            # FIX = sum = #p - #m = n - #neg_true.  FIX = f <=> #neg_true <= n - f  and  #pos_true <= n + f
            k = n - f; k2 = n + f
            a = ([-tot.rhs[k]] if k < len(neg) else []) + ([-tot2.rhs[k2]] if k2 < len(pos) else [])
            sat[f] = S.solve(assumptions=a)
        S.delete()
        R[f'V{V}/{solver}'] = {'nfix_slots': n, 'feasible_FIX': sorted(f for f, v in sat.items() if v), 'nGP': E.nGP}
        print(V, solver, R[f'V{V}/{solver}'], flush=True)
json.dump(R, open(out, 'w'), indent=1)
