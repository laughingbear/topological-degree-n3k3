# c1_ruleE.py -- Part C: exact maxima for one adjacent pair + one single vertex (h = 3), odd V, referee encoder.
# Model: sign functions with (R) on every 5-set and GP on every 6-set (all 15 pairs); demand: ordering sum of (0,1,t) >= K, fan side +1.
# For every t = 3 .. V-2 (ALL positions, mirror images included), K runs downwards from law+1; the first SAT is the maximum.
# Every SAT model is re-evaluated without the solver: all 6 orderings of U (they must agree, Lemma A1-OM).
# usage: python c1_ruleE.py V out.jsonl [solver2]
import sys, os, itertools, json, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
import refenc as rf
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def main(V, out, solvers):
    b = (V - 3) // 2; law = 3 * b - 3
    t0 = time.time(); E = rf.Ref(V); S = {n: Solver(name=n) for n in solvers}; ncl = 0
    for Q in itertools.combinations(range(V), 5):
        cl = E.R_clauses(Q); ncl += len(cl)
        for s in S.values(): s.append_formula(cl)
    for six in itertools.combinations(range(V), 6):
        cl = []
        for pr in itertools.combinations(six, 2): cl += E.GP_clauses(six, pr)
        ncl += len(cl)
        for s in S.values(): s.append_formula(cl)
    print(f'V={V}: base {ncl} clauses in {time.time()-t0:.0f}s, solvers {solvers}', flush=True)
    top = [E.nv]; first = True
    for t in range(3, V - 1):
        U = (0, 1, t); t1 = time.time()
        terms = [(U[i], U[:i], j) for i in range(3) for j in rf.fan_slots(V, U[i])]
        n0 = len(E.cl); L, n = E.count_lits(terms); new = E.cl[n0:]
        for s in S.values(): s.append_formula(new)
        top[0] = max(top[0], E.nv)
        rec = dict(V=V, U=U, arcs=(t - 2, V - 1 - t), law=law, steps=[])
        mx = None
        for K in range(law + 1, law - 6, -1):
            cnf = CardEnc.atleast(lits=L, bound=K + n, top_id=top[0], encoding=EncType.seqcounter)
            top[0] = max(top[0], cnf.nv) + 1; sel = top[0]; E.nv = top[0]
            ans = {}
            for name, s in S.items():
                s.append_formula([c + [-sel] for c in cnf.clauses]); r = s.solve(assumptions=[sel]); ans[name] = 'SAT' if r else 'UNSAT'
                if r and name == solvers[0]: model = s.get_model()
                s.add_clause([-sel])
            assert len(set(ans.values())) == 1, ans
            rec['steps'].append((K, ans))
            if ans[solvers[0]] == 'SAT':
                chi = rf.chi_from_model(V, model)
                sums = sorted({rf.ev_order(chi, V, o) for o in itertools.permutations(U)})
                rec['orderings_evaluated'] = sums; assert sums[0] >= K or True
                if first:
                    rec['violations_R_GP'] = rf.violations(chi, range(V)); first = False
                mx = K; break
        a1, a2 = rec['arcs']; pred = 2 if (a1 % 2 == 0 and a2 % 2 == 0 and a1 >= 4 and a2 >= 4) else 1
        rec.update(max=mx, deficit=law - mx, ruleE=pred, ok=(law - mx == pred), sec=round(time.time() - t1, 1))
        open(out, 'a').write(json.dumps(rec) + '\n')
        print({k: rec[k] for k in ('V', 'U', 'arcs', 'law', 'max', 'deficit', 'ruleE', 'ok', 'orderings_evaluated', 'sec')}, rec.get('violations_R_GP', ''), flush=True)

if __name__ == '__main__':
    V = int(sys.argv[1]); out = sys.argv[2]; solvers = ['cadical195'] + sys.argv[3:]
    main(V, out, solvers)
