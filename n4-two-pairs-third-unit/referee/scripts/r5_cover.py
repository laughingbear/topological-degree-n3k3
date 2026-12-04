
# r5_cover.py -- referee: two-level cover check from the cubes only. usage: r5_cover.py pkgdir out.json V z
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import ref2
pk, out, V, z = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); res = {}
for cl in ('2_3', '4_1', '1_4', '3_2'):
    t0 = time.time(); cases = json.load(open('%s/logs/prove4_%s.json' % (pk, cl)))['cases']
    M = ref2.Model(V, z, (), ref2.FIXE(V, z), solver='minisat22'); assert M.ns == 12; top = M.E.nv; sel = []
    for i, c in enumerate(cases):
        s = top + 1 + i; sel.append(s); M.S.add_clause([-s] + [-l for l in M.cube([(tuple(f), sg) for f, sg in c['cube']])])   # s -> cube does NOT hold
    k2 = [i for i, c in enumerate(cases) if c['k'] == 2]; arc = {a: [i for i, c in enumerate(cases) if c['arc'] == a] for a in (1, 2)}
    def checks(drop=None):
        A = lambda idx: [sel[i] for i in idx if i != drop]
        return (M.S.solve(assumptions=M.atleast(2) + A(range(len(cases)))),                       # FIX>=2 and no cube holds
                M.S.solve(assumptions=M.atleast(3) + A(set(k2) | set(arc[1]))),                   # FIX>=3, no k=2 cube, no arc-1 cube
                M.S.solve(assumptions=M.atleast(3) + A(set(k2) | set(arc[2]))))                   # FIX>=3, no k=2 cube, no arc-2 cube
    base = checks()
    # sanity: the solver can say SAT: FIX>=2 alone, FIX>=3 alone, and FIX>=4 must be UNSAT
    sanity = (M.S.solve(assumptions=M.atleast(2)), M.S.solve(assumptions=M.atleast(3)), M.S.solve(assumptions=M.atleast(4)))
    needed = [any(checks(drop=i)) for i in range(len(cases))]
    # weaker cover (what if level 3 only asked for ONE case): is the two-level form really needed?  FIX>=3 and no k=2 cube
    only_k2 = M.S.solve(assumptions=M.atleast(3) + [sel[i] for i in k2])
    res[cl] = dict(cases=len(cases), sat_level2=base[0], sat_level3_arc1=base[1], sat_level3_arc2=base[2], sanity_sat2_sat3_sat4=sanity,
                   cases_needed=sum(needed), not_needed=[i for i, x in enumerate(needed) if not x], fix3_without_k2_case_exists=only_k2, sec=round(time.time() - t0, 1))
    print(cl, json.dumps(res[cl]), flush=True); M.S.delete()
json.dump(dict(V=V, z=z, res=res), open(out, 'w'))
