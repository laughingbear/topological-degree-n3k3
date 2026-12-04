
# r8_direct.py -- referee: exact maximum of S on the full T8 instance, whole cycle, no chain. usage: r8_direct.py out.jsonl V[:z1,z2,...] ...
# For each (V,z): one CNF; SAT at K = expected max (model re-scored and checked against every T8 relation by the solver-free evaluator),
# UNSAT at K+1 (and K+2). expected = law-3 for V>=13, law-2 at V=11; the script also searches upward/downward if the expectation is wrong.
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import ref2
out = sys.argv[1]
for spec in sys.argv[2:]:
    V = int(spec.split(':')[0]); zs = [int(x) for x in spec.split(':')[1].split(',')] if ':' in spec else list(range(5, V - 4))
    for z in zs:
        t0 = time.time(); U = (0, 1, z, z + 1); b = (V - 3) // 2; law = 4 * b - 6; E, S, cnt, ns = ref2.full_instance(V, U, 'cadical153'); tb = round(time.time() - t0, 1)
        rels = ref2.t8_relations(V, U)
        def sat(K):
            if not S.solve(assumptions=[cnt[K + ns]]): return None
            mdl = S.get_model(); chi = {T: 1 for T in itertools.combinations(range(V), 4)}
            for T, v in E.vid.items(): chi[T] = 1 if mdl[v-1] > 0 else -1
            val = ref2.order_sum(chi, V, U); assert val >= K and all(ref2.rel_ok(chi, r) for r in rels); return val
        K = law - 4; best = None
        while True:
            v = sat(K)
            if v is None: break
            best = v; K = v + 1
        r = dict(V=V, z=z, n=z-4, m=V-z-4, law=law, max=best, max_minus_law=best - law, unsat_at=K, sat_at_law_minus_2=(best >= law - 2),
                 nvars=E.nv, nclauses=len(E.cl), nrel=len(rels), nslots=ns, build_s=tb, sec=round(time.time() - t0, 1))
        S.delete(); open(out, 'a').write(json.dumps(r) + '\n'); print(json.dumps(r), flush=True)
