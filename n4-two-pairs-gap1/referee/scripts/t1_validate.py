# t1_validate.py -- validate ref.py's CNF against the pure-Python semantics, and compare with the authors' tp.py on exact maxima.
# (a) models returned by the solver satisfy every T7 relation and have the claimed slot values (semantic evaluator);
# (b) point tests: complete bracket assignments (solver models with 0-3 random flips) -- CNF satisfiable under the full assignment
#     iff the evaluator says all relations hold; slot variables forced to the evaluator's values;
# (c) slot bookkeeping of section 2; (d) exact max of S, FIX, ARC at small V (ref encoder, CryptoMiniSat) vs p115_gap1.jsonl.
import sys, json, random, itertools, time
import ref
out = {}; rng = random.Random(1)
U = ref.U_DEFAULT

def sets(V):
    fe = [(V - 1) % V, 0, 1, 2, 3, 4]; ae = list(range(5, V - 1))
    return fe, ae

# (c) bookkeeping
bk = {}
for V in range(11, 41, 2):
    fe, ae = sets(V); m = V - 7; b = (V - 3) // 2
    F = ref.fixed_points(V, U); assert F == {V - 1, 0, 1, 2, 3, 4, 5}
    fix = [(u, j) for u in U for j in ref.fan_edges(V, u) if j in fe]; arc = [(u, j) for u in U for j in ref.fan_edges(V, u) if j in ae]
    allv = [(u, j) for u in U for j in ref.fan_edges(V, u)]
    assert sorted(fix + arc) == sorted(allv) and len(allv) == 4 * (V - 4)
    assert len(fix) == 10 and len(arc) == 4 * m + 2
    assert sorted(fix) == sorted([(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (3, V - 1), (3, 0), (4, V - 1), (4, 0), (4, 1)])
    per = {j: sorted(u for (u, jj) in arc if jj == j) for j in ae}
    assert per[5] == [0, 1, 3] and per[V - 2] == [1, 3, 4] and all(per[j] == [0, 1, 3, 4] for j in range(6, V - 2))
    for (u, j) in fix:
        assert set(x for t in ref.slot_tuples(V, u, j) for x in t) <= F                      # FIX reads only F7
    for (u, j) in arc:
        assert set(x for t in ref.slot_tuples(V, u, j) for x in t) <= F | {j, j + 1}         # slot on edge j reads F7 + {j, j+1}
    assert 2 * m == 4 * b - 8 == (4 * b - 6) - 2
    bk[V] = [len(fix), len(arc)]
out['bookkeeping_V11_39'] = 'ok'; print('bookkeeping ok', flush=True)

def check_model(V, I, slots, model):
    chi = I.chi_of(model); S = ref.Sem(V, U, chi)
    for j in range(V): assert S.rel_ok(I.F | {j, (j + 1) % V})
    tot = 0
    for (u, j), (p, m) in slots.items():
        v = S.slot(u, j); assert (model[p], model[m]) == (v == 1, v == -1); tot += v
    return tot, chi

res = {}
for V in (11, 13, 15):
    t0 = time.time(); I, slots = ref.T7(V); fe, ae = sets(V)
    fs = [slots[k] for k in slots if k[1] in fe]; asl = [slots[k] for k in slots if k[1] in ae]
    geT, _ = I.counter(list(slots.values())); geF, _ = I.counter(fs); geA, _ = I.counter(asl)
    S = ref.make(I.cnf, 'cms'); b = (V - 3) // 2; law = 4 * b - 6; m = V - 7
    def mx(ge, start):
        K = start
        while True:
            a = ge(K)
            if a is not None and S.solve(a): return K
            K -= 1
    tot = mx(geT, law + 1); semtot, chi = check_model(V, I, slots, S.model); assert semtot == tot
    fmax = mx(geF, 10); amax = mx(geA, len(asl))
    prof = {f: mx(lambda K, f=f: (None if geA(K) is None else geF(f) + geA(K)), amax) for f in (2, 1, 0)}
    res[V] = dict(total=tot, law=law, FIXmax=fmax, ARCmax=amax, prof=prof, sec=round(time.time() - t0, 1)); print(V, res[V], flush=True)
    # (b) point tests
    if V <= 13:
        keys = sorted(I.bv, key=sorted); agree = 0; nsat = 0
        base = [chi]
        for _ in range(30):                     # more solutions: random phase via random unit assumptions
            a = [rng.choice((1, -1)) * I.bv[k] for k in rng.sample(keys, 6)]
            if S.solve(a): base.append(I.chi_of(S.model))
        for trial in range(400):
            c = dict(rng.choice(base))
            for k in rng.sample(sorted(c), rng.choice((0, 1, 1, 2, 3))): c[k] = -c[k]
            sem = ref.Sem(V, U, c); ok = all(sem.rel_ok(I.F | {j, (j + 1) % V}) for j in range(V))
            ass = [I.bv[frozenset(k)] * v for k, v in c.items()]
            sat = S.solve(ass); assert sat == ok, (V, trial)
            if sat:
                nsat += 1
                for (u, j), (p, mm) in slots.items():
                    v = sem.slot(u, j); assert (S.model[p], S.model[mm]) == (v == 1, v == -1)
            agree += 1
        res[V]['point_tests'] = agree; res[V]['point_tests_sat'] = nsat; print(V, 'point tests agree', agree, 'of which sat', nsat, flush=True)
out['exact'] = res
# compare with the authors' log
log = {}
for line in open(sys.argv[2]):
    if line.strip(): r = json.loads(line); log[r['V']] = r
cmp = {}
for V in res:
    L = log[V]; cmp[V] = (res[V]['total'] == L['total'] and res[V]['FIXmax'] == L['FIXmax'] and res[V]['ARCmax'] == L['ARCmax']
                          and all(res[V]['prof'][f] == L['profile'][str(f)] for f in (2, 1, 0)))
out['agrees_with_p115_gap1'] = cmp; print('agrees with p115_gap1.jsonl:', cmp)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
