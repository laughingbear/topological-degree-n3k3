# t4_cover.py -- referee's re-derivation of the two covers, two ways.
# (A) SAT-FREE: depth-first enumeration (pure Python, constraint checked as soon as its last bracket is set) of EVERY sign function phi on
#     the 35 four-subsets of F7 that satisfies the T7 relations inside F7 ((R) on the 21 five-sets, GP on the (6-set, pair) with pair
#     meeting U).  FIX is evaluated from the definition (ref.Sem.slot).  For every phi with FIX >= LEVEL: some cube of the level's case
#     list must be contained in phi.  Also: max FIX over all phi (Lemma F without any solver), counts by FIX value, and per-case usage.
# (B) SAT: ref.Inst on F7 + FIX >= LEVEL + one blocking clause per cube must be UNSAT (CryptoMiniSat and MiniSat 2.2); and each case needed.
# Usage: python3 t4_cover.py out.json level1.json level2.json
import sys, json, itertools, time
import ref
t0 = time.time(); V = 11; U = ref.U_DEFAULT; F = sorted(ref.fixed_points(V, U)); assert F == [0, 1, 2, 3, 4, 5, 10]
FOURS = list(itertools.combinations(F, 4)); pos = {f: i for i, f in enumerate(FOURS)}; assert len(FOURS) == 35
def norm(f): return tuple(sorted(x % V for x in f))
levels = {1: json.load(open(sys.argv[2]))['cases'], 2: json.load(open(sys.argv[3]))['cases']}
cubes = {L: [[(pos[norm(f)], s) for f, s in c['cube']] for c in levels[L]] for L in levels}
# constraints, compiled once through the semantic evaluator ref.Sem into tables of allowed sign tuples (speed only)
def table(idx, pred):
    ok = set(); chi = {}; sem = ref.Sem(V, U, chi)
    for v in itertools.product((1, -1), repeat=len(idx)):
        for i, x in zip(idx, v): chi[FOURS[i]] = x
        if pred(sem): ok.add(v)
    return ok
cons = []
for Q in itertools.combinations(F, 5):
    assert set(Q) & set(U); idx = sorted(pos[norm(Q[:i] + Q[i + 1:])] for i in range(5)); cons.append((idx, table(idx, lambda s, Q=Q: s.R_ok(Q))))
nGP = 0
for six in itertools.combinations(F, 6):
    for pr in itertools.combinations(six, 2):
        if set(pr) & set(U):
            rest = [x for x in six if x not in pr]; idx = sorted({pos[norm(pr + pp)] for pp in itertools.combinations(rest, 2)}); assert len(idx) == 6
            cons.append((idx, table(idx, lambda s, six=six, pr=pr: s.GP_ok(six, pr)))); nGP += 1
by_last = [[] for _ in range(35)]
for idx, ok in cons: by_last[idx[-1]].append((idx, ok))
fixslots = [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (3, V - 1), (3, 0), (4, V - 1), (4, 0), (4, 1)]
slot_tab = []
for (u, j) in fixslots:
    idx = sorted({pos[norm(t)] for t in ref.slot_tuples(V, u, j)}); assert len(idx) == 4; tab = {}; chi = {}; sem = ref.Sem(V, U, chi)
    for v in itertools.product((1, -1), repeat=4):
        for i, x in zip(idx, v): chi[FOURS[i]] = x
        tab[v] = sem.slot(u, j)
    slot_tab.append((idx, tab))
count = 0; byfix = {}; uncovered = {1: 0, 2: 0}; first_unc = {}
vals = [0] * 35
def leaf():
    global count
    count += 1; fx = 0
    for (a, b, c, d), tab in slot_tab: fx += tab[(vals[a], vals[b], vals[c], vals[d])]
    byfix[fx] = byfix.get(fx, 0) + 1
    for L in (1, 2):
        if fx >= L:
            for cu in cubes[L]:
                for i, s in cu:
                    if vals[i] != s: break
                else: break
            else:
                uncovered[L] += 1; first_unc.setdefault(L, list(vals))
def dfs(i):
    if i == 35: leaf(); return
    for s in (1, -1):
        vals[i] = s
        for idx, ok in by_last[i]:
            if tuple(vals[k] for k in idx) not in ok: break
        else: dfs(i + 1)
sys.setrecursionlimit(10000); dfs(0)
res = {'A_satfree': {'n_R': 21, 'n_GP': nGP, 'phi_count': count, 'count_by_FIX': {str(k): byfix[k] for k in sorted(byfix)}, 'FIX_max': max(byfix),
                     'uncovered_level1': uncovered[1], 'uncovered_level2': uncovered[2],
                     'sec': round(time.time() - t0, 1)}}
print(json.dumps(res), flush=True)
# (B) SAT
B = {}
for name in ('cms', 'minisat22'):
    for L in (1, 2):
        I = ref.Inst(V); I.relations(I.F); fs = [I.slot(u, j) for (u, j) in fixslots]; ge, _ = I.counter(fs)
        var = [I.br(f) for f in FOURS]; sel = []
        for cu in cubes[L]:
            a = I.fresh(); sel.append(a); I.cnf.append([-a] + [-var[i] * s for i, s in cu])          # blocking clause under a selector
        S = ref.make(I.cnf, name)
        feas = S.solve(ge(L)); cov = not S.solve(ge(L) + sel)
        needed = all(S.solve(ge(L) + [a for a in sel if a != x]) for x in sel)
        nphi = None
        B['%s_level%d' % (name, L)] = {'hypothesis_feasible': feas, 'covered': cov, 'every_case_needed': needed, 'n_cases': len(sel)}
res['B_sat'] = B; res['sec'] = round(time.time() - t0, 1)
json.dump(res, open(sys.argv[1], 'w'), indent=1); print(json.dumps(res))
