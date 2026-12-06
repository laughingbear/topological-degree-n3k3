# t9_cover.py -- independent coverage check of the KEPT cases (from the package's verify_G*.json): for each level f, every sign vector phi on the
# 4-subsets of F that satisfies the GP relations inside F (pair meeting U) and has FIX = f contains the cube of at least one kept case.
#  * G2, G3, G4: solver-free, by enumerating all 2^{C(|F|,4)} sign vectors (2, 32, 32768) with the referee's evaluation of relations and slots;
#  * G5 (2^35): SAT with the referee's encoder, two solvers -- UNSAT of "FIX = f and no kept cube" for each level.
# Also reports the FIX histogram (solver-free) for G3/G4 and the kept-case count per level.
import sys, json, itertools
sys.path.insert(0, '/home/claude/ref'); import refenc
from pysat.solvers import Solver
from pysat.card import ITotalizer
VERIFY = '/home/claude/ug-pkg/ug-review-2026-12-04/verify'
def shape(V, U):
    F = sorted(refenc.fixed_block(V, U)); Fs = set(F)
    a0 = [x for x in F if (x - 1) % V not in Fs][0]; block = [(a0 + i) % V for i in range(len(F))]
    return F, Fs, block[:-1]
def fixed_slot_specs(V, U, fix_edges):
    E = refenc.RefEnc(V); sp = []
    for e in fix_edges:
        for i, u in enumerate(U):
            if e % V in E.fan_slots(u): sp.append((u, e % V, set(U[:i])))
    return sp
def gp_patterns_inside_F(V, U, F):
    """list of GP relations inside F as lists of 6 (4-set, sign) literals forming the forbidden pattern family"""
    rels = []
    for six in itertools.combinations(F, 6):
        for pair in itertools.combinations(six, 2):
            if not set(pair) & set(U): continue
            s1, s2 = pair; a, b, c, d = [x for x in six if x not in pair]
            def L(x, y):
                T = (s1, s2, x, y); return (tuple(sorted(T)), refenc.perm_sign(T))
            rels.append([L(a, b), L(c, d), L(a, c), L(b, d), L(a, d), L(b, c)])
    return rels
def slot_val(V, u, j, N, chi):
    def val(T):
        T = [x % V for x in T]; return refenc.perm_sign(T) * (-1) ** len(set(T) & N) * chi[tuple(sorted(T))]
    g = val((u - 1, u, j, j + 1)); h = val((u + 1, u, j, j + 1)); r0 = val((u - 1, u, u + 1, j)); r1 = val((u - 1, u, u + 1, j + 1))
    return 1 if (g > 0 and h < 0 and r0 > 0 and r1 < 0) else (-1 if (g < 0 and h > 0 and r0 < 0 and r1 > 0) else 0)
out = {}
V = 25
for name, U in (('G2', (0, 1)), ('G3', (0, 1, 2)), ('G4', (0, 1, 2, 3))):
    F, Fs, fix_edges = shape(V, U); fours = list(itertools.combinations(F, 4)); rels = gp_patterns_inside_F(V, U, F); specs = fixed_slot_specs(V, U, fix_edges)
    kept = json.load(open(f'{VERIFY}/verify_{name}.json'))['kept_cases']
    kept = {int(f): [[(tuple(sorted(x % V for x in fq)), s) for fq, s in c['cube']] for c in cs] for f, cs in kept.items()}
    hist = {}; uncovered = {}; nsat = 0
    for signs in itertools.product((1, -1), repeat=len(fours)):
        chi = dict(zip(fours, signs))
        ok = True
        for r in rels:
            v = [chi[S] * s for S, s in r]
            if v[0] * v[1] == -v[2] * v[3] == v[4] * v[5]: ok = False; break
        if not ok: continue
        nsat += 1; fix = sum(slot_val(V, u, j, N, chi) for u, j, N in specs); hist[fix] = hist.get(fix, 0) + 1
        if not any(all(chi[S] == s for S, s in cube) for cube in kept.get(fix, [])): uncovered[fix] = uncovered.get(fix, 0) + 1
    out[name] = {'nF': len(F), 'n_sign_vectors': 2 ** len(fours), 'satisfying_GP_inside_F': nsat, 'FIX_histogram': dict(sorted(hist.items())),
                 'kept_per_level': {f: len(c) for f, c in kept.items()}, 'uncovered_per_level': uncovered, 'all_covered': not uncovered}
    print(name, out[name], flush=True)
# G5 by SAT
U = (0, 1, 2, 3, 4); name = 'G5'; res = {}
for V in (21, 25):
    F, Fs, fix_edges = shape(V, U)
    kept = json.load(open(f'{VERIFY}/verify_{name}.json'))['kept_cases']
    kept = {int(f): [[(tuple(sorted(x % V for x in fq)), s) for fq, s in c['cube']] for c in cs] for f, cs in kept.items()}
    E = refenc.RefEnc(V); E.window_relations(Fs, set(U), with_R=False, with_GP=True)
    fs = [E.slot(u, j, N) for u, j, N in fixed_slot_specs(V, U, fix_edges)]; n = len(fs)
    neg = [l for (p, m) in fs for l in (-p, m)]; pos = [-l for l in neg]
    t1 = ITotalizer(lits=neg, ubound=len(neg), top_id=E.n); t2 = ITotalizer(lits=pos, ubound=len(pos), top_id=t1.top_id)
    for solver in ('cadical195', 'glucose4'):
        r = {}
        for f in range(-n, n + 1):
            S = Solver(name=solver, bootstrap_with=E.cl + t1.cnf.clauses + t2.cnf.clauses)
            for cube in kept.get(f, []): S.add_clause([-E.var(Sx) * s for Sx, s in cube])
            k = n - f; k2 = n + f; a = ([-t1.rhs[k]] if k < len(neg) else []) + ([-t2.rhs[k2]] if k2 < len(pos) else [])
            r[f] = 'covered' if not S.solve(assumptions=a) else ('UNCOVERED' if f in kept else 'feasible-and-NO-CASES')
            S.delete()
        res[f'V{V}/{solver}'] = {f: v for f, v in r.items() if v != 'covered'}; print(name, V, solver, 'levels not fully covered:', res[f'V{V}/{solver}'], flush=True)
out['G5'] = {'kept_per_level': {f: len(c) for f, c in kept.items()}, 'not_covered': res, 'all_covered': all(not v for v in res.values())}
json.dump(out, open('/home/claude/ref/logs/t9_cover.json', 'w'), indent=1); print('ALL COVERED:', all(out[k]['all_covered'] for k in out))
