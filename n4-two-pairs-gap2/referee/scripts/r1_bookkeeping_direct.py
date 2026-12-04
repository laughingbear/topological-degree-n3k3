# r1 -- own encoder: slot bookkeeping (item 2), Lemma F, cover (item 4), exact totals and profile (item 5), and the direct statement
# "cube + FIX >= 3 => ARC <= 2m-1" on full T8 instances (item 3) for all 22 cases.  Usage: python3 r1_bookkeeping_direct.py cover.json out.json V...
import sys, json, time, itertools
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from ref import *
cov = json.load(open(sys.argv[1])); out = sys.argv[2]; Vs = [int(v) for v in sys.argv[3:]]
cases = [[(tuple(f), s) for f, s in c['cube']] for c in cov['cases']]; RES = {}
BACK = 'minisat22'
for V in Vs:
    t0 = time.time(); R = Ref(V); R.transfer(); m = V - 8; b = (V - 3) // 2; law = 4 * b - 6; r = {}
    FS, AS, ALL = R.fix_slots(), R.arc_slots(), R.all_slots()
    # --- item 2: bookkeeping
    per_edge = {}
    for (u, j) in ALL: per_edge.setdefault(j, []).append(u)
    assert len(ALL) == 4 * (V - 4) and len(FS) == 14 and len(AS) == 4 * m + 2
    assert sorted(per_edge[6]) == [0, 1, 4] and sorted(per_edge[V - 2]) == [1, 4, 5]
    assert all(sorted(per_edge[j]) == [0, 1, 4, 5] for j in range(7, V - 2))
    assert {j: sorted(us) for j, us in per_edge.items() if j in (V-1, 0, 1, 2, 3, 4, 5)} == {V-1: [4, 5], 0: [4, 5], 1: [4, 5], 2: [0, 5], 3: [0, 1], 4: [0, 1], 5: [0, 1]}
    for (u, j) in ALL:
        A, pts = R.slot_lits(u, j); assert pts <= R.F8 | {j, (j + 1) % V}, (u, j, pts)
        if (u, j) in FS: assert pts <= R.F8
    # every slot bracket and every 4-set of F8 is constrained by a kept relation?  (report only)
    r['book'] = dict(slots=len(ALL), FIX=len(FS), ARC=len(AS), m=m, nR=len(R.doneR), nGP=len(R.doneG), nvar4=len(R.x))
    geF = R.weight_counter(FS); geA = R.weight_counter(AS); geT = R.weight_counter(ALL)
    S = Solver(name=BACK, bootstrap_with=R.cl)
    def check_model(expect=None):
        sv = R.evaluate(S.get_model()); f = sum(sv[s] for s in FS); a = sum(sv[s] for s in AS); return f, a
    # --- item 5: exact maxima
    tot = solve_max(R, S, geT, [], law + 2, -len(ALL)); f, a = check_model(); assert f + a == tot
    r['total_max'] = tot; r['law'] = law; r['claimed_bound'] = 4 * b - 8; r['witness_FIX_ARC'] = [f, a]
    fm = solve_max(R, S, geF, [], 14, -14); assert check_model()[0] == fm
    am = solve_max(R, S, geA, [], len(AS), -len(AS)); assert check_model()[1] == am
    r['FIXmax'] = fm; r['ARCmax'] = am; r['2m'] = 2 * m
    prof = {}
    for lvl in range(fm, -1, -1):
        k = solve_max(R, S, geA, geF(lvl), am, -len(AS)); ff, aa = check_model(); assert ff >= lvl and aa == k; prof[lvl] = k
    r['profile_ARC_given_FIX_ge'] = prof
    # --- item 3: direct statement for all 22 cases (+ exact max per case, for the attainment control)
    direct = []
    for i, cube in enumerate(cases):
        cl = R.cube(cube); f3 = geF(3)
        feas = S.solve(assumptions=f3 + cl)
        if not feas: direct.append([i, 'infeasible', None]); continue
        viol = S.solve(assumptions=f3 + cl + geA(2 * m))
        ex = solve_max(R, S, geA, f3 + cl, 2 * m, -len(AS)); ff, aa = check_model(); assert ff >= 3 and aa == ex
        direct.append([i, 'VIOLATION' if viol else 'ok', ex])
    r['direct'] = direct; r['direct_violations'] = sum(d[1] == 'VIOLATION' for d in direct)
    r['direct_exact_minus_(2m-1)'] = [None if d[2] is None else d[2] - (2 * m - 1) for d in direct]
    S.delete(); r['sec'] = round(time.time() - t0, 1); RES[V] = r
    print(V, json.dumps(r), flush=True); json.dump(RES, open(out, 'w'), indent=1)
