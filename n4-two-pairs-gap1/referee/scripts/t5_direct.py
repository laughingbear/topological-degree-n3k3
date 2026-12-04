# t5_direct.py -- the direct statement on the REAL transfer instance (no chain), referee's encoder, independent solvers:
#   for every case of both levels:  cube + FIX >= LEVEL  =>  ARC <= 2m - LEVEL   at V = 11, 13, 15 (m = 4, 6, 8).
# Also the un-cased statements: FIX >= LEVEL => ARC <= 2m - LEVEL, FIX <= 2, ARC <= 2m.
# Usage: python3 t5_direct.py out.json solver level1.json level2.json V...
import sys, json, time
import ref
out, solver = sys.argv[1], sys.argv[2]; lev = {1: json.load(open(sys.argv[3]))['cases'], 2: json.load(open(sys.argv[4]))['cases']}; R = {}
for V in [int(x) for x in sys.argv[5:]]:
    t0 = time.time(); I, slots = ref.T7(V); m = V - 7; fe = {V - 1, 0, 1, 2, 3, 4}
    fs = [slots[k] for k in slots if k[1] in fe]; ar = [slots[k] for k in slots if k[1] not in fe]; assert len(fs) == 10 and len(ar) == 4 * m + 2
    geF, _ = I.counter(fs); geA, _ = I.counter(ar); S = ref.make(I.cnf, solver)
    r = {'m': m, 'FIX_ge_3_SAT': S.solve(geF(3)), 'ARC_ge_2m+1_SAT': S.solve(geA(2 * m + 1)),
         'FIX_ge_1_and_ARC_ge_2m_SAT': S.solve(geF(1) + geA(2 * m)), 'FIX_ge_2_and_ARC_ge_2m-1_SAT': S.solve(geF(2) + geA(2 * m - 1))}
    for L in (1, 2):
        chk = vio = inf = att = 0
        for c in lev[L]:
            cube = [I.br(tuple(sorted(x % V for x in f))) * s for f, s in c['cube']]
            if not S.solve(cube + geF(L)): inf += 1; continue
            chk += 1
            if S.solve(cube + geF(L) + geA(2 * m - L + 1)): vio += 1
            if S.solve(cube + geF(L) + geA(2 * m - L)): att += 1
        r['level%d' % L] = {'checks': chk, 'violations': vio, 'infeasible': inf, 'attained': att}
    r['sec'] = round(time.time() - t0, 1); R[str(V)] = r; print(V, json.dumps(r), flush=True)
json.dump({'solver': solver, 'results': R}, open(out, 'w'), indent=1)
