# t6_attack.py -- direct attack on Theorem G1 with the referee's encoder: on the full T7 instance at V,
#   "S >= law - 1" (= 2m + 1) must be UNSAT.   Also (flag exact): the exact maximum, to compare with law - (b - 2).
# Usage: python3 t6_attack.py out.jsonl solver exact|claim V1 V2 ...
import sys, json, time
import ref
out, solver, mode = sys.argv[1], sys.argv[2], sys.argv[3]
for V in [int(x) for x in sys.argv[4:]]:
    t0 = time.time(); I, slots = ref.T7(V); ge, le = I.counter(list(slots.values())); b = (V - 3) // 2; law = 4 * b - 6; m = V - 7
    S = ref.make(I.cnf, solver)
    r = dict(V=V, b=b, law=law, m=m, solver=S.name, nvars=I.n, nclauses=len(I.cnf), nR=len(I.done5), nGP=len(I.done6))
    r['S_ge_law_minus_1_SAT'] = S.solve(ge(law - 1)); r['sec_claim'] = round(time.time() - t0, 1)
    r['sanity_base_SAT'] = S.solve([])
    if mode == 'exact':
        K = law - 2
        while not S.solve(ge(K)): K -= 1
        chi = I.chi_of(S.model); sem = ref.Sem(V, ref.U_DEFAULT, chi)
        assert all(sem.rel_ok(I.F | {j, (j + 1) % V}) for j in range(V)) and sum(sem.slot(u, j) for (u, j) in slots) == K
        r['exact_max'] = K; r['equals_law_minus_(b-2)'] = (K == law - (b - 2)); r['witness_checked_semantically'] = True
    r['sec'] = round(time.time() - t0, 1)
    print(json.dumps(r), flush=True); open(out, 'a').write(json.dumps(r) + '\n')
