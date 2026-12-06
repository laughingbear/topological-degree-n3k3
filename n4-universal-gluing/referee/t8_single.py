# t8_single.py -- Lemma 1 (one fan, NO relations, any twist): exact max of a fan's slot sum = b, and no two consecutive slots equal and non-zero,
# with the referee's encoder; twists: empty, {u-3, u+5}, and 5 random twists. Also a solver-free proof check: the literal r1 of slot j and
# the literal r0 of slot j+1 are the SAME literal for every j (so +1,+1 and -1,-1 on consecutive slots are impossible).
import sys, json, random
sys.path.insert(0, '/home/claude/ref'); import refenc
from pysat.solvers import Solver
out = []; rng = random.Random(3)
for V in (9, 11, 13, 15, 17, 19, 21):
    u = 0; b = (V - 3) // 2
    twists = [(), (V - 3, 5)] + [tuple(sorted(rng.sample(range(1, V), rng.randint(1, V - 2)))) for _ in range(5)]
    for N in twists:
        E = refenc.RefEnc(V); js = E.fan_slots(u); sl = {j: E.slot(u, j, set(N)) for j in js}
        same_lit = all(E.slot_lits(u, js[i], set(N))[3] == E.slot_lits(u, js[i + 1], set(N))[2] for i in range(len(js) - 1))
        K, _ = refenc.maximise(E, [sl[j] for j in js])
        S = Solver(name='cadical195', bootstrap_with=E.cl)
        cons = all(not S.solve(assumptions=[sl[js[i]][k], sl[js[i + 1]][k]]) for i in range(len(js) - 1) for k in (0, 1)); S.delete()
        out.append({'V': V, 'twist': N, 'nslots': len(js), 'max': K, 'b': b, 'max_eq_b': K == b, 'no_equal_consecutive': cons, 'r1(j)_is_r0(j+1)': same_lit})
    print(json.dumps(out[-1]), flush=True)
print('ALL OK:', all(o['max_eq_b'] and o['no_equal_consecutive'] and o['r1(j)_is_r0(j+1)'] for o in out), len(out), 'instances')
json.dump(out, open('/home/claude/ref/logs/t8_single.json', 'w'), indent=1)
