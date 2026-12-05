# ref_sound.py -- empirical test of the chain's SOUNDNESS as a relaxation (attack point 3) and of the small lengths (point 2):
# for every case (cube, bits) of level f and small real instances (my encoder, full transfer family, CryptoMiniSat), compute the exact
# real maximum of ARC under cube + FIX = f and compare with the chain bound at that length (my tables): must have real <= chain <= target.
# Usage: python3 -I ref_sound.py NAME BUNDLE_DIR OUT.json V1 V2 ...
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_core as C
name, bundle, out = sys.argv[1:4]; Vs = [int(x) for x in sys.argv[4:]]
U = {'B3': (0, 1, 2), 'B4': (0, 1, 2, 3)}[name]; files = {'B3': 'res_c0_L%d.json', 'B4': 'b4_c0_L%d.json'}[name]
tgt = (lambda n, f: n - f) if name == 'B3' else (lambda n, f: (3 * n - 1) // 2 - f)
def at(S, V): return tuple(sorted(x % V for x in S))
def model(V, free, edges, cube, f):
    I = C.Inst(V, U); F = C.fixed_block(V, U); Fs = set(F); I.relations(F); I.relations(Fs | set(free))
    sl = [I.slot(u, e) for e in edges for u in U if e % V in I.slot_edges(u)]
    fx = [I.slot(u, j) for u in U for j in I.slot_edges(u) if j in Fs and (j + 1) % V in Fs]
    W = C.Weight(I, sl); FX = C.Weight(I, fx); hard = [[I.bvar(at(q, V)) * s] for q, s in cube] + [[l] for l in FX.ge(f) + FX.le(f)]
    return I, C.Sat(I.clauses + hard, I.n), W
def state(I, V, bits, p, q): return [I.bvar(at(list(t) + [p], V)) * (1 if (q >> i) & 1 else -1) for i, t in enumerate(bits)]
def tables(V, cube, bits, f):
    F = C.fixed_block(V, U); Fs = set(F); first = [x for x in F if (x - 1) % V not in Fs][0]; last = (first + len(F) - 1) % V
    arc = [(last + 1 + i) % V for i in range(V - len(F))]; n = 1 << len(bits); j = arc[5]
    I, S, W = model(V, (arc[0],), [last], cube, f); L = [C.maxweight(S, W, state(I, V, bits, arc[0], q)) for q in range(n)]
    I, S, W = model(V, (arc[-1],), [arc[-1]], cube, f); R = [C.maxweight(S, W, state(I, V, bits, arc[-1], q)) for q in range(n)]
    I, S, W = model(V, (j, j + 1), [j], cube, f)
    Wt = [[C.maxweight(S, W, state(I, V, bits, j, q) + state(I, V, bits, j + 1, r)) for r in range(n)] for q in range(n)]
    return L, Wt, R
def bound(T, n):
    L, W, R = T; v = L
    for _ in range(n - 1):
        v = [max([v[l] + W[l][k] for l in range(len(v)) if v[l] is not None and W[l][k] is not None], default=None) for k in range(len(v))]
    return max([a + b for a, b in zip(v, R) if a is not None and b is not None], default=None)
levels = {}
for f in (-2, -1, 0, 1, 2):
    d = json.load(open(os.path.join(bundle, 'cases', files % f))); levels[f] = [([(tuple(q), s) for q, s in c['cube']], [tuple(t) for t in c['bits']]) for c in d['cases']]
real = {}
for V in Vs:
    I = C.transfer(V, U); F = set(C.fixed_block(V, U))
    fx = [I.slot(u, j) for (u, j) in I.all_slots() if j in F and (j + 1) % V in F]; ar = [I.slot(u, j) for (u, j) in I.all_slots() if not (j in F and (j + 1) % V in F)]
    FXW = C.Weight(I, fx); W = C.Weight(I, ar); real[V] = (I, C.Sat(I.clauses, I.n), W, FXW)      # totalizers first, then the solver
t0 = time.time(); rows = []; viol = 0; n_eq = 0; n = 0
for f, cases in levels.items():
    for idx, (cube, bits) in enumerate(cases):
        T = tables(29, cube, [at(t, 29) for t in bits], f)
        for V in Vs:
            I, S, W, FXW = real[V]; m = V - len(C.fixed_block(V, U))
            assume = [I.bvar(at(q, V)) * s for q, s in cube] + FXW.ge(f) + FXW.le(f)
            rm = C.maxweight(S, W, assume); cb = bound(T, m); n += 1
            bad = (rm is not None) and (cb is None or rm > cb or cb > tgt(m, f)); viol += bad; n_eq += (rm == cb)
            rows.append({'level': f, 'case': idx, 'V': V, 'm': m, 'real_max_ARC': rm, 'chain_bound': cb, 'target': tgt(m, f), 'violation': bad})
    print('level', f, 'done', round(time.time() - t0, 1), flush=True)
summ = {'name': name, 'Vs': Vs, 'checks': n, 'violations(real>chain or chain>target)': viol, 'real==chain': n_eq, 'sec': round(time.time() - t0, 1)}
print('SUMMARY', json.dumps(summ)); json.dump({'summary': summ, 'rows': rows}, open(out, 'w'))
