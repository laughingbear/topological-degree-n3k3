# r2 -- own encoder: rebuild the chain tables L, W, R of every case (cube + FIX >= 3, the case's own bits) at OTHER labels (V = 17, step j = 10),
# compare entry by entry with chain4.arc_tables (V = 21, cadical), certify every finite entry by a plain-Python evaluation of the attaining
# model (attainment control, item 6), and run an own max-plus chain + period check from n = 3.  Also Lemma U tables (no cube, no hypothesis).
# Usage: python3 r2_tables.py PKGCODE cover.json out.json
import sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref import *
sys.path.insert(0, sys.argv[1]); import chain4 as C
cov = json.load(open(sys.argv[2])); out = sys.argv[3]
cases = [([(tuple(f), s) for f, s in c['cube']], [tuple(t) for t in c['bits']]) for c in cov['cases']]
VL, JS = 17, 10; NEG = None

def local(V, free, edge, fixmin):
    R = Ref(V); R.relations(R.F8 | set(free))
    sl = [(u, edge) for u in ORDER if edge in R.fan_edges(u)]
    for (u, j) in sl:
        assert R.slot_lits(u, j)[1] <= R.F8 | set(free)
    ge = R.weight_counter(sl); FS = R.fix_slots(); geF = R.weight_counter(FS)
    hyp = geF(fixmin) if fixmin is not None else []
    return R, sl, ge, hyp, FS
def st(R, bits, p, q): return [R.bit(b, p) * (1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
def certify(R, S, sl, FS, fixmin, w, lits):
    mdl = S.get_model(); sv = R.evaluate(mdl); val = set(mdl)
    assert sum(sv[s] for s in sl) == w and all(l in val for l in lits)
    if fixmin is not None: assert sum(sv[s] for s in FS) >= fixmin
def tables(bits, cube, fixmin, stats):
    n = 1 << len(bits); T = {}
    for nm, free, edge in (('L', (7,), 6), ('R', (VL - 2,), VL - 2)):
        R, sl, ge, hyp, FS = local(VL, free, edge, fixmin); S = Solver(name='minisat22', bootstrap_with=R.cl); ca = hyp + R.cube(cube); v = []
        for q in range(n):
            a = ca + st(R, bits, free[0], q); w = solve_max(R, S, ge, a, len(sl), -len(sl)); v.append(w)
            if w is not None: certify(R, S, sl, FS, fixmin, w, R.cube(cube) + st(R, bits, free[0], q)); stats['certified'] += 1
        T[nm] = v; S.delete()
    R, sl, ge, hyp, FS = local(VL, (JS, JS + 1), JS, fixmin); S = Solver(name='minisat22', bootstrap_with=R.cl); ca = hyp + R.cube(cube); W = []
    assert len(sl) == 4
    for q in range(n):
        row = []
        for r in range(n):
            a = ca + st(R, bits, JS, q) + st(R, bits, JS + 1, r); w = solve_max(R, S, ge, a, 4, -4); row.append(w)
            if w is not None: certify(R, S, sl, FS, fixmin, w, R.cube(cube) + st(R, bits, JS, q) + st(R, bits, JS + 1, r)); stats['certified'] += 1
        W.append(row)
    T['W'] = W; S.delete(); return T
# own max-plus
def vm(v, A): return [max([v[l] + A[l][j] for l in range(len(v)) if v[l] is not None and A[l][j] is not None], default=None) for j in range(len(A[0]))]
def dot(v, w): return max([a + b for a, b in zip(v, w) if a is not None and b is not None], default=None)
def chain_all(T, short):
    v = vm(vm(T['L'], T['W']), T['W']); bounds = []
    for k in range(60):
        n = 3 + 2 * k; bd = dot(v, T['R']); bounds.append([n, bd])
        if bd is not None and bd > 2 * n - short: return dict(ok=False, fail_n=n, bounds=bounds)
        w = vm(vm(v, T['W']), T['W'])
        if all(wi is None or (vi is not None and wi <= vi + 4) for wi, vi in zip(w, v)):
            ext = []; vv = w                      # a few further lengths, explicitly, beyond the period point
            for kk in range(1, 8): ext.append([n + 2 * kk, dot(vv, T['R'])]); vv = vm(vm(vv, T['W']), T['W'])
            assert all(e[1] is None or e[1] <= 2 * e[0] - short for e in ext)
            return dict(ok=True, k0=k, bounds=bounds, further=ext)
        v = w
    return dict(ok=False, fail_n=None, bounds=bounds)
def same(mine, theirs):
    conv = lambda x: None if x <= C.NEG // 2 else x
    return mine['L'] == [conv(x) for x in theirs['L']] and mine['R'] == [conv(x) for x in theirs['R']] and mine['W'] == [[conv(x) for x in row] for row in theirs['W']]
RES = {'cases': []}; t0 = time.time()
stats = {'certified': 0}
T = tables(C.ROWS4, [], None, stats); Tt = C.arc_tables(21, 4, 2, C.ROWS4)
RES['U'] = dict(tables_equal=same(T, Tt), chain=chain_all(T, 0), control_short1=chain_all(T, 1)['ok']); print('U', json.dumps(RES['U']), flush=True)
T = tables(C.ROWS4, [], 3, stats); Tt = C.arc_tables(21, 4, 2, C.ROWS4, fixmin=3)
RES['C_nocube'] = dict(tables_equal=same(T, Tt), chain_ok=chain_all(T, 1)['ok']); print('C_nocube (must fail)', json.dumps(RES['C_nocube']), flush=True)
for i, (cube, bits) in enumerate(cases):
    t1 = time.time(); T = tables(bits, cube, 3, stats); Tt = C.arc_tables(21, 4, 2, bits, cube=cube, fixmin=3)
    r = dict(case=i, nbits=len(bits), tables_equal=same(T, Tt), chain=chain_all(T, 1), control_short2=chain_all(T, 2)['ok'],
             finite_W=sum(x is not None for row in T['W'] for x in row), sec=round(time.time() - t1, 1))
    # hypothesis really matters?  same case without FIX >= 3:
    RES['cases'].append(r); print(json.dumps(r), flush=True); json.dump(RES, open(out, 'w'), indent=1)
RES['certified_entries'] = stats['certified']; RES['sec'] = round(time.time() - t0, 1)
RES['summary'] = dict(all_tables_equal=all(r['tables_equal'] for r in RES['cases']), all_chain_ok=all(r['chain']['ok'] for r in RES['cases']),
                      k0=sorted(set(r['chain'].get('k0') for r in RES['cases'])), short2_holds_in=sum(r['control_short2'] for r in RES['cases']))
json.dump(RES, open(out, 'w'), indent=1); print(json.dumps(RES['summary']), RES['certified_entries'], RES['sec'])
