
# prove4.py -- Fable 5.2, 2026-12-03. Verification for one length class (st1, st2) of the two-pair cover (see chain4.py, cs4.py).
# Usage: python3 -I prove4.py cover.json out.json [maxcases]
# Checks: Lemma F (FIX <= 3); Lemma U (ARC <= 2n, all n >= 1, both arcs); cover (after greedy minimisation):
#   FIX >= 2 => some case holds;  FIX >= 3 => some k=2 case holds, or a case of arc 1 and a case of arc 2 hold;
# every kept case: tables with its bits under its cube, bound(n) <= 2n - k for all n >= start of its arc, n = start mod 2 (period identity +4).
import sys, os, json, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chain4 as c4, cs4
from pysat.solvers import Solver

def jload(p):
    import gzip
    if not os.path.exists(p) and os.path.exists(p + '.gz'): p = p + '.gz'
    return json.load(gzip.open(p, 'rt') if p.endswith('.gz') else open(p))

CANON = (21, 10)
def all_from(T, start, short, kmax=40):
    v = T['L']
    for _ in range(start - 1): v = c4.mp_vm(v, T['W'])
    vals = []
    for k in range(kmax):
        n = start + 2*k; bd = c4.mp_dot(v, T['R']); vals.append([n, bd])
        if bd > 2*n - short: return {'ok': False, 'fail_n': n, 'bound': bd, 'bounds': vals}
        w = c4.mp_vm(c4.mp_vm(v, T['W']), T['W'])
        if all((not c4.fin(wi)) or (c4.fin(vi) and wi <= vi + 4) for wi, vi in zip(w, v)): return {'ok': True, 'k0': k, 'bounds': vals}
        v = w
    return {'ok': False, 'fail_n': None, 'bounds': vals}
def lits_of(cube): return [(c4.FOURS.index(tuple(f)) + 1) * s for f, s in cube]
def cover_solvers(cases):
    S2, t2 = cs4.fix_solver(2); S3, t3 = cs4.fix_solver(3); n_ = {1: t3 + 1, 2: t3 + 2}; S3.add_clause([n_[1], n_[2]]); sel2 = []; sel3 = []
    for i, c in enumerate(cases):
        blk = [-l for l in lits_of(c['cube'])]; a2 = t2 + 1 + i; a3 = t3 + 3 + i; sel2.append(a2); sel3.append(a3)
        S2.add_clause([-a2] + blk); S3.add_clause([-a3] + blk if c['k'] == 2 else [-a3, -n_[c['arc']]] + blk)
    return S2, S3, sel2, sel3
def minimise(cases, rng):
    S2, S3, sel2, sel3 = cover_solvers(cases); act = list(range(len(cases)))
    ok = lambda A: (not S2.solve(assumptions=[sel2[i] for i in A])) and (not S3.solve(assumptions=[sel3[i] for i in A]))
    assert ok(act), 'cover does not hold'
    order = sorted(act, key=lambda i: (-len(cases[i]['cube']), rng.random()))
    for i in order:
        trial = [j for j in act if j != i]
        if ok(trial): act = trial
    assert ok(act); return act
def main(cover_file, out, maxcases=None):
    t0 = time.time(); C = jload(cover_file); assert C['status'] == 'OK'; st = {1: C['starts'][0], 2: C['starts'][1]}; rng = random.Random(1)
    V, z = CANON; R = {'starts': C['starts'], 'canonical': CANON, 'ncases_found': len(C['cases'])}
    M = c4.fix_model(V, z); R['max_FIX'] = M.maxweight([]); M.close(); assert R['max_FIX'] == 3
    R['U'] = {}
    for arc in (1, 2):
        T = c4.arc_tables(V, z, arc, c4.ROWS4); r = {p: all_from(T, s, 0) for p, s in (('odd', 1), ('even', 2))}; assert all(x['ok'] for x in r.values()); R['U'][str(arc)] = r
    act = minimise(C['cases'], rng); cases = [C['cases'][i] for i in act]; R['ncases_kept'] = len(cases)
    S2, S3, sel2, sel3 = cover_solvers(cases); R['cover2_unsat'] = not S2.solve(assumptions=sel2); R['cover3_unsat'] = not S3.solve(assumptions=sel3); assert R['cover2_unsat'] and R['cover3_unsat']
    print('cover ok; kept', len(cases), 'of', len(C['cases']), {(a, k): sum(c['arc'] == a and c['k'] == k for c in cases) for a in (1, 2) for k in (1, 2)}, round(time.time()-t0, 1), flush=True)
    ns = {a: tuple(st[a] + 2*i for i in range(4)) for a in (1, 2)}; MU = {}
    res = []
    for ci, c in enumerate(cases[:maxcases]):
        a, k = c['arc'], c['k']; Qfull = [tuple(x) for x in C['Q']['%d,%d' % (a, k)]]; cube = [(tuple(f), s) for f, s in c['cube']]; t1 = time.time()
        if (a, k) not in MU: MU[(a, k)] = cs4.Multi(a, ns[a], k)
        fb = MU[(a, k)].fewer_bits(Qfull, lits_of(c['cube']), rng, 2)
        r = None
        for B in ([tuple(x) for x in fb] if fb is not None else None, Qfull):
            if B is None: continue
            T = c4.arc_tables(V, z, a, B, cube); r = all_from(T, st[a], k)
            if r['ok']: break
        res.append({'arc': a, 'k': k, 'cube': c['cube'], 'bits': [list(x) for x in B], 'ok': r['ok'], 'k0': r.get('k0'), 'bounds': r['bounds'], 'fail_n': r.get('fail_n'), 'tables': T if r['ok'] else None, 'sec': round(time.time()-t1, 1)})
        if ci % 10 == 0 or not r['ok']: print(ci, a, k, 'cube', len(cube), 'bits', len(B), 'ok', r['ok'], 'k0', r.get('k0'), res[-1]['sec'], 's; total', round(time.time()-t0, 1), flush=True)
        R['cases'] = res; R['seconds'] = round(time.time()-t0, 1)
        if ci % 20 == 0: json.dump(R, open(out, 'w'))
    R['all_cases_ok'] = all(x['ok'] for x in res) and len(res) == len(cases); json.dump(R, open(out, 'w'))
    print('DONE', R['starts'], 'kept', len(cases), 'verified ok', sum(x['ok'] for x in res), 'failed', sum(not x['ok'] for x in res), 'seconds', R['seconds'], flush=True)
if __name__ == '__main__': main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else None)
