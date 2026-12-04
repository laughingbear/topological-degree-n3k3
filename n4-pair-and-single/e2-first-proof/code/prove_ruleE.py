
# prove_ruleE.py -- Fable 5.2, 2026-12-03.  Finite computation behind Theorem E2 (rule E's second unit in the transfer relaxation, all odd V).
# Run:  python3 -I prove_ruleE.py [outfile.json]
# Everything is exact (SAT decisions + integer max-plus).  The step models are 7-, 8- and 9-point sign-function problems; they are built on a
# canonical instance (V, t) but depend only on the order type of the labels (asserted below by recomputing on other instances).
import sys, os, json, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tchain as tc, abschain as ab
NEG = ab.NEG
fa, fb, fc = ('y','x','xp','tm'), ('y','x','xp','t'), ('y','x','xp','tp')         # a, b, c = chi(0,1,2,t-1), chi(0,1,2,t), chi(0,1,2,t+1)
ROWS  = [('ym','y','x'), ('y','x','xp')]
BITS1 = ROWS + [('y','x','tm'), ('ym','tm','t'), ('x','t','tp')]
BITS2 = ROWS + [('y','x','t'), ('y','tm','t'), ('y','t','tp')]

def arc_tables(V, t, arc, bits, fbits=(), phi=0, shift=0):
    """L, R end vectors and the D / A step tables of one arc; shift moves the two tabulated steps along the arc (by an even amount)"""
    E = tc.Enc(V, t); typ = lambda j: 'D' if E.tstep_index(j) % 2 == 0 else 'A'; T = {}
    if arc == 2: T['L'] = ab.end_vector(V, t, t+2, t+1, bits, fbits, phi); T['R'] = ab.end_vector(V, t, V-2, V-2, bits, fbits, phi); j0 = t + 2 + shift
    else:        T['L'] = ab.end_vector(V, t, 3, 2, bits, fbits, phi);     T['R'] = ab.end_vector(V, t, t-2, t-2, bits, fbits, phi); j0 = 3 + shift
    for j in (j0, j0 + 1): T[typ(j)] = ab.step_table(V, t, j, bits, fbits, phi)
    T['first'] = typ(j0 - shift); return T

def chain_bound(T, n):
    v = T['L']; ty = T['first']
    for _ in range(n - 1): v = ab.mp_vm(v, T[ty]); ty = 'A' if ty == 'D' else 'D'
    return ab.mp_dot(v, T['R'])

def all_lengths(T, parity, target):
    """prove chain_bound(T, n) <= target(n) for ALL n >= n0 of the given parity (n0 = 2 even / 1 odd).
       v_k = state vector after the steps of the chain with n = n0 + 2k free points.  If v_{k0+1} <= 2 (x) v_{k0} componentwise then, max-plus
       multiplication being monotone, v_{k+1} <= 2 (x) v_k for all k >= k0, hence bound(n0+2k) <= bound(n0+2k0) + 2(k-k0)."""
    f = T['first']; s = 'A' if f == 'D' else 'D'; n0 = 2 if parity == 'even' else 1
    v = ab.mp_vm(T['L'], T[f]) if parity == 'even' else T['L']
    two = (s, f) if parity == 'even' else (f, s); vals = []
    for k in range(20):
        n = n0 + 2 * k; bd = ab.mp_dot(v, T['R']); assert bd == chain_bound(T, n); vals.append((n, bd))
        assert bd <= target(n), (n, bd)
        w = ab.mp_vm(ab.mp_vm(v, T[two[0]]), T[two[1]])
        if all(wi <= NEG // 2 or (vi > NEG // 2 and wi <= vi + 2) for wi, vi in zip(w, v)):
            assert target(n + 2) - target(n) == 2
            return {'k0': k, 'bounds': vals, 'v_k0': v, 'v_k0+1': w}
        v = w
    raise RuntimeError('no period found')

def fixed_part(V, t):
    """7-point model: the pair's four slots on the edges (t-1,t), (t,t+1)"""
    M = ab.Local(V, t, []); sl = M.pair_slots(t - 1) + M.pair_slots(t); assert len(sl) == 4
    a, b, c = M.fbit(fa), M.fbit(fb), M.fbit(fc); out = {'max_fix': M.maxweight(sl, [])}
    from pysat.card import CardEnc, EncType
    L = [x for p, m in sl for x in (p, -m)]
    ge0 = CardEnc.atleast(lits=L, bound=0 + 4, top_id=M.E.nv, encoding=EncType.seqcounter)
    for cl in ge0.clauses: M.S.add_clause(cl)
    out['fix>=0 feasible'] = M.S.solve()
    out['L3 a=>b'] = not M.S.solve(assumptions=[a, -b]); out['L3 a=>c'] = not M.S.solve(assumptions=[a, -c]); out['L3 b=>c'] = not M.S.solve(assumptions=[b, -c])
    return out

def main(out):
    t0 = time.time(); C = {'canonical': {'even': [21, 10], 'odd': [21, 9]}}
    V, t = 21, 10
    # ---- even arcs ----
    C['fixed_even'] = fixed_part(V, t)
    assert C['fixed_even']['max_fix'] == 0 and all(C['fixed_even'][k] for k in ('L3 a=>b', 'L3 a=>c', 'L3 b=>c'))
    T = {'L1': arc_tables(V, t, 1, BITS1, (fa, fb), 0),          # a = -, b = -
         'L2': arc_tables(V, t, 2, BITS2, (fb, fc), 3),          # b = +, c = +
         'U1': arc_tables(V, t, 1, ROWS), 'U2': arc_tables(V, t, 2, ROWS)}
    C['tables_even'] = T
    C['L1'] = all_lengths(T['L1'], 'even', lambda n: n - 1)
    C['L2'] = all_lengths(T['L2'], 'even', lambda n: n - 1)
    C['U1'] = all_lengths(T['U1'], 'even', lambda n: n)
    C['U2'] = all_lengths(T['U2'], 'even', lambda n: n)
    # ---- order-type independence: recompute the same tables on other instances / other steps of the arc ----
    indep = []
    for (V2, t2, sh) in ((21, 10, 2), (25, 12, 0), (25, 8, 4), (19, 8, 0), (27, 16, 2)):
        ok = {}
        for key, arc, bits, fbits, phi in (('L1', 1, BITS1, (fa, fb), 0), ('L2', 2, BITS2, (fb, fc), 3), ('U1', 1, ROWS, (), 0), ('U2', 2, ROWS, (), 0)):
            n_free = (t2 - 4) if arc == 1 else (V2 - t2 - 3)
            if sh + 3 > n_free: ok[key] = 'skipped (arc too short)'; continue
            ok[key] = arc_tables(V2, t2, arc, bits, fbits, phi, sh) == T[key]
        ok['fixed'] = fixed_part(V2, t2) == C['fixed_even']; indep.append({'V': V2, 't': t2, 'shift': sh, 'equal': ok})
        assert all(v is True or isinstance(v, str) for v in ok.values()), ok
    C['independence_even'] = indep
    # ---- odd arcs (bonus: pair <= 2b - 4 given w_t = b, every odd arc >= 3) ----
    V, t = 21, 9
    C['fixed_odd'] = fixed_part(V, t); assert C['fixed_odd']['max_fix'] == 0
    TO = {'U1': arc_tables(V, t, 1, ROWS), 'U2': arc_tables(V, t, 2, ROWS)}; C['tables_odd'] = TO
    C['U1_odd'] = all_lengths(TO['U1'], 'odd', lambda n: n); C['U2_odd'] = all_lengths(TO['U2'], 'odd', lambda n: n)
    indep = []
    for (V2, t2, sh) in ((25, 11, 2), (19, 9, 0), (27, 15, 4)):
        ok = {key: arc_tables(V2, t2, arc, ROWS, (), 0, sh) == TO[key] for key, arc in (('U1', 1), ('U2', 2))}
        ok['fixed'] = fixed_part(V2, t2) == C['fixed_odd']; indep.append({'V': V2, 't': t2, 'shift': sh, 'equal': ok}); assert all(ok.values()), ok
    C['independence_odd'] = indep
    C['seconds'] = round(time.time() - t0, 1)
    json.dump(C, open(out, 'w'), indent=1)
    print('fixed (even):', C['fixed_even']); print('fixed (odd):', C['fixed_odd'])
    for k in ('L1', 'L2', 'U1', 'U2', 'U1_odd', 'U2_odd'): print(k, 'k0 =', C[k]['k0'], 'bounds', C[k]['bounds'])
    print('independence checks passed:', len(C['independence_even']), '+', len(C['independence_odd']), '| seconds', C['seconds'])
    print('THEOREM E2 COMPUTATION: ALL ASSERTIONS PASSED')

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'certificate.json')
