
# check_branch.py -- Fable 5.2, 2026-12-03.  INDEPENDENT re-check of certificate_branch.json (Theorem E3).
# Shares no code with tchain.py / chain3.py / prove_branch.py.  Differences on purpose:
#   encoder  : rev.py (the E2 referee's encoder; slots built from the facet definition, GP written as P1 - P2 + P3 = 0);
#   solver   : Glucose 4 for every table entry; z3 on a random sample of entries;
#   maximum  : by EXACT slot-value patterns (not by lower-bound patterns);
#   instance : (27, 14) with shifted steps (the certificate was computed at (21, 10)); every table also at the odd-t instance (23, 11);
#   max-plus : own code, floating -inf;   cover check: by enumeration of lower-bound vectors (no cardinality encoding).
# Run:  python3 -I check_branch.py <dir with rev.py> certificate_branch.json
import sys, json, itertools, random, time, math
sys.path.insert(0, sys.argv[1])
import rev
from pysat.solvers import Solver
INF = float('-inf')
def eslots(V, t, e): return [(u, e % V) for u in (0, 1, t) if e % V in rev.fanslots(V, u)]
class M2:
    def __init__(s, V, t, free, edges, solver='glucose4'):
        s.m = m = rev.Mdl(V, t); F = rev.F7(V, t); assert len(F) == 7 and not set(free) & F
        m.relations(F); m.relations(F | set(free)); s.L = rev.LAB(V, t); s.slots = []
        for e in edges:
            assert {e % V, (e + 1) % V} <= F | set(free)
            s.slots += [m.slot(u, j) for (u, j) in eslots(V, t, e)]
        s.S = Solver(name=solver, bootstrap_with=m.cl)
    def fv(s, four): return s.m.var([s.L[a] for a in four])
    def pv(s, tr, p): return s.m.var([s.L[a] for a in tr] + [p])
    def cube(s, cube): return [sg * s.fv(f) for f, sg in cube]
    def st(s, bits, p, q): return [s.pv(b, p) * (1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
    def exact(s, vec): return [l for (p, m), a in zip(s.slots, vec) for l in ([p] if a == 1 else ([m] if a == -1 else [-p, -m]))]
    def mx(s, assume):
        if not s.S.solve(assumptions=assume): return INF
        for vec in sorted(itertools.product((1, 0, -1), repeat=len(s.slots)), key=lambda v: -sum(v)):
            if s.S.solve(assumptions=assume + s.exact(vec)): return sum(vec)
        raise RuntimeError
def arc_pts(V, t, arc): return list(range(3, t - 1)) if arc == 1 else list(range(t + 2, V - 1))
def arc_eds(V, t, arc): return list(range(2, t - 1)) if arc == 1 else list(range(t + 1, V - 1))
def tables(V, t, arc, bits, cube, shift):
    pts = arc_pts(V, t, arc); ed = arc_eds(V, t, arc); n = 1 << len(bits); j = pts[shift]; assert j + 1 in pts
    A = M2(V, t, (pts[0],), [ed[0]]); L = [A.mx(A.cube(cube) + A.st(bits, pts[0], q)) for q in range(n)]
    B = M2(V, t, (pts[-1],), [ed[-1]]); R = [B.mx(B.cube(cube) + B.st(bits, pts[-1], q)) for q in range(n)]
    C = M2(V, t, (j, j + 1), [j]); c = C.cube(cube)
    W = [[C.mx(c + C.st(bits, j, q) + C.st(bits, j + 1, r)) for r in range(n)] for q in range(n)]
    return {'L': L, 'R': R, 'W': W}, C
def conv(T): f = lambda x: INF if x < -10**5 else x; return {'L': [f(x) for x in T['L']], 'R': [f(x) for x in T['R']], 'W': [[f(x) for x in row] for row in T['W']]}
def vm(v, A): return [max(v[l] + A[l][j] for l in range(len(v))) for j in range(len(A[0]))]
def dot(v, w): return max(a + b for a, b in zip(v, w))
def tgt(n): return (3 * n + 1) // 2
def bound(T, n):
    v = T['L']
    for _ in range(n - 1): v = vm(v, T['W'])
    return dot(v, T['R'])
def period(T, parity, short):
    n0 = 2 if parity == 'even' else 1; v = T['L'] if n0 == 1 else vm(T['L'], T['W']); vals = []
    for k in range(40):
        n = n0 + 2 * k; bd = dot(v, T['R']); vals.append([n, bd]); assert bd <= tgt(n) - short, (n, bd)
        w = vm(vm(v, T['W']), T['W'])
        if all(wi <= vi + 3 for wi, vi in zip(w, v)): return k, vals       # float -inf: -inf <= anything; finite <= -inf is False
        v = w
    raise AssertionError('no period')
def z3_sample(C, bits, cube, j, W, rng, k):
    import z3
    S = z3.Solver(); X = {}
    def lit(l):
        v = abs(l)
        if v not in X: X[v] = z3.Bool('x%d' % v)
        return X[v] if l > 0 else z3.Not(X[v])
    for cl in C.m.cl: S.add(z3.Or([lit(l) for l in cl]))
    n = 1 << len(bits); bad = 0
    for _ in range(k):
        q, r = rng.randrange(n), rng.randrange(n); base = [lit(l) for l in C.cube(cube) + C.st(bits, j, q) + C.st(bits, j + 1, r)]
        best = INF
        if S.check(base) == z3.sat:
            for vec in sorted(itertools.product((1, 0, -1), repeat=len(C.slots)), key=lambda v: -sum(v)):
                if S.check(base + [lit(l) for l in C.exact(vec)]) == z3.sat: best = sum(vec); break
        bad += (best != W[q][r])
    return bad
def main(cert_file):
    t0 = time.time(); C = json.load(open(cert_file)); rng = random.Random(20261203); V, t = 27, 14; V3, t3 = 23, 11; nent = 0; nz3 = 0
    # ---- Lemma F and the cover, by enumeration of lower-bound vectors ----
    for (Vf, tf) in ((27, 14), (23, 11), (11, 6), (9, 5)):
        M = M2(Vf, tf, (), [tf - 1, tf, Vf - 1, 0, 1]); assert len(M.slots) == 7
        low = lambda vec: [l for (p, m), a in zip(M.slots, vec) for l in ([p] if a == 1 else ([-m] if a == 0 else []))]
        vecs = list(itertools.product((1, 0, -1), repeat=7))
        assert not any(M.S.solve(assumptions=low(v)) for v in vecs if sum(v) == 3), 'FIX >= 3 feasible'
        assert any(M.S.solve(assumptions=low(v)) for v in vecs if sum(v) == 2)
        for parity in ('even', 'odd'):
            with Solver(name='glucose4', bootstrap_with=M.m.cl + [[-sg * M.fv(tuple(f)) for f, sg in case['cube']] for case in C['cases'][parity]]) as S:
                assert not any(S.solve(assumptions=low(v)) for v in vecs if sum(v) == 2), ('cover fails', parity, Vf, tf)
    print('Lemma F (FIX <= 2) and both covers: confirmed on 4 instances by lower-bound-vector enumeration (Glucose)')
    # ---- Lemma U ----
    for arc in ('1', '2'):
        ref = conv(C['U'][arc]['tables'])
        for (Vx, tx, sh) in ((V, t, 3), (V3, t3, 2)):
            T, _ = tables(Vx, tx, int(arc), [('ym', 'y', 'x'), ('y', 'x', 'xp'), ('tm', 't', 'tp')], [], sh); assert T == ref, ('U', arc, Vx, tx)
        for parity in ('even', 'odd'):
            k0, vals = period(ref, parity, 0); assert k0 == C['U'][arc][parity]['k0'] and vals == C['U'][arc][parity]['bounds']
        assert all(bound(ref, n) == tgt(n) for n in range(1, 61)); nent += 80
        print('U arc', arc, ': tables equal at (27,14) and (23,11); k0 equal; bound(n) = tgt(n) for n = 1..60')
    # ---- the cases ----
    for parity in ('even', 'odd'):
        for i, case in enumerate(C['cases'][parity]):
            bits = [tuple(b) for b in case['bits']]; cube = [(tuple(f), s) for f, s in case['cube']]; ref = conv(case['tables']); arc = case['arc']
            T, Cm = tables(V, t, arc, bits, cube, 2 + (i % 3)); assert T == ref, (parity, i, 'tables differ at (27,14)')
            T3, _ = tables(V3, t3, arc, bits, cube, i % 4); assert T3 == ref, (parity, i, 'tables differ at (23,11)')
            k0, vals = period(ref, parity, 1); assert k0 == case['all_lengths']['k0'] and vals == case['all_lengths']['bounds'], (parity, i)
            n0 = 2 if parity == 'even' else 1
            assert all(bound(ref, n) <= tgt(n) - 1 for n in range(n0, 61, 2)), (parity, i)
            bad = z3_sample(Cm, bits, cube, arc_pts(V, t, arc)[2 + (i % 3)], T['W'], rng, 12); assert bad == 0, (parity, i, 'z3 disagrees'); nz3 += 12
            nent += len(ref['W']) ** 2 + 2 * len(ref['L'])
        print(parity, 'cases:', len(C['cases'][parity]), 'all tables equal at (27,14) and (23,11); k0 and bounds equal; direct bounds to n = 60 short by >= 1')
    print('table entries compared:', nent, '(each recomputed twice) | z3 sample entries:', nz3, '| seconds', round(time.time() - t0, 1))
    print('INDEPENDENT CHECK: ALL PASSED')
if __name__ == '__main__': main(sys.argv[2])
