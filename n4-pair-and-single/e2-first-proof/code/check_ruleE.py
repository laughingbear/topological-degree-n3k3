
# check_ruleE.py -- Fable 5.2, 2026-12-03.  INDEPENDENT re-check of the Theorem E2 computation.
# Shares no code with tchain.py / abschain.py / prove_ruleE.py: relations and slots come from the bundle's referee encoder refenc.py,
# the solver is Glucose 4 (the prover used CaDiCaL), weights are compared through a totalizer (the prover enumerated slot-value vectors),
# the instance is (V, t) = (25, 12) resp. (25, 11) with steps in the MIDDLE of the arcs (the prover used (21, 10), (21, 9), first steps),
# and the max-plus part is re-implemented here.   Run:  python3 -I check_ruleE.py <dir of refenc.py> <certificate.json>
import sys, json, itertools
sys.path.insert(0, sys.argv[1])
import refenc as rf
from pysat.solvers import Solver
from pysat.card import ITotalizer
cert = json.load(open(sys.argv[2]))
NEG = None
def model(V, t, groups, tsteps):
    E = rf.Ref(V); U = {0, 1, t}; F = {V - 1, 0, 1, 2, t - 1, t, t + 1}; lab = {'ym': V-1, 'y': 0, 'x': 1, 'xp': 2, 'tm': t-1, 't': t, 'tp': t+1}
    d5, d6 = set(), set()
    for P in [F] + [F | set(G) for G in groups]:
        for Q in itertools.combinations(sorted(P), 5):
            if Q not in d5 and set(Q) & U: d5.add(Q); E.add_R(Q)
        for six in itertools.combinations(sorted(P), 6):
            if six in d6: continue
            d6.add(six)
            for pr in itertools.combinations(six, 2):
                if set(pr) & U: E.add(E.GP_clauses(six, pr))
    N = (0, 1)
    def row(i):
        k = (i - t - 2) % V; assert k <= V - 4
        E.cl.append([E.lit(((t-1) % V, t, (t+1) % V, i % V), N) * (1 if k % 2 == 0 else -1)])
    def tstep(j):
        k = (j - t - 2) % V; assert k <= V - 5
        p, m = E.slot(t, N, j, full=True); row(j); row(j + 1); E.cl.append([p] if k % 2 == 0 else [-m])
    for j in (V - 1, 0, 1): tstep(j)
    for G in groups:
        for p in G: row(p)
    for e in tsteps:
        if e % V in rf.fan_slots(V, t): tstep(e)
    return E, lab
def pair_lits(E, V, edges):
    L = []
    for e in edges:
        for u, N in ((0, ()), (1, (0,))):
            if e % V in rf.fan_slots(V, u): p, m = E.slot(u, N, e, full=True); L += [p, -m]
    return L
class W:
    """exact maximum of (#true of L) - len(L)/2 under assumptions, by totalizer over the negated literals"""
    def __init__(self, E, L):
        self.n = len(L) // 2; self.L = L
        tot = ITotalizer(lits=[-l for l in L], ubound=len(L), top_id=E.nv); self.rhs = tot.rhs
        self.S = Solver(name='glucose4', bootstrap_with=E.cl + tot.cnf.clauses)
    def atleast(self, w, assume):       # value >= w  <=>  #false <= n - w
        k = self.n - w
        if k >= len(self.L): return self.S.solve(assumptions=assume)
        if k < 0: return False
        return self.S.solve(assumptions=assume + [-self.rhs[k]])
    def max(self, assume):
        if not self.S.solve(assumptions=assume): return NEG
        w = self.n
        while not self.atleast(w, assume): w -= 1
        assert self.atleast(w, assume) and not self.atleast(w + 1, assume)
        return w
def bits_assume(E, lab, bits, j, q): return [E.idx[tuple(sorted([lab[a] for a in b] + [j]))] * (1 if (q >> i) & 1 else -1) for i, b in enumerate(bits)]
def fix_assume(E, lab, fbits, phi): return [E.idx[tuple(sorted(lab[a] for a in b))] * (1 if (phi >> i) & 1 else -1) for i, b in enumerate(fbits)]
def step_table(V, t, j, bits, fbits, phi):
    E, lab = model(V, t, [(j, j + 1)], [j]); w = W(E, pair_lits(E, V, [j])); n = 1 << len(bits); fa = fix_assume(E, lab, fbits, phi)
    return [[w.max(fa + bits_assume(E, lab, bits, j, q) + bits_assume(E, lab, bits, j + 1, r)) for r in range(n)] for q in range(n)]
def end_vec(V, t, p, e, bits, fbits, phi):
    E, lab = model(V, t, [(p,)], [e]); w = W(E, pair_lits(E, V, [e])); fa = fix_assume(E, lab, fbits, phi)
    return [w.max(fa + bits_assume(E, lab, bits, p, q)) for q in range(1 << len(bits))]
def fixed(V, t):
    E, lab = model(V, t, [], []); w = W(E, pair_lits(E, V, [t - 1, t])); assert w.n == 4
    a, b, c = [E.idx[tuple(sorted((0, 1, 2, i)))] for i in (t - 1, t, t + 1)]
    return {'max_fix': w.max([]), 'L3': [not w.atleast(0, A) for A in ([a, -b], [a, -c], [b, -c])]}
# --- max-plus on lists with None = -infinity ---
def add(a, b): return None if a is None or b is None else a + b
def mx(xs):
    xs = [x for x in xs if x is not None]; return max(xs) if xs else None
def vm(v, A): return [mx(add(v[i], A[i][j]) for i in range(len(v))) for j in range(len(A[0]))]
def dot(v, w): return mx(add(a, b) for a, b in zip(v, w))
def le(w, v, s): return all(wi is None or (vi is not None and wi <= vi + s) for wi, vi in zip(w, v))
def norm(T): return [[None if x < -10**5 else x for x in r] for r in T] if isinstance(T[0], list) else [None if x < -10**5 else x for x in T]
def prove(L, R, first, second, parity, target):
    """bound(n) <= target(n) for all n of the parity; returns k0"""
    v = vm(L, first) if parity == 'even' else L; two = (second, first) if parity == 'even' else (first, second); n = 2 if parity == 'even' else 1
    for k in range(20):
        bd = dot(v, R); assert bd is None or bd <= target(n), (n, bd)
        w = vm(vm(v, two[0]), two[1])
        if le(w, v, 2): return k, n, bd
        v = w; n += 2
    raise SystemExit('no period')
fa, fb, fc = ('y','x','xp','tm'), ('y','x','xp','t'), ('y','x','xp','tp')
ROWS = [('ym','y','x'), ('y','x','xp')]
BITS1 = ROWS + [('y','x','tm'), ('ym','tm','t'), ('x','t','tp')]
BITS2 = ROWS + [('y','x','t'), ('y','tm','t'), ('y','t','tp')]
ok = True
# even arcs: (V, t) = (25, 12): arc 1 free points 3..10, arc 2 free points 14..23
V, t = 25, 12
fx = fixed(V, t); print('fixed even:', fx); assert fx['max_fix'] == 0 and all(fx['L3'])
jobs = {'L1': (1, BITS1, (fa, fb), 0, lambda n: n - 1), 'L2': (2, BITS2, (fb, fc), 3, lambda n: n - 1), 'U1': (1, ROWS, (), 0, lambda n: n), 'U2': (2, ROWS, (), 0, lambda n: n)}
for key, (arc, bits, fbits, phi, target) in jobs.items():
    if arc == 1: L = end_vec(V, t, 3, 2, bits, fbits, phi); R = end_vec(V, t, t - 2, t - 2, bits, fbits, phi); jD, jA = 5, 6
    else:        L = end_vec(V, t, t + 2, t + 1, bits, fbits, phi); R = end_vec(V, t, V - 2, V - 2, bits, fbits, phi); jD, jA = t + 4, t + 5
    assert (jD - t - 2) % V % 2 == 0 and (jA - t - 2) % V % 2 == 1
    D = step_table(V, t, jD, bits, fbits, phi); A = step_table(V, t, jA, bits, fbits, phi)
    C = cert['tables_even'][key]; same = (L == norm(C['L']) and R == norm(C['R']) and D == norm(C['D']) and A == norm(C['A']) and C['first'] == 'D')
    k0, n, bd = prove(L, R, D, A, 'even', target); ok &= same
    print(key, 'tables equal to certificate:', same, '| entries', 2 * len(D) ** 2 + 2 * len(L), '| k0 =', k0, 'at n =', n, 'bound', bd)
# odd arcs: (V, t) = (25, 11): arc 1 free 3..9 (first step type A), arc 2 free 13..23 (first step type D)
V, t = 25, 11
fx = fixed(V, t); print('fixed odd:', fx); assert fx['max_fix'] == 0
for key, arc in (('U1', 1), ('U2', 2)):
    if arc == 1: L = end_vec(V, t, 3, 2, ROWS, (), 0); R = end_vec(V, t, t - 2, t - 2, ROWS, (), 0); j0 = 5
    else:        L = end_vec(V, t, t + 2, t + 1, ROWS, (), 0); R = end_vec(V, t, V - 2, V - 2, ROWS, (), 0); j0 = t + 4
    tabs = {}
    for j in (j0, j0 + 1): tabs['D' if (j - t - 2) % V % 2 == 0 else 'A'] = step_table(V, t, j, ROWS, (), 0)
    first = 'D' if ((3 if arc == 1 else t + 2) - t - 2) % V % 2 == 0 else 'A'; second = 'A' if first == 'D' else 'D'
    C = cert['tables_odd'][key]; same = (L == norm(C['L']) and R == norm(C['R']) and tabs['D'] == norm(C['D']) and tabs['A'] == norm(C['A']) and C['first'] == first)
    k0, n, bd = prove(L, R, tabs[first], tabs[second], 'odd', lambda n: n); ok &= same
    print(key + '_odd', 'tables equal to certificate:', same, '| k0 =', k0, 'at n =', n, 'bound', bd)
print('INDEPENDENT CHECK:', 'ALL PASSED' if ok else 'MISMATCH'); sys.exit(0 if ok else 1)
