import sys
from itertools import combinations, product
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool
NMS = ['v', 'u', 'w', 'x', 'y', 'z', "z'", 'a', 'b', 'c']
def nm(S): return ''.join(NMS[i] for i in S)
def run(n, sh, label):
    pool = IDPool(); hard = []; groups = {}
    def X(T, six):
        six = tuple(sorted(six)); T = tuple(sorted(T))
        if six[0] not in T: T = tuple(sorted(set(six) - set(T)))
        return pool.id((six, T))
    for six in combinations(range(n), 6):
        vs = [X(T, six) for T in combinations(six, 3) if six[0] in T]
        hard += CardEnc.equals(lits=vs, bound=1, vpool=pool).clauses
    for (T, B, nmE) in sh:
        for p in range(n):
            if p in T or p in B: continue
            groups[('sh', nmE, p)] = [[X(tuple(T) + (p,), tuple(T) + tuple(B) + (p,))]]
    for T in combinations(range(n), 3):
        rest = [e for e in range(n) if e not in T]
        for Q in combinations(rest, 4):
            lits = [X(T, T + tuple(sorted(set(Q) - {q}))) for q in Q]
            groups[('pl', T, Q)] = [[(-l if bb else l) for l, bb in zip(lits, bits)] for bits in product((0, 1), repeat=4) if sum(bits) % 2]
    top = pool.top + 10; sel = {}
    s = Solver(name='cadical153', bootstrap_with=hard)
    for k, g in groups.items():
        top += 1; sel[k] = top
        for c in g: s.add_clause(c + [-top])
    keys = list(groups)
    assert not s.solve(assumptions=[sel[k] for k in keys])
    core = [k for k in keys if sel[k] in set(s.get_core())]
    # prefer dropping PL first, then shadows; deletion-based
    core.sort(key=lambda k: 0 if k[0] == 'pl' else 1)
    i = 0
    while i < len(core):
        trial = core[:i] + core[i+1:]
        if not s.solve(assumptions=[sel[k] for k in trial]):
            cc = set(s.get_core()); core = [k for k in trial if sel[k] in cc]
        else: i += 1
    print('==', label, len(core), 'groups')
    for k in core:
        if k[0] == 'sh': print('  shadow', k[1], 'p =', NMS[k[2]])
        else: print('  PL: triangle', nm(k[1]), 'vs tetra', nm(k[2]))
v, u, w, x, y, z, zp, a, b, c = range(10)
cases = {'-': [a, b, c], 'x': [x, a, b], 'z': [z, a, b], 'xy': [x, y, a], 'xz': [x, z, a], 'zz': [z, zp, a],
         'xyz': [x, y, z], 'xzz': [x, z, zp]}
for cs in sys.argv[1:]:
    t = cases[cs]; n = max([zp] + t) + 1
    run(n, [((v, u), (x, y, z), 'vu|xyz'), ((v, w), (x, y, zp), "vw|xyz'"), ((u, w), tuple(t), 'uw|' + nm(t))], cs)
