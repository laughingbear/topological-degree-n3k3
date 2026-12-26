# group-MUS for the generic R2 case (and others): which shadow facts and which 3|3 six-sets are needed
import om, sys
from itertools import combinations
from pysat.solvers import Solver

class GOM(om.OM):
    def __init__(self, n):
        self.n = n; self.var = {}; k = 0
        for S in combinations(range(n), 5):
            k += 1; self.var[S] = k
        self.nv = k; self.cl = []; self.groups = {}
        self.gp()
        self.hard = self.cl; self.cl = []
        for six in combinations(range(n), 6):
            c = list(self.circ(six).values()); g = []
            for four in combinations(c, 4):
                g.append([-l for l in four]); g.append(list(four))
            self.groups[('33', six)] = g
    def deg3g(self, v, u, L, nm):
        for p in range(self.n):
            if p in (v, u) or p in L: continue
            c = self.circ([v, u] + list(L) + [p]); ref = c[p]; g = []
            for e in [v, u]: g += [[-ref, c[e]], [ref, -c[e]]]
            for e in L: g += [[-ref, -c[e]], [ref, c[e]]]
            self.groups[('sh', nm, p)] = g

def mus(M):
    keys = list(M.groups); sel = {}; top = M.nv
    for k in keys: top += 1; sel[k] = top
    s = Solver(name='cadical153', bootstrap_with=M.hard)
    for k in keys:
        for c in M.groups[k]: s.add_clause(c + [-sel[k]])
    assert not s.solve(assumptions=[sel[k] for k in keys])
    core = [k for k in keys if sel[k] in set(s.get_core())]
    i = 0
    while i < len(core):
        trial = core[:i] + core[i+1:]
        if not s.solve(assumptions=[sel[k] for k in trial]):
            cc = set(s.get_core()); core = [k for k in trial if sel[k] in cc]
        else:
            i += 1
    return core

v, u, w, x, y, z, zp, a, b, c = range(10)
NM = dict(zip(range(10), ['v', 'u', 'w', 'x', 'y', 'z', "z'", 'a', 'b', 'c']))
case = sys.argv[1] if len(sys.argv) > 1 else '-'
tmap = {'-': [a, b, c], 'x': [x, a, b], 'z': [z, a, b], 'xy': [x, y, a], 'xz': [x, z, a], 'zz': [z, zp, a]}
t = tmap[case]; n = max([zp] + t) + 1
M = GOM(n)
M.deg3g(v, u, [x, y, z], 'vu|xyz'); M.deg3g(v, w, [x, y, zp], "vw|xyz'"); M.deg3g(u, w, t, 'uw|' + ''.join(NM[q] for q in t))
core = mus(M)
for k in core:
    if k[0] == 'sh': print('shadow', k[1], 'p =', NM[k[2]])
    else: print('3|3 on', ''.join(NM[q] for q in k[1]))
print(len(core), 'groups')
