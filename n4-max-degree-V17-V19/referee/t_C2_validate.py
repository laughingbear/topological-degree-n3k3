"""C2 two-sided validation of enc.py: real chirotopes satisfy every clause and the cardinality part is exact."""
import sys, random, itertools
sys.dont_write_bytecode = True
import mylib as L
from enc import Enc
from pysat.solvers import Solver
seed = int(sys.argv[1]); NPER = int(sys.argv[2])
rng = random.Random(seed)
res = dict(maps=0, gp_viol=0, card_bad=0, Jhist={})
def poly(V, kind):
    while True:
        if kind == 'gen': C = [tuple(rng.randint(-25, 25) for _ in range(4)) for _ in range(V)]
        else: C = [tuple((-1)**k * x + rng.randint(-kind, kind) for x in (1, k, k*k, k**3)) for k in range(V)]
        if L.gen_pos(C): return C
for V in range(5, 13):
    n = V - 1
    base = Enc(n, 'all')
    kinds = ['gen'] * NPER + [1] * NPER + [2] * NPER + [0]
    for kind in kinds:
        C = L.moment(V) if kind == 0 else poly(V, kind)
        ch = L.vertex_tv_chirotope(C, rng.randrange(V)) if kind != 0 else L.vertex_tv_chirotope(C, 0)
        J = L.J_from_chirotope(ch, n)
        lk = L.lk_M2(C, rng)
        assert 2*J == lk
        res['Jhist'][(V, J)] = res['Jhist'].get((V, J), 0) + 1
        assign = {base.var[q]: (1 if ch[q] > 0 else -1) for q in base.var}
        for cl in base.clauses:
            if not any((l > 0 and assign[abs(l)] > 0) or (l < 0 and assign[abs(l)] < 0) for l in cl):
                res['gp_viol'] += 1; break
        units = [[base.var[q] if ch[q] > 0 else -base.var[q]] for q in base.var]
        for K, want in ((J, True), (J + 1, False), (J - 1, True)):
            e = Enc(n, 'w'); e.add_J_atleast(K, 'seqcounter')
            with Solver(name='cadical153', bootstrap_with=e.clauses + units) as s:
                if s.solve() != want: res['card_bad'] += 1
        res['maps'] += 1
print(res)
