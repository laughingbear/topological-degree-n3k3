# cover2.py -- P112b (2026-12-04, Opus 5.5). Same statement and checks as cover.py (gap-2 two pairs, Lemma C), faster case extraction:
# the cube is seeded by the UNSAT core (over the fixed-bracket literals) of "phi, FIX >= 3, ARC >= 2m" on REAL transfer instances m = 3, 5, 7,
# then verified by the chain (row bits + greedy extra bits) and trimmed greedily inside the seed. Falls back to the full phi if the seed fails.
# Resumes from a previous cover file (its cases are re-blocked, not re-checked: they were checked when found).
# Usage: python3 -I cover2.py out.json V seed [resume.json ...]
import sys, os, json, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chain4 as C, tp
from pysat.solvers import Solver
from pysat.card import ITotalizer
out, V, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); z = 4; rng = random.Random(seed); t0 = time.time()
def chain_ok(cube, bits):
    T = C.arc_tables(V, z, 2, bits, cube=cube, fixmin=3); r = C.all_lengths(T, 'odd', 1, n0=3); return r['ok'], r
def bound3(cube, bits):
    T = C.arc_tables(V, z, 2, bits, cube=cube, fixmin=3); v = T['L']
    for _ in range(2): v = C.mp_vm(v, T['W'])
    return C.mp_dot(v, T['R'])
def find_bits(cube, maxextra=3):
    b = list(C.ROWS4)
    while True:
        ok, r = chain_ok(cube, b)
        if ok: return b
        if len(b) == 4 + maxextra: return None
        b.append(min((t for t in C.TRIPLES if t not in b), key=lambda t: bound3(cube, b + [t])))
class Real:
    """real transfer instance at Vr: assumption literals for phi, FIX >= 3, ARC >= 2m; core over phi."""
    def __init__(self, Vr):
        self.L = C.lab(Vr, z); E = self.E = tp.build(Vr, (0, 1, 4, 5), 'transfer'); T_ = E.terms(); fe = set(C.FIX_EDGES(Vr, z))
        F = [E.slot(u, j) for (u, j) in T_ if j in fe]; A = [E.slot(u, j) for (u, j) in T_ if j not in fe]
        fn = [l for p, m in F for l in (-p, m)]; an = [l for p, m in A for l in (-p, m)]
        ft = ITotalizer(lits=fn, ubound=len(fn), top_id=E.nv); at = ITotalizer(lits=an, ubound=len(an), top_id=ft.top_id)
        self.S = Solver(name='cadical195', bootstrap_with=E.cl + ft.cnf.clauses + at.cnf.clauses)
        self.base = [-ft.rhs[len(fn) - (3 + len(F))], -at.rhs[len(an) - (2 * (Vr - 8) + len(A))]]
    def core(self, phi):
        lits = [self.E.var([self.L[a] for a in f]) * s for f, s in phi]; idx = {l: k for k, l in enumerate(lits)}
        assert not self.S.solve(assumptions=self.base + lits)
        return {idx[l] for l in (self.S.get_core() or []) if l in idx}
REAL = [Real(Vr) for Vr in (11, 13, 15)]
FX = C.fix_model(V, z); at3 = FX.atleast(3); cases = []; cbits = []; log = []; nres = 0
def block(cube): FX.S.add_clause([-l for l in FX.cube(cube)])
def save(status):
    json.dump({'status': status, 'V': V, 'z': z, 'seed': seed, 'resumed': nres, 'seconds': round(time.time()-t0, 1),
               'cases': [{'cube': [[list(f), s] for f, s in c], 'bits': [list(t) for t in b]} for c, b in zip(cases, cbits)], 'log': log}, open(out, 'w'), indent=0)
for fn in sys.argv[4:]:
    for c in json.load(open(fn))['cases']:
        cube = [(tuple(f), s) for f, s in c['cube']]; bits = [tuple(t) for t in c['bits']] if 'bits' in c else list(C.ROWS4)
        cases.append(cube); cbits.append(bits); block(cube); nres += 1
print('resumed', nres, 'cases', flush=True)
while FX.S.solve(assumptions=at3):
    mdl = set(l for l in FX.S.get_model() if l > 0)
    phi = [(fo, 1 if FX.fvar(fo) in mdl else -1) for fo in C.FOURS]
    seedset = set().union(*[R.core(phi) for R in REAL]); cur = [phi[k] for k in sorted(seedset)]
    cb = find_bits(cur); src = 'core'
    if cb is None:
        cur = list(phi); cb = find_bits(cur); src = 'full'
        if cb is None:
            log.append({'phi': [[list(f), s] for f, s in phi]}); save('FAIL'); print('FAIL', flush=True); sys.exit(1)
    order = list(range(len(cur))); rng.shuffle(order); drop = set()
    for i in order:
        trial = [c for k, c in enumerate(cur) if k not in drop and k != i]
        if chain_ok(trial, cb)[0]: drop.add(i)
    cube = [c for k, c in enumerate(cur) if k not in drop]; cases.append(cube); cbits.append(cb); block(cube)
    print('case', len(cases), 'seed', src, len(seedset), 'size', len(cube), 'bits', len(cb), round(time.time()-t0, 1), flush=True); save('RUNNING')
print('cover found:', len(cases), 'cases', flush=True)
def covered(cs):
    M = C.fix_model(V, z)
    for c in cs: M.S.add_clause([-l for l in M.cube(c)])
    r = not M.S.solve(assumptions=M.atleast(3)); M.close(); return r
idx = list(range(len(cases))); rng.shuffle(idx); removed = set()
for i in idx:
    if covered([c for k, c in enumerate(cases) if k not in removed and k != i]): removed.add(i)
found = len(cases); cases = [c for k, c in enumerate(cases) if k not in removed]; cbits = [b for k, b in enumerate(cbits) if k not in removed]
assert covered(cases)
needed = all(not covered([c for k, c in enumerate(cases) if k != i]) for i in range(len(cases)))
log.append({'found': found, 'kept': len(cases), 'every_kept_case_needed': needed}); save('OK'); print('OK kept', len(cases), 'of', found, 'needed', needed, flush=True)
