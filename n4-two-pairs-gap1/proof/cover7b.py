# cover7b.py -- P119 (derived from cover7.py, P118). Gap-1 two pairs: the A_a statement S <= law - 2 = 2m by two levels:
#   FIX >= 2 => ARC <= 2m - 2 and FIX >= 1 => ARC <= 2m - 1 (every even m >= 4), with FIX <= 2 (F7) and ARC <= 2m (row bits, no cube).
# cover7.py's header follows for the method.
# cover7.py -- P118 (2026-12-04, Opus 5.5). Gap-1 two pairs U = (0,1,3,4): Lemma U7 "ARC <= 3m/2 + 2 for every even m >= 4" by a cover of
# cubes on the 35 fixed 4-sets of F7 = {V-1,0,...,5}: every phi satisfying the T7 relations inside F7 contains some case's cube, and each case's
# chain (cube in every model; its own state bits) gives ARC <= 3m/2 + 2 for every even m >= 4 (period +3 per two points, from m = 4).
# Case extraction: UNSAT core over phi of "phi, ARC >= target + 1" on real transfer instances (V = 11, 13, 15); state bits: the row bits plus
# the triples whose sharing the solver needs (needbits-style instance with the cube, m = 6, 8, 10, 12, added until the chain holds); then the chain check; then greedy trimming.
# Usage: python3 -I cover7b.py out.json V seed LEVEL [resume.json ...] [part=k/4]   (part: only phi with the given signs of the first two fixed 4-sets;
# a part run skips the final minimisation; merge7.py unions the parts, checks the full cover and minimises)
import sys, os, json, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chaingen as G
from pysat.solvers import Solver
from pysat.card import ITotalizer
out, V, seed, LEVEL = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed); t0 = time.time()
U = (0, 1, 3, 4); sh = G.Shape(V, U)
tgt = lambda n: 2 * n - LEVEL
# names: work with labels relative to V: a 4-set of F7 is stored with V-1 written as -1
def rel(S, Vx): return tuple(sorted(((x if x != Vx - 1 else -1) for x in S)))
def at(S, Vx): return tuple(sorted(((x % Vx) for x in S)))
FOURS_rel = [rel(f, V) for f in sh.FOURS]
def chain_ok(cube_rel, bits_rel):
    cube = [(at(f, V), s) for f, s in cube_rel]; bits = [at(t, V) for t in bits_rel]
    T = G.tables(sh, bits, cube=cube, fixmin=LEVEL); r = G.all_lengths(T, 4, tgt, 4); return r['ok'], r
class Real:
    def __init__(self, Vr):
        self.Vr = Vr; s2 = G.Shape(Vr, U); E = self.E = tp.build(Vr, U, 'transfer'); T_ = E.terms(); fe = set(s2.fix_edges)
        A = [E.slot(u, j) for (u, j) in T_ if j not in fe]; an = [l for p, m in A for l in (-p, m)]
        Fs = [E.slot(u, j) for (u, j) in T_ if j in fe]; fn = [l for p, m in Fs for l in (-p, m)]
        ft = ITotalizer(lits=fn, ubound=len(fn), top_id=E.nv); at_ = ITotalizer(lits=an, ubound=len(an), top_id=ft.top_id)
        self.S = Solver(name='cadical195', bootstrap_with=E.cl + ft.cnf.clauses + at_.cnf.clauses)
        self.base = [-ft.rhs[len(fn) - (LEVEL + len(Fs))], -at_.rhs[len(an) - (tgt(Vr - 7) + 1 + len(A))]]
    def core(self, phi_rel):
        lits = [self.E.var(list(at(f, self.Vr))) * s for f, s in phi_rel]; idx = {l: k for k, l in enumerate(lits)}
        assert not self.S.solve(assumptions=self.base + lits), 'phi allows ARC > target on a real instance: Lemma U7 is FALSE'
        return {idx[l] for l in (self.S.get_core() or []) if l in idx}
REAL = [Real(Vr) for Vr in (11, 13, 15)]
def needed_bits(cube_rel, Vn):
    """triples whose sharing between neighbouring step models is needed for ARC <= target at Vn, with the cube imposed in every model."""
    s2 = G.Shape(Vn, U); F = set(s2.F); models = []; top = 0; cl = []
    def shift(c, off): return [l + off if l > 0 else l - off for l in c]
    for e in s2.arc_edges:
        pts = tuple(x for x in (e % Vn, (e + 1) % Vn) if x not in F)
        M = G.Model(s2, pts, [e]); off = top; cl += [shift(c, off) for c in M.E.cl]; models.append((M, off, pts)); top += M.E.nv + 1
    MF = G.Model(s2, (), s2.fix_edges, fixmin=LEVEL); offF = top; cl += [shift(c, offF) for c in MF.E.cl]; cl += [shift(c, offF) for c in MF.ftot_clauses]; top += MF.E.nv + 1
    models_all = models + [(MF, offF, ())]
    gv = lambda M, off, S: M.E.var(list(S)) + off
    for f in s2.FOURS:
        vs = [gv(M, off, f) for M, off, _ in models_all]
        for a, b in zip(vs, vs[1:]): cl += [[-a, b], [a, -b]]
    cub = [(at(f, Vn), s) for f, s in cube_rel]
    for M, off, _ in models[:1]:
        for f, s in cub: cl.append([gv(M, off, f) * s])
    sel = {}
    for t in s2.TRIPLES: top += 1; sel[rel(t, Vn)] = top
    for (M1, o1, p1), (M2, o2, p2) in zip(models, models[1:]):
        p = (set(p1) & set(p2)).pop()
        for t in s2.TRIPLES:
            a, b = gv(M1, o1, list(t) + [p]), gv(M2, o2, list(t) + [p]); s = sel[rel(t, Vn)]; cl += [[-s, -a, b], [-s, a, -b]]
    lits = []
    for M, off, _ in models:
        for (p, m) in M.slots: lits += [-(p + off), m + off]
    ns = len(lits) // 2; tot = ITotalizer(lits=lits, ubound=len(lits), top_id=top); cl += tot.cnf.clauses
    assume = [-tot.rhs[len(lits) - (tgt(Vn - 7) + 1 + ns)]] + shift(MF.base, offF); S = Solver(name='cadical195', bootstrap_with=cl)
    assert not S.solve(assumptions=assume + list(sel.values()))
    core0 = set(S.get_core() or []); cur = [t for t, s in sel.items() if s in core0]
    for t in list(cur):
        trial = [x for x in cur if x != t]
        if not S.solve(assumptions=assume + [sel[x] for x in trial]): cur = trial
    S.delete(); return cur
ROWS_rel = [rel(t, V) for t in sh.ROWS]
def find_bits(cube_rel):
    b = list(ROWS_rel)
    if chain_ok(cube_rel, b)[0]: return b
    for Vn in (13, 15, 17, 19):
        for t in needed_bits(cube_rel, Vn):
            if t not in b: b.append(t)
        if len(b) > 10: return None
        if chain_ok(cube_rel, b)[0]: return b
    return None
# the 7-point model: all phi satisfying the T7 relations inside F7
FM = G.Model(sh, (), sh.fix_edges, fixmin=LEVEL); FX = FM.S; cases = []; cbits = []; log = []; nres = 0
def block(cube_rel): FX.add_clause([-FM.var(at(f, V)) * s for f, s in cube_rel])
def save(status):
    json.dump({'status': status, 'V': V, 'seed': seed, 'resumed': nres, 'seconds': round(time.time()-t0, 1),
               'cases': [{'cube': [[list(f), s] for f, s in c], 'bits': [list(t) for t in b]} for c, b in zip(cases, cbits)], 'log': log}, open(out, 'w'), indent=0)
part = None
for a in sys.argv[5:]:
    if a.startswith('part='): part = int(a[5:].split('/')[0])
    elif os.path.exists(a):
        for c in json.load(open(a))['cases']:
            cube = [(tuple(f), s) for f, s in c['cube']]
            if cube in cases: continue
            cases.append(cube); cbits.append([tuple(t) for t in c['bits']]); block(cube); nres += 1
if part is not None:
    for i in range(2): FX.add_clause([FM.var(sh.FOURS[i]) * (1 if (part >> i) & 1 else -1)])
print('resumed', nres, flush=True)
while FX.solve(assumptions=FM.base):
    mdl = set(l for l in FX.get_model() if l > 0)
    phi = [(rel(f, V), 1 if FM.var(f) in mdl else -1) for f in sh.FOURS]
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
print('cover found:', len(cases), flush=True)
if part is not None: save('PART_DONE'); print('PART_DONE', part, flush=True); sys.exit(0)
def covered(cs):
    M = G.Model(sh, (), sh.fix_edges, fixmin=LEVEL)
    for c in cs: M.S.add_clause([-M.var(at(f, V)) * s for f, s in c])
    r = not M.S.solve(assumptions=M.base); M.close(); return r
idx = list(range(len(cases))); rng.shuffle(idx); removed = set()
for i in idx:
    if covered([c for k, c in enumerate(cases) if k not in removed and k != i]): removed.add(i)
found = len(cases); cases = [c for k, c in enumerate(cases) if k not in removed]; cbits = [b for k, b in enumerate(cbits) if k not in removed]
assert covered(cases)
needed = all(not covered([c for k, c in enumerate(cases) if k != i]) for i in range(len(cases)))
log.append({'found': found, 'kept': len(cases), 'every_kept_case_needed': needed}); save('OK'); print('OK kept', len(cases), 'of', found, 'needed', needed, flush=True)
