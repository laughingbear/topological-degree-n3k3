# cover3b.py -- P134 (2026-12-04, Fable 5.1): cover024.py generalised to any one-block shape and any target slope. Here U = (0,1,2) (the 3-block):
# Lemma B3: S = FIX + ARC <= m + CONST for every even m >= 4 (m = V - 5), i.e. deficit >= b - CONST' at every odd V >= 9. Exact transfer max is m (V = 13..17).
# Original header of cover024.py follows.
# cover024.py -- PC job 024 (2026-12-04, Opus 5.5; derived from cover7b.py, P119). Gap-1 two pairs U = (0,1,3,4), transfer family T7.
# GOAL (Lemma S7, "levelled U7"): S = FIX + ARC <= 3m/2 + 4 for every even m >= 4 (m = V - 7), i.e. deficit >= b - 4 at every odd V >= 11 -- the
# deficit GROWS with V (first theorem of Half A). Proof shape: FIX lies in -2..2 (F7: FIX <= 2; FIX >= -2 is checked here by the 7-point model);
# for each level f in -2..2 a cover of {phi on F7 satisfying the T7 relations inside F7, FIX = f} by cases (cube on fixed 4-sets + state bits) whose
# chain (cube and FIX = f in every step model) gives ARC <= 3m/2 + 4 - f for every even m >= 4 (period check: 2 points +3, or 4 points +6).
# Then S = f + ARC <= 3m/2 + 4 in every case.
# Differences from cover7b: target 3m/2 + 4 - LEVEL (slope 3/2) instead of 2m - LEVEL; hypothesis FIX = LEVEL exactly (chaingen2.py fixmax);
# period check also with a 4-point step (probe 12-04: per-edge sums are even, slope 3/2 may need period 4); bit search tries Vn = 17, 19, 13, 15, 21,
# minimises the bits, cap 12 (cover7: 10); if the trimmed cube needs too many bits the cube is regrown to the full phi before giving up; a phi that
# still fails is recorded as UNRESOLVED and blocked (the run goes on; unresolved phi must be handled separately -- NOT a counterexample).
# A violation on a real instance (core step SAT) IS a counterexample to the level statement: recorded as COUNTEREXAMPLE and the run stops.
# STOP: create the file STOP (or STOP.<tag>) in the working folder; the run saves and exits after the current case. Resumable: rerun with the
# same out file as a resume argument.
# Usage: python3 -I cover024.py out.json V LEVEL seed [resume.json ...] [part=k/P]
import sys, os, json, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tp, chaingen2 as G
from pysat.solvers import Solver
from pysat.card import ITotalizer
out, V, LEVEL, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed); t0 = time.time()
U = tuple(int(x) for x in os.environ.get('U3', '0,1,2').split(',')); SN, SD, CONST = (int(x) for x in os.environ.get('SLOPE', '1/1/2').split('/'))
sh = G.Shape(V, U); MAXBITS = 12; M0 = V - len(sh.F)        # m at this V; targets are in the arc length n
PER = 2 * SD if SN % 2 else SD; PER = max(PER, 2); INC = SN * PER // SD
tag = os.path.basename(out).rsplit('.', 1)[0]
tgt = lambda n: (SN * n) // SD + CONST - LEVEL
def rel(S, Vx): return tuple(sorted(((x if x != Vx - 1 else -1) for x in S)))
def at(S, Vx): return tuple(sorted(((x % Vx) for x in S)))
def check(T, n0, step, inc, kmax=40):
    v = T['L']
    for _ in range(n0 - 1): v = G.mp_vm(v, T['W'])
    for k in range(kmax):
        n = n0 + step * k; bd = G.mp_dot(v, T['R'])
        if bd > tgt(n): return False
        w = v
        for _ in range(step): w = G.mp_vm(w, T['W'])
        if all((not G.fin(wi)) or (G.fin(vi) and wi <= vi + inc) for wi, vi in zip(w, v)): return True
        v = w
    return False
def chain_ok(cube_rel, bits_rel):
    cube = [(at(f, V), s) for f, s in cube_rel]; bits = [at(t, V) for t in bits_rel]
    T = G.tables(sh, bits, cube=cube, fixmin=LEVEL, fixmax=LEVEL)
    N0 = 4 + (M0 % 2)                                          # chain lengths have the parity of m = V - |F| (V odd)
    if PER == 2: return check(T, N0, 2, INC)
    return all(check(T, n0, PER, INC) for n0 in range(N0, N0 + PER, 2))
class Real:
    def __init__(self, Vr):
        self.Vr = Vr; s2 = G.Shape(Vr, U); E = self.E = tp.build(Vr, U, 'transfer'); T_ = E.terms(); fe = set(s2.fix_edges)
        A = [E.slot(u, j) for (u, j) in T_ if j not in fe]; an = [l for p, m in A for l in (-p, m)]
        Fs = [E.slot(u, j) for (u, j) in T_ if j in fe]; fn = [l for p, m in Fs for l in (-p, m)]
        ft = ITotalizer(lits=fn, ubound=len(fn), top_id=E.nv); at_ = ITotalizer(lits=an, ubound=len(an), top_id=ft.top_id)
        self.S = Solver(name='cadical195', bootstrap_with=E.cl + ft.cnf.clauses + at_.cnf.clauses)
        ns = len(Fs); fp = [l for p, m in Fs for l in (p, -m)]                                       # FIX <= LEVEL: totalizer on positive literals
        ft2 = ITotalizer(lits=fp, ubound=len(fp), top_id=at_.top_id); self.S.append_formula(ft2.cnf.clauses)
        kk = len(fn) - (LEVEL + ns); self.base = ([-ft.rhs[kk]] if kk < len(fn) else []) + [-at_.rhs[len(an) - (tgt(Vr - len(s2.F)) + 1 + len(A))]]
        if ns + LEVEL < len(fp): self.base.append(-ft2.rhs[ns + LEVEL])
    def core(self, phi_rel):
        lits = [self.E.var(list(at(f, self.Vr))) * s for f, s in phi_rel]; idx = {l: k for k, l in enumerate(lits)}
        if self.S.solve(assumptions=self.base + lits): return None                                  # COUNTEREXAMPLE to the level statement
        return {idx[l] for l in (self.S.get_core() or []) if l in idx}
REAL = [Real(Vr) for Vr in (11, 13, 15, 17) if Vr - len(G.Shape(Vr, U).F) >= 4][:3]
def needed_bits(cube_rel, Vn):
    s2 = G.Shape(Vn, U); F = set(s2.F); models = []; top = 0; cl = []
    def shift(c, off): return [l + off if l > 0 else l - off for l in c]
    for e in s2.arc_edges:
        pts = tuple(x for x in (e % Vn, (e + 1) % Vn) if x not in F)
        M = G.Model(s2, pts, [e]); off = top; cl += [shift(c, off) for c in M.E.cl]; models.append((M, off, pts)); top += M.E.nv + 1
    MF = G.Model(s2, (), s2.fix_edges, fixmin=LEVEL, fixmax=LEVEL); offF = top; cl += [shift(c, offF) for c in MF.E.cl]; cl += [shift(c, offF) for c in MF.ftot_clauses]; top += MF.E.nv + 1
    models_all = models + [(MF, offF, ())]
    gv = lambda M, off, S: M.E.var(list(S)) + off
    for f in s2.FOURS:
        vs = [gv(M, off, f) for M, off, _ in models_all]
        for a, b in zip(vs, vs[1:]): cl += [[-a, b], [a, -b]]
    for f, s in [(at(f, Vn), s) for f, s in cube_rel]: cl.append([gv(models[0][0], models[0][1], f) * s])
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
    assume = [-tot.rhs[len(lits) - (tgt(Vn - len(s2.F)) + 1 + ns)]] + shift(MF.base, offF); S = Solver(name='cadical195', bootstrap_with=cl)
    if S.solve(assumptions=assume + list(sel.values())): S.delete(); return None
    core0 = set(S.get_core() or []); cur = [t for t, s in sel.items() if s in core0]
    for t in list(cur):
        trial = [x for x in cur if x != t]
        if not S.solve(assumptions=assume + [sel[x] for x in trial]): cur = trial
    S.delete(); return cur
ROWS_rel = [rel(t, V) for t in sh.ROWS]
def find_bits(cube_rel):
    b = list(ROWS_rel)
    if chain_ok(cube_rel, b): return b
    for Vn in (17, 19, 13, 15, 21):
        nb = needed_bits(cube_rel, Vn)
        if nb is None: continue
        b += [t for t in nb if t not in b]
        if len(b) > MAXBITS: return None
        if chain_ok(cube_rel, b):
            for t in [x for x in b if x not in ROWS_rel]:                                         # minimise the extra bits
                trial = [x for x in b if x != t]
                if chain_ok(cube_rel, trial): b = trial
            return b
    return None
FM = G.Model(sh, (), sh.fix_edges, fixmin=LEVEL, fixmax=LEVEL); FX = FM.S
cases = []; cbits = []; unresolved = []; log = []; nres = 0; ce = None
def block(cube_rel): FX.add_clause([-FM.var(at(f, V)) * s for f, s in cube_rel])
def save(status):
    tmp = out + '.tmp'
    json.dump({'status': status, 'V': V, 'LEVEL': LEVEL, 'U': list(U), 'target': f'{SN}/{SD} m + {CONST} - LEVEL', 'seed': seed, 'resumed': nres, 'seconds': round(time.time()-t0, 1),
               'cases': [{'cube': [[list(f), s] for f, s in c], 'bits': [list(t) for t in b]} for c, b in zip(cases, cbits)],
               'unresolved': [[[list(f), s] for f, s in p] for p in unresolved], 'counterexample': ce, 'log': log}, open(tmp, 'w'), indent=0)
    os.replace(tmp, out)
part = None
for a in sys.argv[5:]:
    if a.startswith('part='): part = tuple(int(x) for x in a[5:].split('/'))
    elif os.path.exists(a):
        R0 = json.load(open(a))
        for c in R0['cases']:
            cube = [(tuple(f), s) for f, s in c['cube']]
            if cube in cases: continue
            cases.append(cube); cbits.append([tuple(t) for t in c['bits']]); block(cube); nres += 1
        for p in R0.get('unresolved', []):
            ph = [(tuple(f), s) for f, s in p]; unresolved.append(ph); block(ph)
if part is not None:
    k, P = part; nb = P.bit_length() - 1; assert 1 << nb == P
    for i in range(nb): FX.add_clause([FM.var(sh.FOURS[i]) * (1 if (k >> i) & 1 else -1)])
print('level', LEVEL, 'part', part, 'resumed', nres, flush=True)
def stopped(): return os.path.exists('STOP') or os.path.exists('STOP.' + tag)
while FX.solve(assumptions=FM.base):
    if stopped(): save('STOPPED'); print('STOPPED', flush=True); sys.exit(0)
    mdl = set(l for l in FX.get_model() if l > 0)
    phi = [(rel(f, V), 1 if FM.var(f) in mdl else -1) for f in sh.FOURS]
    cores = [R.core(phi) for R in REAL]
    if any(c is None for c in cores):
        ce = {'phi': [[list(f), s] for f, s in phi], 'Vr': [R.Vr for R, c in zip(REAL, cores) if c is None]}
        save('COUNTEREXAMPLE'); print('COUNTEREXAMPLE', ce, flush=True); sys.exit(2)
    seedset = set().union(*cores); cur = [phi[k] for k in sorted(seedset)]
    cb = find_bits(cur); src = 'core'
    if cb is None:
        cur = list(phi); cb = find_bits(cur); src = 'full'
        if cb is None:
            unresolved.append(phi); block(phi); log.append({'unresolved_at': round(time.time()-t0, 1)})
            print('UNRESOLVED', len(unresolved), flush=True); save('RUNNING'); continue
    order = list(range(len(cur))); rng.shuffle(order); drop = set()
    for i in order:
        trial = [c for k, c in enumerate(cur) if k not in drop and k != i]
        if chain_ok(trial, cb): drop.add(i)
    cube = [c for k, c in enumerate(cur) if k not in drop]; cases.append(cube); cbits.append(cb); block(cube)
    print('case', len(cases), 'seed', src, len(seedset), 'size', len(cube), 'bits', len(cb), round(time.time()-t0, 1), flush=True); save('RUNNING')
print('cover found:', len(cases), 'unresolved', len(unresolved), flush=True)
save('PART_DONE' if part is not None else 'DONE'); print('DONE', flush=True)
