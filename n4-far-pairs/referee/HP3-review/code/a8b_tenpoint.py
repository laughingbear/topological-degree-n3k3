# a8b_tenpoint.py -- per-ordering cross lemma with a UNIFORM hypothesis: (R) on all 5-subsets and GP on all 6-subsets (all 15 pairs)
# of the ten points T10 = {y-2, y-1, y, x, x+1, z-1, z, w, w+1, w+2}.  For each of the 8 pair-block orderings:
#   CNF "28 cross terms >= 11", Glucose 4 DRUP proof, drat-trim; CaDiCaL / MiniSat / Lingeling re-decide; ">= 10" SAT (model re-evaluated,
#   (R)/GP violations on T10 counted without the solver).
# Then label-invariance: the same statement after rotating all labels (V = 21, 20 rotations) and at V = 23, 25, 22 (other gaps).
import sys, os, itertools, json, time, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import refenc as rf
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
OUT = os.path.join(HERE, '..', 'logs'); PRF = os.path.join(HERE, '..', 'proofs'); DRAT = '/home/claude/hp3/tools/drat-trim/drat-trim'
LOG = open(os.path.join(OUT, 'A3_tenpoint.log'), 'a')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
def setup(V, y, z):
    x = (y + 1) % V; w = (z + 1) % V
    winA = [(y + d) % V for d in range(-3, 5)]; winB = [(z + d) % V for d in range(-3, 5)]
    assert len(set(winA) | set(winB)) == 16
    T10 = sorted({(y - 2) % V, (y - 1) % V, y, x, (x + 1) % V, (z - 1) % V, z, w, (w + 1) % V, (w + 2) % V})
    return x, w, winA, winB, T10
def cross_terms(V, y, x, z, w, winA, winB, o):
    out = []
    for i, u in enumerate(o):
        ow = winB if u in (y, x) else winA
        for j in rf.fan_slots(V, u):
            if j in ow and (j + 1) % V in ow: out.append((u, tuple(sorted(o[:i])), j))
    assert len(out) == 28; return out
def cnf(V, T10, terms, K):
    E = rf.Ref(V); L, n = E.count_lits(terms)
    for Q in itertools.combinations(T10, 5): E.add_R(Q)
    for six in itertools.combinations(T10, 6): E.add_GP6(six)
    c = CardEnc.atleast(lits=L, bound=K + n, top_id=E.nv, encoding=EncType.seqcounter)
    return max(E.nv, c.nv), E.cl + c.clauses
V, y, z = 21, 0, 9; x, w, winA, winB, T10 = setup(V, y, z); summ = []
P(f'V={V} (y,x,z,w)=({y},{x},{z},{w}); ten points {T10}; hypothesis: {len(list(itertools.combinations(T10,5)))} (R) five-sets, {len(list(itertools.combinations(T10,6)))} six-sets x 15 GP relations')
for o in rf.block_orderings([(y, x), (z, w)]):
    t0 = time.time(); terms = cross_terms(V, y, x, z, w, winA, winB, o); nv, cl = cnf(V, T10, terms, 11); tag = 'ten_ord_' + '_'.join(map(str, o))
    cp = os.path.join(PRF, tag + '.cnf'); dp = os.path.join(PRF, tag + '.drup')
    with open(cp, 'w') as f:
        f.write(f'c per-ordering cross lemma, ordering {o}, V=21 (y,x,z,w)=(0,1,9,10): 28 cross terms >= 11; (R) on all 5-subsets and GP on all 6-subsets of {T10}\n')
        f.write(f'p cnf {nv} {len(cl)}\n'); f.writelines(' '.join(map(str, c_)) + ' 0\n' for c_ in cl)
    G = Solver(name='glucose4', bootstrap_with=cl, with_proof=True); assert not G.solve(); proof = G.get_proof(); G.delete()
    open(dp, 'w').write('\n'.join(proof) + '\n')
    others = {}
    for name in ('cadical195', 'minisat22', 'lingeling'):
        with Solver(name=name, bootstrap_with=cl) as s2: others[name] = 'SAT' if s2.solve() else 'UNSAT'
    dt = subprocess.run([DRAT, cp, dp], capture_output=True, text=True); ver = 's VERIFIED' in dt.stdout
    open(os.path.join(OUT, f'drat_{tag}.txt'), 'w').write(dt.stdout + dt.stderr)
    nv2, cl2 = cnf(V, T10, terms, 10)
    with Solver(name='cadical195', bootstrap_with=cl2) as s3:
        r = s3.solve(); chi = rf.chi_from_model(V, s3.get_model()); ev = sum(rf.ev_slot(chi, V, *t) for t in terms); viol = rf.violations(chi, T10)
    nlem = sum(1 for l in proof if not l.startswith('d'))
    summ.append(dict(order=o, vars=nv, clauses=len(cl), lemmas=nlem, drat=ver, others=others, sat10=bool(r), ev10=ev, viol10=viol))
    P(f'ordering {o}: CNF {nv} vars {len(cl)} clauses; Glucose4 UNSAT; DRUP {nlem} lemmas; drat-trim VERIFIED: {ver}; {others}; ">= 10": SAT {bool(r)}, evaluated sum {ev}, (R)/GP violations on the ten points {viol} [{time.time()-t0:.0f}s]')
json.dump(summ, open(os.path.join(OUT, 'A3_tenpoint_summary.json'), 'w'), default=str)
# label invariance
P('--- label invariance: same statement at other label sets (">= 11" must be UNSAT, ">= 10" SAT), solver cadical195 + glucose4 ---')
cases = [(21, r, (9 + r) % 21) for r in range(1, 21)] + [(23, 0, 10), (25, 0, 11), (25, 0, 12), (22, 0, 9), (24, 3, 13), (17, 0, 8), (19, 0, 8), (19, 0, 9)]
bad = 0; tot = 0
for V, y, z in cases:
    try: x, w, winA, winB, T10 = setup(V, y, z)
    except AssertionError: P(f'V={V} y={y} z={z}: windows overlap, skipped'); continue
    res = []
    for o in rf.block_orderings([(y, x), (z, w)]):
        terms = cross_terms(V, y, x, z, w, winA, winB, o); a = {}
        for K in (11, 10):
            nv, cl = cnf(V, T10, terms, K)
            for name in ('cadical195', 'glucose4'):
                with Solver(name=name, bootstrap_with=cl) as s: a[(K, name)] = s.solve()
        ok = (not a[(11, 'cadical195')]) and (not a[(11, 'glucose4')]) and a[(10, 'cadical195')] and a[(10, 'glucose4')]
        res.append(ok); tot += 1; bad += (not ok)
    P(f'V={V} (y,x,z,w)=({y},{x},{z},{w}): 8 orderings, max = 10 in {sum(res)} of 8')
P(f'label invariance: {tot} instances, {bad} deviations')
