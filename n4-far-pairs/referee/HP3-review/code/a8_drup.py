# a8_drup.py -- item 3: proof files for the per-ordering cross lemma (A3).
# Statement, for each of the 8 pair-block orderings o of (y,x),(z,w) at V = 21, (y,x,z,w) = (0,1,9,10):
#   no sign function on the 4-subsets satisfies the listed (R) five-sets and GP relations (all inside the 16 window points)
#   and has  sum of the 28 cross terms of o  >= 11.
# For each ordering: a small family of relations is extracted (solver cores), the CNF is written, Glucose 4 writes a DRUP proof,
# drat-trim checks it; CaDiCaL 1.9.5 and MiniSat 2.2 re-decide the CNF; the same CNF with ">= 10" must be SAT (model re-evaluated).
# usage: python a8_drup.py [full_deletion_for_first_ordering=1]
import sys, os, itertools, json, time, subprocess, random, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import refenc as rf
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
OUT = os.path.join(HERE, '..', 'logs'); PRF = os.path.join(HERE, '..', 'proofs'); DRAT = '/home/claude/hp3/tools/drat-trim/drat-trim'
LOG = open(os.path.join(OUT, 'A3_drup.log'), 'a')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
V = 21; y, x, z, w = 0, 1, 9, 10
winA = [(y + d) % V for d in range(-3, 5)]; winB = [(z + d) % V for d in range(-3, 5)]; W16 = sorted(winA + winB)
T10 = sorted({(y - 2) % V, (y - 1) % V, y, x, x + 1, z - 1, z, w, w + 1, w + 2})
def cross_terms(o):
    out = []
    for i, u in enumerate(o):
        ow = winB if u in (y, x) else winA
        for j in rf.fan_slots(V, u):
            if j in ow and (j + 1) % V in ow: out.append((u, tuple(sorted(o[:i])), j))
    assert len(out) == 28; return out
def cnf_for(o, K, fives, rels):
    E = rf.Ref(V); L, n = E.count_lits(cross_terms(o))
    for Q in fives: E.add_R(Q)
    for six, pr in rels: E.add(E.GP_clauses(six, pr))
    c = CardEnc.atleast(lits=L, bound=K + n, top_id=E.nv, encoding=EncType.seqcounter); E.nv = max(E.nv, c.nv)
    return E.nv, E.cl + c.clauses
ORDS = rf.block_orderings([(y, x), (z, w)])
ALL5 = list(itertools.combinations(W16, 5)); ALLREL = [(six, pr) for six in itertools.combinations(W16, 6) for pr in itertools.combinations(six, 2)]
full_del = len(sys.argv) > 1 and sys.argv[1] == '1'
summary = []
for oi, o in enumerate(ORDS):
    t0 = time.time(); terms = cross_terms(o)
    # selector instance
    E = rf.Ref(V); L, n = E.count_lits(terms); sel = {}
    for Q in ALL5: v = E.new(); sel[('R', Q)] = v; E.add_R(Q, sel=v)
    for six, pr in ALLREL: v = E.new(); sel[('GP', six, pr)] = v; E.add(E.GP_clauses(six, pr), sel=v)
    c = CardEnc.atleast(lits=L, bound=11 + n, top_id=E.nv, encoding=EncType.seqcounter)
    S = Solver(name='glucose4', bootstrap_with=E.cl + c.clauses); inv = {v: k for k, v in sel.items()}
    # ten-point question: relations inside T10 only
    ten = [v for k, v in sel.items() if set(k[1]) <= set(T10)]
    r10 = S.solve(assumptions=ten)
    assert not S.solve(assumptions=list(sel.values()))
    keep = [inv[l] for l in S.get_core()]; sizes = [len(keep)]
    for _ in range(8):
        assert not S.solve(assumptions=[sel[k] for k in keep]); k2 = [inv[l] for l in S.get_core()]
        if len(k2) >= len(keep): break
        keep = k2; sizes.append(len(keep))
    delmin = None
    if full_del and oi == 0:
        for seed in range(2):
            kp = keep[:]; random.Random(seed).shuffle(kp)
            for k in list(kp):
                if k not in kp: continue
                tr = [q for q in kp if q != k]
                if not S.solve(assumptions=[sel[q] for q in tr]):
                    c2 = {inv[l] for l in S.get_core()}; kp = [q for q in tr if q in c2]
            minimal = all(S.solve(assumptions=[sel[q] for q in kp if q != k]) for k in kp)
            P(f'A7(i) ordering {o}: deletion run seed {seed}: {len(kp)} relations ({sum(1 for k in kp if k[0]=="R")} (R), {sum(1 for k in kp if k[0]=="GP")} GP); every single deletion SAT: {minimal}; points {sorted({p for k in kp for p in k[1]})}')
            if delmin is None or len(kp) < len(delmin): delmin = kp
        keep = delmin
    S.delete()
    fives = sorted(k[1] for k in keep if k[0] == 'R'); rels = sorted((k[1], k[2]) for k in keep if k[0] == 'GP')
    pts = sorted({p for q in fives for p in q} | {p for s_, _ in rels for p in s_})
    nv, cl = cnf_for(o, 11, fives, rels); tag = 'ord_' + '_'.join(map(str, o))
    cnf_path = os.path.join(PRF, tag + '.cnf'); drup_path = os.path.join(PRF, tag + '.drup')
    with open(cnf_path, 'w') as f:
        f.write(f'c per-ordering cross lemma, ordering {o}, V=21 (y,x,z,w)=(0,1,9,10): 28 cross terms >= 11 with {len(fives)} (R) five-sets and {len(rels)} GP relations\n')
        f.write(f'p cnf {nv} {len(cl)}\n'); f.writelines(' '.join(map(str, c_)) + ' 0\n' for c_ in cl)
    G = Solver(name='glucose4', bootstrap_with=cl, with_proof=True); rg = G.solve(); proof = G.get_proof() if not rg else None; G.delete()
    assert not rg
    open(drup_path, 'w').write('\n'.join(proof) + '\n')
    others = {}
    for name in ('cadical195', 'minisat22', 'lingeling'):
        with Solver(name=name, bootstrap_with=cl) as s2: others[name] = 'SAT' if s2.solve() else 'UNSAT'
    dt = subprocess.run([DRAT, cnf_path, drup_path], capture_output=True, text=True)
    verified = 's VERIFIED' in dt.stdout
    open(os.path.join(OUT, f'drat_{tag}.txt'), 'w').write(dt.stdout + dt.stderr)
    # sanity: the same CNF with >= 10 is satisfiable, model re-evaluated
    nv10, cl10 = cnf_for(o, 10, fives, rels)
    with Solver(name='cadical195', bootstrap_with=cl10) as s3:
        r10sat = s3.solve(); chi = rf.chi_from_model(V, s3.get_model()); ev10 = sum(rf.ev_slot(chi, V, *t) for t in terms)
    json.dump(dict(order=o, five=fives, gp=rels, points=pts), open(os.path.join(PRF, tag + '_family.json'), 'w'))
    rec = dict(order=o, core_sizes=sizes, n_five=len(fives), n_gp=len(rels), points=pts, cnf_vars=nv, cnf_clauses=len(cl), drup_lemmas=sum(1 for l in proof if not l.startswith('d')),
               glucose4='UNSAT', others=others, drat_trim_verified=verified, sat_at_10=bool(r10sat), evaluated_sum_at_10=ev10, ten_points_only=('SAT' if r10 else 'UNSAT'), sec=round(time.time() - t0))
    summary.append(rec)
    P(f'ordering {o}: family {len(fives)} (R) + {len(rels)} GP on points {pts}; CNF {nv} vars {len(cl)} clauses; Glucose4 UNSAT, DRUP {rec["drup_lemmas"]} lemmas; drat-trim VERIFIED: {verified}; other solvers {others}; ">= 10" SAT: {bool(r10sat)} (evaluated {ev10}); relations inside the ten points only: {rec["ten_points_only"]} [{rec["sec"]}s]')
json.dump(summary, open(os.path.join(OUT, 'A3_drup_summary.json'), 'w'), default=str)
