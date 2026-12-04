# c2_job020_spot.py -- spot check of the SAT rows of PC job 020 (V=15, U=(0,1,5,6,10,11), all 48 pair-block orderings >= K, (R) everywhere,
# GP on a family of six-sets).  Families rebuilt from the definitions in genfam_job020.py (arc11 list read from the bundle's log file as data).
# Each SAT answer is re-evaluated without the solver (48 ordering sums, (R) violations, GP violations inside the family).
import sys, os, itertools, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import refenc as rf
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
LOG = open(os.path.join(HERE, '..', 'logs', 'C2_job020_spot.log'), 'a')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
V = 15; pairs = [(0, 1), (5, 6), (10, 11)]; U = (0, 1, 5, 6, 10, 11); mids = {3, 8, 13}
allsix = list(itertools.combinations(range(V), 6))
base = [s for s in allsix if any(not (set(p) & set(s)) for p in pairs)]
arc = [tuple(s) for s in json.load(open(sys.argv[1]))]; arcs = set(arc)
def typ(s): return ''.join(map(str, sorted((len(set(p) & set(s)) for p in pairs), reverse=True)))
fams = {'minus_mids': ([s for s in base if not (mids & set(s))], 17), 'arcplus_t220': (sorted(arcs | {s for s in base if typ(s) == '220'}), 17),
        'arcplus_t000': (sorted(arcs | {s for s in base if typ(s) == '000'}), 17), 'ctl_arc_K18': (arc, 18)}
P('family sizes:', {k: len(v[0]) for k, v in fams.items()}, '(job 020: minus_mids 547, arcplus_t220 1410, arcplus_t000 1428, arc11 1365; base', len(base), ')')
ORD = rf.block_orderings(pairs); assert len(ORD) == 48
for name in sys.argv[2:]:
    fam, K = fams[name]; t0 = time.time(); E = rf.Ref(V)
    for Q in itertools.combinations(range(V), 5): E.add_R(Q)
    for six in fam: E.add_GP6(six)
    for o in ORD:
        terms = [(o[i], o[:i], j) for i in range(6) for j in rf.fan_slots(V, o[i])]
        L, n = E.count_lits(terms); c = CardEnc.atleast(lits=L, bound=K + n, top_id=E.nv, encoding=EncType.seqcounter); E.nv = max(E.nv, c.nv); E.cl += c.clauses
    with Solver(name='cadical195', bootstrap_with=E.cl) as s:
        r = s.solve(); extra = ''
        if r:
            chi = rf.chi_from_model(V, s.get_model()); sums = sorted({rf.ev_order(chi, V, o) for o in ORD})
            nR = sum(1 for Q in itertools.combinations(range(V), 5) if not rf.ev_R(chi, Q))
            nG = sum(1 for six in fam for pr in itertools.combinations(six, 2) if not rf.ev_GP(chi, six, pr))
            extra = f'48 ordering sums evaluated: values {sums}; (R) violations {nR}; GP violations inside the family {nG}'
    P(f'{name}: K={K}, {len(fam)} six-sets: {"SAT" if r else "UNSAT"} {extra} [{time.time()-t0:.0f}s]')
