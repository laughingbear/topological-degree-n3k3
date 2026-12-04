
# item6_L7.py -- V=15, U=(0,1,5,6,10,11): all 48 pair-block ordering sums >= K, (R) on every 5-set, GP on a family. Own encoder.
import sys, os, itertools, json, time
sys.path.insert(0, os.path.abspath('review_L/code'))
from lenc import *
from pysat.solvers import Cadical153, Glucose4
from pysat.card import EncType
LOG = open('review_L/logs/item6_L7.log', 'a')
def out(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
V = 15; pairs = [(0, 1), (5, 6), (10, 11)]; orders = list(pair_block_orderings(pairs)); assert len(orders) == 48 and len(set(orders)) == 48
arcs = [set((y - 2 + d) % V for d in range(11)) for y in (0, 5, 10)]            # y-2 .. w+2 of two consecutive pairs
fam_arcs = sorted(s for s in itertools.combinations(range(V), 6) if any(set(s) <= A for A in arcs))
theirs = sorted(tuple(s) for s in json.load(open('/home/claude/zipL/fable_logs/fam_V15_arc11.json')))
out('six-sets inside one of the three 11-point arcs:', len(fam_arcs), '| identical to fable_logs/fam_V15_arc11.json:', fam_arcs == theirs)
def decide(K, fam, name, solvers):
    E = LEnc(V)
    for Q in itertools.combinations(range(V), 5): E.add_R(Q)
    for s in fam: E.add_GP(s)
    for o in orders: E.at_least(ordering_slots(V, o), K, EncType.totalizer)
    res = []
    for cls in solvers:
        t = time.time(); S = cls(bootstrap_with=E.cl); r = S.solve(); extra = ''
        if r:
            chi = E.model_chi(S.get_model()); sums = sorted({ordering_sum(chi, V, o) for o in orders})
            assert min(sums) >= K and all(check_R(chi, Q) for Q in itertools.combinations(range(V), 5)) and all(check_GP(chi, s) for s in fam)
            extra = f' (re-evaluated: ordering sums take values {sums}; (R) and the GP family hold)'
        res.append(f'{cls.__name__}: {"SAT" if r else "UNSAT"}{extra} {time.time()-t:.0f}s'); S.delete()
    out(f'V=15 U=(0,1,5,6,10,11), 48 pair-block orderings >= {K}, (R) everywhere, GP: {name} ({len(fam)} six-sets): ' + ' | '.join(res))
which = os.environ.get('ITEM6', 'cheap')
if which == 'cheap':
    decide(20, [], 'none', (Cadical153, Glucose4)); decide(21, [], 'none', (Cadical153, Glucose4))
    decide(18, fam_arcs, 'arcs', (Cadical153,)); decide(19, fam_arcs, 'arcs', (Cadical153,))
