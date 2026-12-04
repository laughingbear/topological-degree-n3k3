
# item45_direct.py -- direct full-model runs: (a) V=19 two pairs, each of the 8 pair-block ordering sums >= 2V-13;
# (b) V=13 two pairs at small free gaps with (R) and GP on EVERY 5-/6-set: largest K with all 8 pair-block ordering sums >= K.
import sys, os, itertools, json, time
sys.path.insert(0, os.path.abspath('review_L/code'))
from lenc import *
from pysat.solvers import Cadical153, Glucose4
from pysat.card import EncType
LOG = open('review_L/logs/item45_direct.log', 'a')
def out(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
d = json.load(open('/home/claude/zipL/fable_logs/cross_mus_seed3.json')); base = (window(21, 0, 3), window(21, 9, 3))
def run(V, ys, K, fives, sixes, name, solvers=(Cadical153,)):
    pairs = [(y, (y + 1) % V) for y in ys]; orders = list(pair_block_orderings(pairs)); E = LEnc(V)
    for Q in fives: E.add_R(Q)
    for s in sixes: E.add_GP(s)
    for o in orders: E.at_least(ordering_slots(V, o), K, EncType.totalizer)
    res = []
    for cls in solvers:
        t = time.time(); S = cls(bootstrap_with=E.cl); r = S.solve(); extra = ''
        if r:
            chi = E.model_chi(S.get_model()); sums = sorted({ordering_sum(chi, V, o) for o in orders}); assert min(sums) >= K
            assert all(check_R(chi, Q) for Q in fives) and all(check_GP(chi, s) for s in (sixes if len(sixes) < 3000 else sixes[::7]))
            extra = f' (re-evaluated: ordering sums {sums})'
        res.append(f'{cls.__name__} {"SAT" if r else "UNSAT"}{extra} {time.time()-t:.0f}s'); S.delete()
    out(f'V={V} pairs at {ys}: all {len(orders)} pair-block ordering sums >= {K}; {name}: ' + ' | '.join(res)); return r
V = 19; ys = (0, 9); m = dict(zip(base[0], window(V, 0, 3))); m.update(zip(base[1], window(V, 9, 3)))
f6 = [tuple(sorted(m[p] for p in s)) for s in d['six']]; allR = list(itertools.combinations(range(V), 5))
run(V, ys, 2 * V - 13, allR, f6, '(R) on every 5-set + GP on the 17 relabelled six-sets only', (Cadical153, Glucose4))
run(V, ys, 2 * V - 14, allR, f6, '(R) on every 5-set + GP on the 17 relabelled six-sets only')
V = 13; allR = list(itertools.combinations(range(V), 5)); allG = list(itertools.combinations(range(V), 6))
for g in (3, 2, 1):
    ys = (0, 2 + g); K = 2 * V - 12
    while not run(V, ys, K, allR, allG, f'free gap {g} (other gap {V-4-g}); (R) + GP on every 5-/6-set; Theorem-L-type bound 2V-14 = {2*V-14}, law f = {2*V-12}'): K -= 1
    out(f'  => V=13, free gap {g}: largest K = {K}  ({"<= 2V-14: bound holds" if K <= 2*V-14 else "EXCEEDS 2V-14: the bound of Theorem L fails at this gap"})')
