
# item4_full_models.py -- Theorem L tested on FULL models (all V points), own encoder.
# The reduction of L4 never uses Lemma A1-OM for the inequality "average of the pair-block ordering sums <= bound":
# so for ANY sign function satisfying only the relabelled cross-lemma constraints (7 five-sets + 17 six-sets per pair of pairs)
#   SUM over the states (u, N) [u in U, N = partner in/out x every other pair in/out] of w_u(chi^N)  <=  2^k * bound(V,k)
# must hold.  We test: ">= 2^k*bound + 1" UNSAT, ">= 2^k*bound" SAT (SAT side re-evaluated without the solver).
import sys, os, itertools, json, time
sys.path.insert(0, os.path.abspath('review_L/code'))
from lenc import *
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
LOG = open('review_L/logs/item4_full_models.log', 'a')
def out(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
d = json.load(open('/home/claude/zipL/fable_logs/cross_mus_seed3.json'))
fives0 = [tuple(q) for q in d['five']]; sixes0 = [tuple(s) for s in d['six']]; base = (window(21, 0, 3), window(21, 9, 3))
def family(V, y, z):
    m = dict(zip(base[0], window(V, y, 3))); m.update(zip(base[1], window(V, z, 3)))
    return [tuple(sorted(m[p] for p in q)) for q in fives0], [tuple(sorted(m[p] for p in s)) for s in sixes0]
def states(V, ys):
    pairs = [(y, (y + 1) % V) for y in ys]; st = []
    for i, P in enumerate(pairs):
        others = [Q for k, Q in enumerate(pairs) if k != i]
        for u in P:
            partner = P[0] if u == P[1] else P[1]
            for a in (0, 1):
                for sub in itertools.product((0, 1), repeat=len(others)):
                    N = ((partner,) if a else ()) + tuple(p for Q, b in zip(others, sub) if b for p in Q)
                    st.append((u, tuple(sorted(N))))
    return pairs, st
def test(V, ys, drop=None, encs=(EncType.totalizer, EncType.seqcounter), solvers=(Cadical153, Glucose4), delta=(1, 0)):
    k = len(ys); bound = k * V - 2 * k * k - 3 * k; pairs, st = states(V, ys); t0 = time.time()
    E = LEnc(V); nfam = 0
    for (a, b) in itertools.combinations(range(k), 2):
        if drop == (a, b): continue
        f5, f6 = family(V, ys[a], ys[b]); nfam += 1
        for Q in f5: E.add_R(Q)
        for s in f6: E.add_GP(s)
    sl = [(u, j, N) for (u, N) in st for j in slots_of(V, u)]; lits = []
    for (u, j, N) in sl:
        p, m = E.slot(u, j, N); lits += [p, -m]
    for dlt in delta:
        T = (2 ** k) * bound + dlt; res = []
        for enc in encs:
            cnf = CardEnc.atleast(lits=lits, bound=T + len(sl), top_id=E.n, encoding=enc)
            for cls in solvers:
                S = cls(bootstrap_with=E.cl + cnf.clauses); r = S.solve(); extra = ''
                if r:
                    chi = E.model_chi(S.get_model()); tot = sum(slot_value(chi, V, u, j, N) for u, j, N in sl)
                    osums = [ordering_sum(chi, V, o) for o in pair_block_orderings(pairs)]
                    assert tot >= T and sum(osums) * (2 ** k) == tot * len(osums)
                    extra = f'(re-evaluated: state sum {tot}; mean of the {len(osums)} pair-block ordering sums = {sum(osums)/len(osums):.3f}, min {min(osums)}, max {max(osums)})'
                res.append(('SAT' if r else 'UNSAT') + extra); S.delete()
        assert len({x[:3] for x in res}) == 1, res
        out(f'V={V} pairs at {ys} k={k} bound={bound} | families used: {nfam}{" (dropped pair-of-pairs "+str(drop)+")" if drop else ""} | state sum >= {2**k}*{bound}{"+1" if dlt else ""} = {T}: {res[0]}  [{len(res)} runs agree: {len(encs)} cardinality encodings x CaDiCaL 1.5.3, Glucose 4; {time.time()-t0:.0f}s]')
if __name__ == '__main__' or True:
    which = os.environ.get('ITEM4', 'k2')
    if which == 'k2':
        for V, ys in ((19, (0, 9)), (21, (0, 9)), (21, (3, 13)), (22, (20, 8)), (25, (0, 11)), (16, (0, 8)), (17, (16, 7))):
            test(V, ys)
        test(19, (0, 9), drop=(0, 1), delta=(1,))
    if which == 'k3':
        for V, ys in ((27, (0, 9, 18)), (29, (28, 8, 17)), (24, (0, 8, 16))):
            test(V, ys, encs=(EncType.totalizer, EncType.cardnetwrk))
        for drop in ((0, 1), (0, 2), (1, 2)): test(27, (0, 9, 18), drop=drop, encs=(EncType.totalizer,), delta=(1,))
    if which == 'k4':
        test(36, (0, 9, 18, 27), encs=(EncType.totalizer,)); test(37, (0, 9, 18, 28), encs=(EncType.totalizer,))
