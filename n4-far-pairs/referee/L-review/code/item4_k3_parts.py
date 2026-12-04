
# item4_k3_parts.py -- three pairs at V=27 on the FULL model: the state sum split into its six parts, each part bounded by two solvers.
import sys, os, itertools, json, time
sys.path.insert(0, os.path.abspath('review_L/code'))
from lenc import *
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
LOG = open('review_L/logs/item4_k3_parts.log', 'w')
def out(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
d = json.load(open('/home/claude/zipL/fable_logs/cross_mus_seed3.json')); fives = [tuple(q) for q in d['five']]; sixes = [tuple(s) for s in d['six']]
for V, ys in ((27, (0, 9, 18)), (29, (28, 8, 17)), (36, (0, 9, 18, 27))):
    k = len(ys); pairs = [(y, (y + 1) % V) for y in ys]; wins = [set(window(V, y, 3)) for y in ys]
    base_runs = (window(21, 0, 3), window(21, 9, 3))
    def fam(V, y, z):
        m = dict(zip(base_runs[0], window(V, y, 3))); m.update(zip(base_runs[1], window(V, z, 3)))
        return [tuple(sorted(m[p] for p in q)) for q in fives], [tuple(sorted(m[p] for p in s)) for s in sixes]
    def states_of(i):
        P = pairs[i]; others = [Q for q, Q in enumerate(pairs) if q != i]; st = []
        for u in P:
            partner = P[0] if u == P[1] else P[1]
            for a in (0, 1):
                for sub in itertools.product((0, 1), repeat=k - 1):
                    st.append((u, tuple(sorted(((partner,) if a else ()) + tuple(p for Q, b in zip(others, sub) if b for p in Q)))))
        return st
    parts = {}; total_terms = 0
    for i in range(k):
        for (u, N) in states_of(i):
            for j in slots_of(V, u):
                ins = [q for q in range(k) if j in wins[q] and (j + 1) % V in wins[q]]
                key = ('pair', i) if (not ins or ins[0] == i) else ('cross', tuple(sorted((i, ins[0]))))
                parts.setdefault(key, []).append((u, j, N)); total_terms += 1
    assert total_terms == 2 * k * 2 ** k * (V - 4)
    tot_bound = 0; t0 = time.time(); summary = []
    for key, sl in sorted(parts.items()):
        E = LEnc(V)
        if key[0] == 'cross':
            f5, f6 = fam(V, ys[key[1][0]], ys[key[1][1]])
            for Q in f5: E.add_R(Q)
            for s in f6: E.add_GP(s)
            B = 2 ** (k - 2) * 40
        else: B = 2 ** (k - 1) * (4 + 2 * (V - 7 * k))
        lits = [x for (u, j, N) in sl for x in (E.slot(u, j, N)[0], -E.slot(u, j, N)[1])]; res = []
        for T in (B + 1, B):
            cnf = CardEnc.atleast(lits=lits, bound=T + len(sl), top_id=E.n, encoding=EncType.totalizer); ans = []
            for cls in (Cadical153, Glucose4):
                S = cls(bootstrap_with=E.cl + cnf.clauses); r_ = S.solve()
                if r_: assert sum(slot_value(E.model_chi(S.get_model()), V, u, j, N) for u, j, N in sl) >= T
                ans.append('SAT' if r_ else 'UNSAT'); S.delete()
            assert len(set(ans)) == 1; res.append(ans[0])
        tot_bound += B; summary.append(f'{key[0]}{key[1]}: {len(sl)} terms, >= {B+1} {res[0]}, >= {B} {res[1]}')
    out(f'V={V} pairs at {ys}: the parts partition all {total_terms} (slot,state) terms. ' + ' | '.join(summary))
    out(f'   sum of the part maxima = {tot_bound} = {2**k} * {tot_bound / 2**k:g}; Theorem L bound kV-2k^2-3k = {k*V-2*k*k-3*k}  (cross parts: relabelled 7 five-sets + 17 six-sets; pair parts: no constraints; CaDiCaL 1.5.3 and Glucose 4 agree)  [{time.time()-t0:.0f}s]')
