"""Referee's own CNF for 'gadget value >= bound+1' (own slot encoding from gadgets.py, pysat totalizer for the cardinality),
Glucose4 DRUP proofs, checked by the referee's own checker (drupcheck.py).  Also the SAT witness at the bound, whose
pattern is re-evaluated by the plain evaluator (lemmam.py) to confirm the value."""
import sys, numpy as np
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from gadgets import gadget_SA, gadget_SS, flatten
import lemmam as L, drupcheck as D

def cnf_for(states, V):
    sets, slots, phis = flatten(states, V)
    nv = len(sets); cl = []; lits = []; const = 0
    def L_(i, s): return (i + 1) * s
    for quad in slots:
        p = nv + 1; m = nv + 2; nv += 2
        ls = [L_(i, s) for (i, s) in quad]
        cl += [[-p, l] for l in ls] + [[p] + [-l for l in ls]]
        cl += [[-m, -l] for l in ls] + [[m] + ls]
        lits += [p, p, -m, -m]; const -= 2                 # 2(p - m) = 2p + 2(1 - m) - 2
    for (coef, i, s) in phis:
        if coef > 0: lits.append(L_(i, s))
        else: lits.append(-L_(i, s)); const -= 1          # -[lit] = [not lit] - 1
    return sets, nv, cl, lits, const

def evaluate(states, V, chi):
    tot = 0
    for sl, ph in states:
        for (y, j, N) in sl: tot += 2 * L.slot(chi, y, j, N)
        for (c, (S, s)) in ph: tot += c * (1 if chi.br(S, ()) == s else 0)
    return tot

for name, states, V, bound in (('SA', gadget_SA(21, 0, (9, 10)), 21, 36), ('SS', gadget_SS(21, 0, 10), 21, 12)):
    sets, nv, cl, lits, const = cnf_for(states, V)
    for K, expect in ((bound + 1, False), (bound, True)):
        card = CardEnc.atleast(lits=lits, bound=K - const, top_id=nv, encoding=EncType.totalizer)
        allcl = cl + card.clauses; top = max(nv, card.nv)
        S = Glucose4(bootstrap_with=allcl, with_proof=not expect); r = S.solve()
        print(f'{name}: 2*sum >= {K}: {"SAT" if r else "UNSAT"} (expected {"SAT" if expect else "UNSAT"}); {top} vars, {len(allcl)} clauses')
        assert r == expect
        if not r:
            fn = f'own_cert_{name}_ge{K}'
            open(fn + '.cnf', 'w').write(f'p cnf {top} {len(allcl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in allcl))
            open(fn + '.drup', 'w').write('\n'.join(S.get_proof()) + '\n')
            ok, msg = D.check(fn + '.cnf', fn + '.drup'); print('   own checker:', 'VERIFIED' if ok else 'FAILED', msg)
        else:
            model = set(S.get_model())
            vals = {S_: 1 if (i + 1) in model else -1 for i, S_ in enumerate(sets)}
            # complete to a full sign function (other 4-sets arbitrary) and re-evaluate with the plain evaluator
            import itertools
            full = {T: 1 for T in itertools.combinations(range(V), 4)}; full.update(vals)
            chi = L.Chi(V, full); val = evaluate(states, V, chi)
            print(f'   witness re-evaluated by lemmam.py: 2*sum = {val} (per ordering {val/(2*len(states))})')
        S.delete()
