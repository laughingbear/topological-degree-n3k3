"""Referee's own SAT encoding of the system "F_R + two sets" over a K-column window at rung R/2, with the gain constraint.
Usage: python3 -I sat_cross.py R K G   -> SAT/UNSAT for 'total gain of the K columns >= G'.
Encoding: one boolean per sorted 4-set (true = chi +1). Each three-term relation: 16 clauses forbidding 'all three terms equal'.
Sink indicators p_{r,k}, m_{r,k} defined by equivalences; sum p - sum m >= G by a cardinality constraint.
"""
import sys, itertools, os, time
sys.path.insert(0, os.path.dirname(__file__))
from myprop import all_relations, relation_terms, cell_tuples, psign
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

def build(R, K, G, extra_units=None):
    pool = IDPool()
    def var(t):
        k = tuple(sorted(t))
        return pool.id(('chi', k))
    def lit(t, s):          # literal 'chi(ordered t) == s'
        return var(t) * s * psign(t)
    cnf = CNF()
    rels = all_relations(R, K)
    for sig, rest in rels:
        T = relation_terms(sig, rest)
        # forbid all three terms equal to e (e = +1 and e = -1)
        for e in (1, -1):
            for a in (1, -1):
                for b in (1, -1):
                    for c in (1, -1):
                        # term1: x1*y1*k1 = e  <=> y1 = e*k1*x1 ; forbid (x1=a, y1=e*k1*a, x2=b, ..., )
                        cl = []
                        for (x, y, k), s in zip(T, (a, b, c)):
                            cl.append(-lit(x, s)); cl.append(-lit(y, e * k * s))
                        cnf.append(cl)
    plus = []; minus = []
    for k in range(K):
        for r in range(1, R + 1):
            Gc, subs = cell_tuples(R, r, k)
            p = pool.id(('p', r, k)); m = pool.id(('m', r, k))
            conj = [lit(Gc, 1)] + [lit(x, -1) for x in subs]
            # p <-> AND(conj)
            for l in conj:
                cnf.append([-p, l])
            cnf.append([p] + [-l for l in conj])
            conj2 = [lit(Gc, -1)] + [lit(x, 1) for x in subs]
            for l in conj2:
                cnf.append([-m, l])
            cnf.append([m] + [-l for l in conj2])
            plus.append(p); minus.append(m)
    # sum p - sum m >= G  <=>  sum p + sum(not m) >= G + len(minus)
    lits = plus + [-m for m in minus]
    bound = G + len(minus)
    if bound > len(lits):
        cnf.append([])  # impossible
    else:
        card = CardEnc.atleast(lits=lits, bound=bound, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(card.clauses)
    if extra_units:
        for t, s in extra_units:
            cnf.append([lit(t, s)])
    return cnf, pool, len(rels)

if __name__ == "__main__":
    R, K, G = map(int, sys.argv[1:4])
    t = time.time()
    cnf, pool, nrel = build(R, K, G)
    print(f"R={R} K={K} gain>={G}: {nrel} relations, {len(cnf.clauses)} clauses, {pool.top} vars [{time.time()-t:.1f}s build]", flush=True)
    with Cadical153(bootstrap_with=cnf.clauses) as s:
        res = s.solve()
        print("RESULT:", "SAT" if res else "UNSAT", f"[{time.time()-t:.1f}s]")
        if res:
            model = set(l for l in s.get_model() if l > 0)
            gains = []
            for k in range(K):
                g = sum(1 for r in range(1, R + 1) if pool.id(('p', r, k)) in model) - sum(1 for r in range(1, R + 1) if pool.id(('m', r, k)) in model)
                gains.append(g)
            print("  column gains of the model:", gains)
