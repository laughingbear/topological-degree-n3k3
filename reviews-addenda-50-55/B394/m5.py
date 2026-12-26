# Five corners with u and v, exhaustive.  (a) which (directions, order of times) translate into a chirotope  (b) all chirotopes on the 7 elements
import itertools
from fractions import Fraction as Fr
from lib import *
m = 5; n = 7; Pt = (0, 1, 2, 3, 4); Qs = [tuple(x for x in Pt if x != i) for i in range(5)]
pats = {(1,1,1,1,1): (0,1,2,3,4), (-1,1,1,1,1): (1,2,3,4,0), (-1,-1,1,1,1): (2,3,4,0,1), (-1,-1,-1,1,1): (3,4,0,1,2), (-1,-1,-1,-1,1): (4,0,1,2,3)}
allowed = set()
for p, o in pats.items():
    for q in (p, tuple(-x for x in p)): allowed.add((q, o)); allowed.add((q, o[::-1]))
rels = list(relations(n))
good = set(); indep = set(); chis = {}
for dirs in itertools.product((1, -1), repeat=5):
    for o in itertools.permutations(range(5)):
        T = {Qs[o[k]]: Fr(k) for k in range(5)}; D = {Qs[i]: dirs[i] for i in range(5)}
        vals = {five_sign(Pt, ia, ib, T, D) for ia, ib in itertools.permutations(range(5), 2)}
        if len(vals) == 1: indep.add((dirs, o))
        chi = translate(5, T, D)
        if all(rel_ok(chi, A, X) for A, X in rels): good.add((dirs, o)); chis[(dirs, o)] = tuple(sorted(chi.items()))
print("(a) of 3840 (directions, order): translation is a chirotope for", len(good), "; equals the 20 types of the R5 table:", good == allowed)
print("    the sign of the five corners is the same from all 20 ordered pairs of quadruples for", len(indep), "; equals the table:", indep == allowed)
print("    all 20 types of the table translate into a chirotope:", allowed <= good)
print("    the 20 types give", len(set(chis.values())), "different chirotopes")
# which single relations cut what: relations with A = two corners + u and X containing v  <-> 'directions change sign at most once'
def nchg(d): return sum(d[i] != d[i+1] for i in range(4))
dirs_ok_rel = set(); 
for dirs in itertools.product((1, -1), repeat=5):
    D = {Qs[i]: dirs[i] for i in range(5)}; T = {Qs[i]: Fr(i) for i in range(5)}
    chi = translate(5, T, D)
    if all(rel_ok(chi, A, X) for A, X in rels if 5 in A and 6 in X): dirs_ok_rel.add(dirs)
print("    relations with A = {i,j,u}, X = {a,b,c,v} (10 of them, they involve directions only) hold for", len(dirs_ok_rel), "direction vectors; = 'at most one sign change along 0..4':",
      dirs_ok_rel == {d for d in itertools.product((1, -1), repeat=5) if nchg(d) <= 1})
# (b) all chirotopes with the polygon signs
keys = [t for t in itertools.combinations(range(n), 5) if not (5 in t and 6 in t)]
allchi = set()
for bits in itertools.product((1, -1), repeat=len(keys)):
    chi = {t: 1 for t in itertools.combinations(range(n), 5)}; chi.update(zip(keys, bits))
    if all(rel_ok(chi, A, X) for A, X in rels): allchi.add(tuple(sorted(chi.items())))
inside = {x for x in allchi if all(dict(x)[Q + (5,)] == dict(x)[Q + (6,)] for Q in Qs)}
print("(b) chirotopes on 5 corners + u + v with the polygon signs:", len(allchi), "of", 2**len(keys), "; with chi(Q,u) = chi(Q,v) for all Q:", len(inside), "; these are exactly the translations of the 20 types:", inside == set(chis.values()))
# every chirotope from weak data with a window: the 20 types, window cuts at positions a <= b of the order of times
fromweak = set()
for dirs, o in allowed:
    T = {Qs[o[k]]: Fr(k) for k in range(5)}; D = {Qs[i]: dirs[i] for i in range(5)}
    for a in range(6):
        for b in range(a, 6):
            fromweak.add(tuple(sorted(translate(5, T, D, Fr(2*a - 1, 2), Fr(2*b - 1, 2) + Fr(1, 4)).items())))
print("    translations of the 20 types with every window position:", len(fromweak), "; equal to the set of all chirotopes:", fromweak == allchi)
# converse on five corners: every chirotope (all 120) -> order of the five change points along the half circle from the comparison formula,
# directions D = -chi(Q,v): is it one of the 20 types?
def before(chi, Qa, Qb):
    A = tuple(sorted(set(Qa) & set(Qb))); a = next(x for x in Qa if x not in A); b = next(x for x in Qb if x not in A)
    return c(chi, A + (a, b)) * psign(A + (a,)) * psign(A + (b,)) * chi[Qa + (6,)] * chi[Qb + (6,)] == 1
okc = 0
for x in allchi:
    chi = dict(x); rank = [sum(before(chi, Qs[j], Qs[i]) for j in range(5) if j != i) for i in range(5)]
    if sorted(rank) != [0, 1, 2, 3, 4]: continue
    o = tuple(sorted(range(5), key=lambda i: rank[i])); dirs = tuple(-chi[Q + (6,)] for Q in Qs)
    okc += (dirs, o) in allowed
print("    converse: of the", len(allchi), "chirotopes,", okc, "give a total order of the five change points and one of the 20 types (direction := -chi(Q,v))")
