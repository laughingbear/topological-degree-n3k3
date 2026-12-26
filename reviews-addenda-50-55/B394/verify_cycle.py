# Independent check (lib.py only, no solver) of a stored sign solution with a cycle of comparisons.
import sys, json, itertools
from lib import *
pats = {(1,1,1,1,1): (0,1,2,3,4), (-1,1,1,1,1): (1,2,3,4,0), (-1,-1,1,1,1): (2,3,4,0,1), (-1,-1,-1,1,1): (3,4,0,1,2), (-1,-1,-1,-1,1): (4,0,1,2,3)}
allowed = set()
for p, o in pats.items():
    for q in (p, tuple(-x for x in p)): allowed.add((q, o)); allowed.add((q, o[::-1]))
for fn in sys.argv[1:]:
    d = json.load(open(fn)); m = d['m']; n = m + 2; u, v = m, m + 1
    chi = {tuple(map(int, k.split('_'))): s for k, s in d['chi'].items()}
    assert len(chi) == len(list(itertools.combinations(range(n), 5)))
    relbad = sum(not rel_ok(chi, A, X) for A, X in relations(n)); nrel = sum(1 for _ in relations(n))
    poly = all(chi[t + (u, v)] == 1 for t in itertools.combinations(range(m), 3))
    quads = list(itertools.combinations(range(m), 4)); inside = all(chi[Q + (u,)] == chi[Q + (v,)] for Q in quads)
    D = {Q: -chi[Q + (v,)] for Q in quads}
    def before(Qa, Qb):
        A = tuple(sorted(set(Qa) & set(Qb))); a = next(x for x in Qa if x not in A); b = next(x for x in Qb if x not in A)
        return c(chi, A + (a, b)) * psign(A + (a,)) * psign(A + (b,)) * chi[Qa + (v,)] * chi[Qb + (v,)] == 1
    cyc = [tuple(q) for q in d['cycle']]
    cyc_ok = all(len(set(cyc[i]) & set(cyc[(i+1) % len(cyc)])) == 3 and before(cyc[i], cyc[(i+1) % len(cyc)]) for i in range(len(cyc)))
    # R5 on every five-set (order of its five quadruples from the comparisons must be a total order and of one of the 20 types)
    r5bad = 0
    for Pt in itertools.combinations(range(m), 5):
        Qs = [tuple(x for x in Pt if x != y) for y in Pt]
        rank = [sum(before(Qs[j], Qs[i]) for j in range(5) if j != i) for i in range(5)]
        if sorted(rank) != [0, 1, 2, 3, 4]: r5bad += 1; continue
        o = tuple(sorted(range(5), key=lambda i: rank[i])); dirs = tuple(D[Q] for Q in Qs)
        # table is in B390's convention (direction = -D); it is closed under flipping all five signs
        r5bad += (dirs, o) not in allowed
    # stars of triples: comparisons transitive
    starbad = 0
    for A in itertools.combinations(range(m), 3):
        Qs = [tuple(sorted(A + (w,))) for w in range(m) if w not in A]
        rank = sorted(sum(before(Qs[j], Qs[i]) for j in range(len(Qs)) if j != i) for i in range(len(Qs)))
        starbad += rank != list(range(len(Qs)))
    print(f"{fn}: m={m} relations violated {relbad} of {nrel}; polygon signs ok {poly}; chi(Q,u)=chi(Q,v) for all Q: {inside}; cycle of length {len(cyc)} confirmed: {cyc_ok}; five-sets against R5: {r5bad}; triples whose star is not a line: {starbad}")
    print("   cycle:", cyc, " corners used:", sorted(set(x for q in cyc for x in q)))
