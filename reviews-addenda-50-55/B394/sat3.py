# Item 3a: is there a weak solution on m corners whose translation violates a three-term relation?  Own encoding (python-sat).
# usage: sat3.py m mode solver   mode: line (total order of all quadruple times) | local (order only inside every five-set and every star of a triple)
#                                       | noline (no transitivity at all) | sanity (line, without "a relation is violated")
import sys, itertools, time
from pysat.solvers import Solver
from lib import psign, relations
m = int(sys.argv[1]); mode = sys.argv[2]; sname = sys.argv[3] if len(sys.argv) > 3 else 'cadical153'
u, v = m, m+1; n = m+2
cnt = [0]; cl = []
def new():
    cnt[0] += 1; return cnt[0]
quads = list(itertools.combinations(range(m), 4))
Dv = {Q: new() for Q in quads}            # true = direction + (my F convention)
bv = {}
for Q1, Q2 in itertools.combinations(quads, 2): bv[(Q1, Q2)] = new()     # true = T[Q1] < T[Q2]
def before(Q1, Q2): return bv[(Q1, Q2)] if Q1 < Q2 else -bv[(Q2, Q1)]
def trans(tri):
    for a, b, c_ in itertools.permutations(tri, 3):
        cl.append([-before(a, b), -before(b, c_), before(a, c_)])
if mode in ('line', 'sanity'):
    for tri in itertools.combinations(quads, 3): trans(tri)
elif mode == 'fiveonly':
    for Pt in itertools.combinations(range(m), 5):
        for tri in itertools.combinations([tuple(x for x in Pt if x != y) for y in Pt], 3): trans(tri)
elif mode == 'local':
    for Pt in itertools.combinations(range(m), 5):
        for tri in itertools.combinations([tuple(x for x in Pt if x != y) for y in Pt], 3): trans(tri)
    for A in itertools.combinations(range(m), 3):
        for tri in itertools.combinations([tuple(sorted(A + (w,))) for w in range(m) if w not in A], 3): trans(tri)
# R5 from the table of B390 (20 types).  His direction = minus mine; the table is closed under flipping all five directions, so it reads the same.
pats = {(1,1,1,1,1): (0,1,2,3,4), (-1,1,1,1,1): (1,2,3,4,0), (-1,-1,1,1,1): (2,3,4,0,1), (-1,-1,-1,1,1): (3,4,0,1,2), (-1,-1,-1,-1,1): (4,0,1,2,3)}
allowed = set()
for p, o in pats.items():
    for q in (p, tuple(-x for x in p)):
        allowed.add((q, o)); allowed.add((q, o[::-1]))
assert len(allowed) == 20
for Pt in itertools.combinations(range(m), 5):
    Qs = [tuple(x for x in Pt if x != Pt[i]) for i in range(5)]
    for dirs in itertools.product((1, -1), repeat=5):
        for o in itertools.permutations(range(5)):
            if (dirs, o) in allowed: continue
            # forbid: directions = dirs and consecutive order o   (consecutive pairs suffice when the order inside the five-set is transitive;
            # in mode noline all 10 pairs are used)
            c_ = [(-Dv[Qs[i]] if dirs[i] == 1 else Dv[Qs[i]]) for i in range(5)]
            if mode == 'noline': prs = [(o[i], o[j]) for i in range(5) for j in range(i+1, 5)]
            else: prs = [(o[i], o[i+1]) for i in range(4)]
            c_ += [-before(Qs[x], Qs[y]) for x, y in prs]
            cl.append(c_)
# translation
chi = {}
def X3(a, b, c_, neg):      # new var z <-> a xor b xor c_ xor neg
    z = new()
    for sa in (1, -1):
        for sb in (1, -1):
            for sc in (1, -1):
                par = ((sa < 0) + (sb < 0) + (sc < 0)) % 2      # number of false inputs
                val = (3 - ((sa < 0) + (sb < 0) + (sc < 0))) % 2 ^ neg     # xor of inputs, then neg
                cl.append([-sa*a, -sb*b, -sc*c_, z if val else -z])
    return z
TRUE = new(); cl.append([TRUE])
for t in itertools.combinations(range(m), 3): chi[t + (u, v)] = TRUE
for Q in quads: chi[Q + (u,)] = -Dv[Q]; chi[Q + (v,)] = -Dv[Q]      # chi(Q,u) = chi(Q,v) = -D (my convention) = direction of B390
for Pt in itertools.combinations(range(m), 5):
    a, b = Pt[3], Pt[4]; A = Pt[:3]; Qa = A + (a,); Qb = A + (b,)
    # chi(Pt) = D_a D_b sign(T_b - T_a): true iff (Da xor Db xor before(a,b)) is true  [product of three signs is + iff number of minus signs is even]
    chi[Pt] = X3(Dv[Qa], Dv[Qb], before(Qa, Qb), 0)   # xor of three booleans true <=> odd number true <=> even number of minus <=> product +
def lit(seq):
    return psign(seq) * chi[tuple(sorted(seq))]
def prod(l1, l2):     # z <-> (l1 == l2)
    z = new(); cl.extend([[-z, -l1, l2], [-z, l1, -l2], [z, l1, l2], [z, -l1, -l2]]); return z
viol = []; nrel = 0
for A, X in relations(n):
    x1, x2, x3, x4 = X; nrel += 1
    t1 = prod(lit(A + (x1, x2)), lit(A + (x3, x4))); t2 = -prod(lit(A + (x1, x3)), lit(A + (x2, x4))); t3 = prod(lit(A + (x1, x4)), lit(A + (x2, x3)))
    w = new(); viol.append(w)
    cl.extend([[-w, -t1, t2], [-w, t1, -t2], [-w, -t2, t3], [-w, t2, -t3]])
if mode not in ('sanity', 'real'): cl.append(viol)
if mode == 'real':      # validation of the encoding: true data of random real examples must satisfy every clause and violate no relation
    import random
    from lib import rand_polygon, F, sgn
    rng = random.Random(7); good = 0; N = int(sys.argv[4]) if len(sys.argv) > 4 else 20
    with Solver(name=sname, bootstrap_with=cl) as S:
        for it in range(N):
            P = rand_polygon(m, rng); s = [rng.randint(-9999, 9999) for _ in range(m)]; d = [rng.randint(-9999, 9999) for _ in range(m)]
            T = {Q: -F(P, Q, s)/F(P, Q, d) for Q in quads}; D = {Q: sgn(F(P, Q, d)) for Q in quads}
            assert len(set(T.values())) == len(T)
            ass = [Dv[Q]*D[Q] for Q in quads] + [bv[k] if T[k[0]] < T[k[1]] else -bv[k] for k in bv]
            r1 = S.solve(assumptions=ass); r2 = S.solve(assumptions=ass + [-w for w in viol]); r3 = any(S.solve(assumptions=ass + [w]) for w in viol[:40])
            good += (r1 and r2 and not r3)
    print(f"m={m} real examples: {good} of {N} satisfy all weak clauses with no relation violated (first 40 relations also tested one by one)"); sys.exit()
t0 = time.time()
with Solver(name=sname, bootstrap_with=cl) as S:
    r = S.solve()
    print(f"m={m} mode={mode} solver={sname} vars={cnt[0]} clauses={len(cl)} relations={nrel} -> {'SAT' if r else 'UNSAT'}  {time.time()-t0:.1f}s", flush=True)
    if r and mode != 'sanity':
        M = set(x for x in S.get_model() if x > 0)
        k = next(i for i, w in enumerate(viol) if w in M); print("   violated relation (A, X):", list(relations(n))[k])
