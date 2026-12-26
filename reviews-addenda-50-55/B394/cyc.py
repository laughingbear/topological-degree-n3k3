# Item 4: a solution of the full sign model whose comparisons of change times contain a cycle?   usage: cyc.py m inside|general [solver]
# comparison (derived in REPORT): for Qa = A+a, Qb = A+b (A = common triple):  T(Qa) < T(Qb)  <=>  chi(A,a,b) * eps_a * eps_b * chi(Qa,v) * chi(Qb,v) = +
# (order along the half circle of height functions lambda*h0 + mu*h1; for changes inside the window it is the order of time)
import sys, itertools, time
from pysat.solvers import Solver
from lib import psign, relations
m = int(sys.argv[1]); mode = sys.argv[2]; sname = sys.argv[3] if len(sys.argv) > 3 else 'cadical153'
u, v = m, m+1; n = m+2; keys = list(itertools.combinations(range(n), 5)); var = {t: i+1 for i, t in enumerate(keys)}; cnt = [len(keys)]; cl = []
def new(): cnt[0] += 1; return cnt[0]
def lit(seq): return psign(seq) * var[tuple(sorted(seq))]
for t in itertools.combinations(range(m), 3): cl.append([var[t + (u, v)]])
quads = list(itertools.combinations(range(m), 4))
if mode == 'inside':
    for Q in quads: cl.extend([[-var[Q + (u,)], var[Q + (v,)]], [var[Q + (u,)], -var[Q + (v,)]]])
nrel = 0
for A, X in relations(n):
    x1, x2, x3, x4 = X; ts = []; nrel += 1
    for (p, q), sg in ((((x1, x2), (x3, x4)), 1), (((x1, x3), (x2, x4)), -1), (((x1, x4), (x2, x3)), 1)):
        l1, l2 = lit(A + p), lit(A + q); t = new(); cl.extend([[-t, -l1, l2], [-t, l1, -l2], [t, l1, l2], [t, -l1, -l2]]); ts.append(sg * t)
    cl.extend([ts, [-x for x in ts]])
def xor3eq(l1, l2, l3):      # z <-> product of the three signs is +   (number of false literals even)
    z = new()
    for s1 in (1, -1):
        for s2 in (1, -1):
            for s3 in (1, -1):
                even = ((s1 < 0) + (s2 < 0) + (s3 < 0)) % 2 == 0
                cl.append([-s1*l1, -s2*l2, -s3*l3, z if even else -z])
    return z
bef = {}
for A in itertools.combinations(range(m), 3):
    for a, b in itertools.combinations([w for w in range(m) if w not in A], 2):
        Qa = tuple(sorted(A + (a,))); Qb = tuple(sorted(A + (b,))); e = psign(A + (a,)) * psign(A + (b,))
        z = xor3eq(e * lit(A + (a, b)), var[Qa + (v,)], var[Qb + (v,)]); bef[(Qa, Qb)] = z; bef[(Qb, Qa)] = -z
base = list(cl)
with Solver(name=sname, bootstrap_with=base) as S:
    r0 = S.solve(); nb = len(bef) // 2
L = int(sys.argv[4]) if len(sys.argv) > 4 else 0
inS = {Q: new() for Q in quads}
if L == 0:
    cl.append(list(inS.values()))
    for Q in quads:
        outs = []
        for Q2 in quads:
            if (Q, Q2) in bef:
                y = new(); outs.append(y); cl.extend([[-y, inS[Q2]], [-y, bef[(Q, Q2)]]])
        cl.append([-inS[Q]] + outs)
else:       # a closed directed walk of exactly L steps (contains a cycle of length <= L)
    pos = [{Q: new() for Q in quads} for _ in range(L)]
    for i in range(L):
        cl.append(list(pos[i].values()))
        for Q in quads:
            cl.append([-pos[i][Q], inS[Q]])
            for Q2 in quads:
                if (Q, Q2) in bef: cl.append([-pos[i][Q], -pos[(i+1) % L][Q2], bef[(Q, Q2)]])
                else: cl.append([-pos[i][Q], -pos[(i+1) % L][Q2]])
t0 = time.time()
with Solver(name=sname, bootstrap_with=cl) as S:
    r = S.solve()
    print(f"m={m} {mode} {sname} L={L}: full model alone {'SAT' if r0 else 'UNSAT'}; relations={nrel} compared pairs={nb}; with a cycle of comparisons: {'SAT (cycle exists)' if r else 'UNSAT (no cycle)'}  {time.time()-t0:.1f}s", flush=True)
    if r:
        M = set(x for x in S.get_model() if x > 0); Sset = [Q for Q in quads if inS[Q] in M]
        # extract a shortest directed cycle inside the model
        succ = {Q: [Q2 for Q2 in quads if (Q, Q2) in bef and ((bef[(Q, Q2)] in M) if bef[(Q, Q2)] > 0 else (-bef[(Q, Q2)] not in M))] for Q in quads}
        best = None
        for st in quads:
            from collections import deque
            par = {st: None}; dq = deque([st]); found = None
            while dq and found is None:
                x = dq.popleft()
                for y in succ[x]:
                    if y == st: found = x; break
                    if y not in par: par[y] = x; dq.append(y)
            if found is not None:
                cyc = []; x = found
                while x is not None: cyc.append(x); x = par[x]
                cyc = cyc[::-1]
                if best is None or len(cyc) < len(best): best = cyc
        print("   shortest cycle in this solution (each changes before the next, last before first):", best)
        import json
        json.dump({"m": m, "mode": mode, "chi": {"_".join(map(str, t)): (1 if var[t] in M else -1) for t in keys}, "cycle": best}, open(f"cycle_m{m}_{mode}_L{L}.json", "w"))
