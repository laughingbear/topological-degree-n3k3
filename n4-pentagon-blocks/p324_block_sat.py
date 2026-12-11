# P320: second encoder for cyclic / window maxima of signed sinks under ALL 3-term GP relations. usage: p320_cyclic_sat.py n m T cyc|win [tl]
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n, m, T, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
npts = n + m - 1                                     # block: columns (3,4),(4,5),(5,6),...,(m+2,m+3); extra points 5..n+m-2
pts = list(range(npts)); var = {S: i+1 for i, S in enumerate(itertools.combinations(pts, 4))}; nv = [len(var)]; cl = []
def new(): nv[0] += 1; return nv[0]
def lit(t):                                          # literal "chi(t) = +" for an ordered tuple t
    inv = sum(1 for a in range(4) for b in range(a+1, 4) if t[a] > t[b]); v = var[tuple(sorted(t))]; return v if inv % 2 == 0 else -v
prod = {}
def eq(a, b):                                        # variable e <-> (a == b), cached
    key = (min(a, b), max(a, b))
    if key not in prod:
        e = new(); prod[key] = e; cl.extend([[-e, -a, b], [-e, a, -b], [e, a, b], [e, -a, -b]])
    return prod[key]
t0 = time.time()
for six in itertools.combinations(pts, 6):
    for sig in itertools.combinations(six, 2):
        a, b, c, d = [x for x in six if x not in sig]
        e1 = eq(lit(sig+(a, b)), lit(sig+(c, d))); e2 = eq(lit(sig+(a, c)), lit(sig+(b, d))); e3 = eq(lit(sig+(a, d)), lit(sig+(b, c)))
        # terms: t1 = +1 iff e1, t2 = -(+1 iff e2) = +1 iff not e2, t3 = +1 iff e3; forbid t1 = t2 = t3
        cl.append([-e1, e2, -e3]); cl.append([e1, -e2, e3])
cols = [(3, 4), (4, 5)] + [(n+q, n+q+1) for q in range(m-2)]
rowsets = [[1], [1, 2]] + [list(range(1, n-1))] * (m - 2)
obj = []
for (J, K) in cols:
    for i in rowsets[cols.index((J, K))]:
        G = (i, i+1, J, K); g = lit(G); subs = [lit(G[:a] + (0,) + G[a+1:]) for a in range(4)]
        P = new(); N = new()
        cl.append([-P, g]); [cl.append([-P, -s]) for s in subs]; cl.append([P, -g] + subs)
        cl.append([-N, -g]); [cl.append([-N, s]) for s in subs]; cl.append([N, g] + [-s for s in subs])
        obj += [P, -N]
enc = CardEnc.atleast(obj, bound=T + len(obj)//2, top_id=nv[0], encoding=EncType.totalizer)
s = Cadical153(bootstrap_with=cl + enc.clauses); tb = time.time() - t0
r = s.solve(); print(f"n={n} m={m} {mode} T>={T}: {'SAT' if r else 'UNSAT'}  [build {tb:.0f}s, solve {time.time()-t0-tb:.0f}s, vars {max(nv[0], enc.nv)}, clauses {len(cl)+len(enc.clauses)}]", flush=True)
