# Referee: SAT attack on the Pair / Triple Lemma in the chirotope relaxation.
#   S(U) = deg(C) - deg(C^(U)); both degrees are read at the view of vertex 0 (0 not in U): deg = M_4(0) for the chirotope chi,
#   and for the reoriented chirotope chi'(S) = chi(S) * (-1)^{|S & U|}.
#   python3 pairsat.py V K size [all]   -> for every U of the given size (up to rotation, 0 not in U): is S(U) >= K satisfiable?
# UNSAT for all U  =>  S(U) <= K-1 for all real maps on C(V,4) (U up to rotation; -S by reflection).
import sys, itertools, time
sys.path.insert(0, '/home/claude/ref')
from f5_mine import Model
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
V, K, size = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); allgp = 'all' in sys.argv
def terms(M, U):
    fl = lambda t: M.lit(t) * (-1) ** len(set(t) & set(U))
    pos = []; neg = []
    for i in range(1, V - 1):
        for j in range(i + 2, V - 1):
            G = (i, i + 1, j, j + 1); s = fl(G); rep = []
            for k in range(4):
                H = list(G); H[k] = 0; rep.append(fl(tuple(H)))
            pos.append(M.conj([s] + [-r for r in rep])); neg.append(M.conj([-s] + rep))
    return pos, neg
seen = set(); res = []
for U in itertools.combinations(range(1, V), size):
    # canonical form under rotation (as a subset of Z_V)
    canon = min(tuple(sorted((x + r) % V for x in U)) for r in range(V))
    if canon in seen: continue
    seen.add(canon)
    M = Model(V, allgp); p0, n0 = terms(M, ()); p1, n1 = terms(M, U)
    lits = p0 + [-x for x in n0] + n1 + [-x for x in p1]; bound = K + len(n0) + len(p1)
    t = time.time(); S = Cadical153(bootstrap_with=M.cl)
    if bound > len(lits): r = False
    else:
        for c in CardEnc.atleast(lits=lits, bound=bound, top_id=M.n, encoding=EncType.totalizer).clauses: S.add_clause(c)
        r = S.solve()
    S.delete(); res.append(r)
    print(f"  V={V} U={U} S(U)>={K}: {'SAT' if r else 'UNSAT'} ({time.time()-t:.0f}s)", flush=True)
b = (V - 3) // 2
print(f"V={V} b={b} |U|={size} GP={'all 6-sets' if allgp else 'through 0'}: S(U) >= {K} is {'SAT for some U' if any(res) else 'UNSAT for every U => S(U) <= ' + str(K-1) + ' PROVED for real maps'}", flush=True)
