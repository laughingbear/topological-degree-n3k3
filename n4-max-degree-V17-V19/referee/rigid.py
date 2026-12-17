"""C3 rigidity: enumerate uniform rank-4 chirotopes on V labels (closed V-gon C_0..C_{V-1}), all 3-term GP relations,
with J_a := sum over cells of the path C_{a+1}..C_{a-1} of s * [-C_a in cone] >= C(m,2) for every vertex a.
(For real maps J_a = deg for every a, by L1; so every real map with deg = C(m,2) is a model.)"""
import sys, itertools
sys.dont_write_bytecode = True
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
import mylib as L

def perm_sign(seq): return L.perm_sign(seq)

def build(V, vertices='all'):
    var = {q: k+1 for k, q in enumerate(itertools.combinations(range(V), 4))}
    top = len(var); cls = []
    def lit(tup, sign):
        s = perm_sign(tup) * sign; v = var[tuple(sorted(tup))]; return v if s > 0 else -v
    for a, b in itertools.combinations(range(V), 2):
        rest = [x for x in range(V) if x not in (a, b)]
        for x1, x2, x3, x4 in itertools.combinations(rest, 4):
            tups = [(a, b, x1, x2), (a, b, x3, x4), (a, b, x1, x3), (a, b, x2, x4), (a, b, x1, x4), (a, b, x2, x3)]
            ps = [perm_sign(t) for t in tups]; vs = [var[tuple(sorted(t))] for t in tups]
            for bits in itertools.product((1, -1), repeat=6):
                c = [ps[k]*bits[k] for k in range(6)]
                if c[0]*c[1] == -c[2]*c[3] == c[4]*c[5]:
                    cls.append([-vs[k] if bits[k] > 0 else vs[k] for k in range(6)])
    m = (V-1)//2; K = m*(m-1)//2
    for a in (range(V) if vertices == 'all' else [0]):
        n = V-1; lits = []
        for i in range(1, n):
            for j in range(i+2, n):
                g = tuple((a+x) % V for x in (i, i+1, j, j+1))
                for d in (1, -1):
                    top += 1; ind = top
                    cond = [lit(g, d)]
                    for k in range(4):
                        t = list(g); t[k] = a       # det(.., -C_a, ..) has sign d  <=>  det(.., C_a, ..) has sign -d
                        cond.append(lit(tuple(t), -d))
                    if d > 0:
                        for c in cond: cls.append([-ind, c])
                        lits.append(ind)
                    else:
                        cls.append([ind] + [-c for c in cond]); lits.append(-ind)
        ncell = len(lits)//2
        enc = CardEnc.atleast(lits=lits, bound=K+ncell, top_id=top, encoding=EncType.seqcounter)
        cls += enc.clauses; top = max(top, enc.nv)
    return var, top, cls

if __name__ == '__main__':
    V = int(sys.argv[1]); cap = int(sys.argv[2]); which = sys.argv[3] if len(sys.argv) > 3 else 'all'
    var, top, cls = build(V, which)
    alt = L.chirotope(L.moment(V))
    sols = []
    with Solver(name='cadical153', bootstrap_with=cls) as s:
        while len(sols) < cap and s.solve():
            mod = s.get_model(); sol = {q: (1 if mod[v-1] > 0 else -1) for q, v in var.items()}
            sols.append(sol)
            s.add_clause([-v if sol[q] > 0 else v for q, v in var.items()])
        exhausted = len(sols) < cap
    isalt = [all(sol[q] == alt[q] for q in var) for sol in sols]
    # number of negative facets of each solution
    facets = [(i, j) for i in range(V) for j in range(i+2, V) if not (i == 0 and j == V-1)]
    negf = sorted(set(sum(1 for (i, j) in facets if L.chi(sol, (i, (i+1) % V, j, (j+1) % V)) < 0) for sol in sols))
    print(f'V={V} vertices={which}: {len(sols)} extremal chirotopes{" (exhaustive)" if exhausted else " (CAPPED)"}; '
          f'alternating among them: {sum(isalt)}; #negative facets over solutions: {negf}', flush=True)
    if exhausted and len(sols) == 1:
        # write the CNF with the blocking clause for a DRAT-checked exhaustiveness proof
        fn = f'/home/claude/review46/work/cnf/rigid_V{V}_{which}_blocked.cnf'
        sol = sols[0]; allc = cls + [[-v if sol[q] > 0 else v for q, v in var.items()]]
        with open(fn, 'w') as f:
            f.write(f'p cnf {top} {len(allc)}\n')
            for c in allc: f.write(' '.join(map(str, c)) + ' 0\n')
        print('wrote', fn)
