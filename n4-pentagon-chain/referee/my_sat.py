# my_sat.py -- referee's own SAT encoder for "k consecutive columns (window) / closed m-gon on an n-gon base gain >= T",
# with ALL 3-term GP relations on all points and exact two-sided sinks.  Written from CLAIMS.md; encoding differs from the
# shipped p320 (GP relations as 16 blocking clauses of length 6 per relation, no equality variables; sinks as 5-literal
# conjunctions; cardinality via pysat seqcounter on a shifted objective).
# usage: python3 my_sat.py n m T win|cyc  [--model file]   -> prints SAT/UNSAT; with --model, dumps the sign map of a SAT model.
import sys, itertools, time, json
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def build(n, m, T, mode):
    npts = n + m + (1 if mode == 'win' else 0)
    pts = list(range(npts))
    var = {S: i + 1 for i, S in enumerate(itertools.combinations(pts, 4))}
    nv = len(var); clauses = []
    def lit(t):
        inv = sum(1 for a in range(4) for b in range(a + 1, 4) if t[a] > t[b])
        v = var[tuple(sorted(t))]; return v if inv % 2 == 0 else -v
    # GP relations: for every 6-subset, every pair {s,t} in it, rest a<b<c<d:
    #   T1 = chi(s,t,a,b) chi(s,t,c,d),  T2 = -chi(s,t,a,c) chi(s,t,b,d),  T3 = chi(s,t,a,d) chi(s,t,b,c)  not all equal.
    nrel = 0
    for six in itertools.combinations(pts, 6):
        for st in itertools.combinations(six, 2):
            a, b, c, d = [x for x in six if x not in st]
            L = [lit(st + (a, b)), lit(st + (c, d)), lit(st + (a, c)), lit(st + (b, d)), lit(st + (a, d)), lit(st + (b, c))]
            nrel += 1
            for bits in itertools.product((1, -1), repeat=6):      # bits[i] = value of literal L[i] (+1 = true = chi +1)
                T1 = bits[0] * bits[1]; T2 = -bits[2] * bits[3]; T3 = bits[4] * bits[5]
                if T1 == T2 == T3:                                    # forbidden assignment -> blocking clause
                    clauses.append([-l if bv == 1 else l for l, bv in zip(L, bits)])
    cols = [(n + q, n + (q + 1) % m) for q in range(m)] if mode == 'cyc' else [(n + q, n + q + 1) for q in range(m)]
    obj = []; sinkvars = []
    for (J, K) in cols:
        for i in range(1, n - 1):
            cell = (i, i + 1, J, K)
            g = lit(cell); reps = [lit(tuple(0 if a == q else cell[a] for a in range(4))) for q in range(4)]
            nv += 1; P = nv; nv += 1; N = nv
            # P <-> (g & all reps false);  N <-> (!g & all reps true)
            conjP = [g] + [-r for r in reps]; conjN = [-g] + reps
            for x in conjP: clauses.append([-P, x])
            clauses.append([P] + [-x for x in conjP])
            for x in conjN: clauses.append([-N, x])
            clauses.append([N] + [-x for x in conjN])
            obj += [P, -N]; sinkvars.append((J, K, i, P, N))
    R = len(sinkvars)
    # sum_i (P_i - N_i) >= T  <=>  sum_i P_i + sum_i (1 - N_i) >= T + R
    card = CardEnc.atleast(lits=obj, bound=T + R, top_id=nv, encoding=EncType.seqcounter)
    return clauses + card.clauses, max(nv, card.nv), var, sinkvars, nrel

def solve(n, m, T, mode, want_model=False):
    t0 = time.time(); cls, nv, var, sinkvars, nrel = build(n, m, T, mode); tb = time.time() - t0
    s = Cadical153(bootstrap_with=cls); r = s.solve(); ts = time.time() - t0 - tb
    model = None
    if r and want_model:
        mset = set(x for x in s.get_model() if x > 0)
        model = {S: (1 if v in mset else -1) for S, v in var.items()}
    s.delete()
    return r, tb, ts, nv, len(cls), nrel, model

if __name__ == '__main__':
    n, m, T, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    want = '--model' in sys.argv
    r, tb, ts, nv, ncl, nrel, model = solve(n, m, T, mode, want)
    print(f'n={n} m={m} {mode} gain>={T}: {"SAT" if r else "UNSAT"}  [build {tb:.0f}s, solve {ts:.0f}s, vars {nv}, clauses {ncl}, GP relations {nrel}]', flush=True)
    if model is not None:
        f = sys.argv[sys.argv.index('--model') + 1]
        json.dump({' '.join(map(str, S)): v for S, v in model.items()}, open(f, 'w'))
