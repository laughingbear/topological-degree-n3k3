# Validate the pairsat.py encoding on REAL maps: with the true chirotope imposed as assumptions, "S(U) >= K" must be
# SAT exactly for K <= S(U) computed by the exact code td.py.
import sys, json, random, itertools
sys.path.insert(0, '/home/claude/ref')
from td import *
from f5_mine import Model
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
rng = random.Random(6)
def terms(M, U, V):
    fl = lambda t: M.lit(t) * (-1) ** len(set(t) & set(U))
    pos = []; neg = []
    for i in range(1, V - 1):
        for j in range(i + 2, V - 1):
            G = (i, i + 1, j, j + 1); s = fl(G); rep = []
            for k in range(4):
                H = list(G); H[k] = 0; rep.append(fl(tuple(H)))
            pos.append(M.conj([s] + [-r for r in rep])); neg.append(M.conj([-s] + rep))
    return pos, neg
maps = {}
txt = open('/home/claude/ref/out/counterexamples_verified.txt').read().split('\n')
for k in range(0, len(txt) - 1, 2):
    C = json.loads(txt[k + 1].split(':', 1)[1])
    if len(C) <= 10: maps[txt[k][:14]] = Map(C)
maps['cyc9'] = Map(cyc_int(9)); maps['rnd9'] = rand_map(9, rng); maps['rnd8'] = rand_map(8, rng)
allok = True
for name, m in maps.items():
    V = m.V; W = {T: m.w(T, rng) for T in m.faces}
    Sx = lambda U: sum((-1) ** (len(T) - 1) * W[T] for k in (1, 2, 3, 4) for T in itertools.combinations(U, k) if T in m.faces)
    for U in rng.sample(list(itertools.combinations(range(1, V), 2)), 5) + rng.sample(list(itertools.combinations(range(1, V), 3)), 5):
        s = Sx(U); out = []
        for K, expect in ((s, True), (s + 1, False)):
            M = Model(V, True)
            chi = [(M.id[S] if int(det4(m.C[list(S)])) > 0 else -M.id[S]) for S in itertools.combinations(range(V), 4)]
            p0, n0 = terms(M, (), V); p1, n1 = terms(M, U, V)
            lits = p0 + [-x for x in n0] + n1 + [-x for x in p1]; bound = K + len(n0) + len(p1)
            S = Cadical153(bootstrap_with=M.cl)
            for c in CardEnc.atleast(lits=lits, bound=bound, top_id=M.n, encoding=EncType.totalizer).clauses: S.add_clause(c)
            out.append(S.solve(assumptions=chi) == expect); S.delete()
        allok &= all(out)
    print(name, 'V', V, 'encoding reproduces exact S(U) on 10 sets:', allok, flush=True)
