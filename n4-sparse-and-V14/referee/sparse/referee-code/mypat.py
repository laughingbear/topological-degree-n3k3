# Referee's own pattern-level encoder (written from CLAIMS.md section 0/(W), not from pat.py).
# chi(S) for sorted 4-subsets are free Booleans.  Demand: one cardinality constraint per ordering and per choice of fans.
import itertools, sys, re, glob, os, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
class P:
    def __init__(s, V):
        s.V = V; s.id = {S: k + 1 for k, S in enumerate(itertools.combinations(range(V), 4))}; s.n = len(s.id); s.cl = []; s.cache = {}
    def sign(s, order, N):          # literal "det(C'_order) > 0" for the map with N negated
        inv = sum(order[a] > order[b] for a in range(4) for b in range(a + 1, 4))
        return s.id[tuple(sorted(order))] * (-1) ** inv * (-1) ** len(set(order) & set(N))
    def AND(s, lits):
        s.n += 1; z = s.n; s.cl += [[-z, l] for l in lits] + [[z] + [-l for l in lits]]; return z
    def fan(s, y, N, side):
        key = (y, tuple(sorted(N)), side)
        if key in s.cache: return s.cache[key]
        V = s.V; a, q = ((y - 1) % V, (y + 1) % V) if side == 1 else ((y + 1) % V, (y - 1) % V); pos = []; neg = []
        for i in range(2, V - 2):
            j, j1 = (y + i) % V, (y + i + 1) % V
            sG = s.sign((a, y, j, j1) if side == 1 else (y, a, j, j1), N)        # facet order (i,i+1,j,j+1)
            B = s.sign((a, j, j1, y), N)                                         # basis as in (W)
            reps = [s.sign((q, j, j1, y), N), s.sign((a, q, j1, y), N), s.sign((a, j, q, y), N)]
            # coefficient of -C_q positive  <=>  sign(replaced det) = -sign(B)
            cp = s.AND([B] + [-r for r in reps]); cm = s.AND([-B] + reps)        # covers with B>0 / B<0
            s.n += 1; cov = s.n; s.cl += [[-cov, cp, cm], [cov, -cp], [cov, -cm]]
            pos.append(s.AND([cov, sG])); neg.append(s.AND([cov, -sG]))
        s.cache[key] = (pos, neg); return pos, neg
    def sum_ge(s, fans, K):         # sum of w over the listed fans >= K
        lits = []; nm = 0
        for pos, neg in fans: lits += pos + [-x for x in neg]; nm += len(neg)
        bound = K + nm
        if bound <= 0: return
        if bound > len(lits): s.cl.append([]); return
        c = CardEnc.atleast(lits=lits, bound=bound, top_id=s.n, encoding=EncType.totalizer); s.n = max(s.n, c.nv); s.cl += c.clauses
    def solve(s):
        if any(len(c) == 0 for c in s.cl): return False
        sol = Cadical153(bootstrap_with=s.cl); r = sol.solve(); sol.delete(); return r
def feasible(V, U, K):
    E = P(V)
    for p in itertools.permutations(U):
        for ch in itertools.product((1, -1), repeat=len(U)):
            E.sum_ge([E.fan(p[i], p[:i], ch[i]) for i in range(len(U))], K)
    return E.solve()
def maxK(V, U):
    b = (V - 3) // 2; K = len(U) * b
    while not feasible(V, U, K): K -= 1
    return K
def canon(U, V): return min(tuple(sorted((sg * (u - r)) % V for u in U)) for r in range(V) for sg in (1, -1))
if __name__ == '__main__':
    L = sys.argv[1]; t0 = time.time()
    print('A. Lemma W at pattern level (needed for the "lattice" demand: every deficit b - w >= 0): is w >= b+1 satisfiable?')
    for V in range(6, 13):
        b = (V - 3) // 2; bad = 0; n = 0
        for N in [(), (1,), (V - 1,), (1, V - 1), (2,), (2, 3), (1, 2, 4), tuple(range(1, V))]:
            for side in (1, -1):
                for sg in (1, -1):
                    E = P(V); pos, neg = E.fan(0, N, side); E.sum_ge([(pos, neg) if sg == 1 else (neg, pos)], b + 1); n += 1; bad += E.solve()
        print(f'   V={V}: {n} fans (several N incl. neighbours of y negated, both sides, both signs): satisfiable in {bad}')
    print('B. all types, V=7..10, h<=3: my max K vs the bundle logs')
    agree = dis = 0
    for V in range(7, 11):
        b = (V - 3) // 2
        for h in (1, 2, 3):
            log = {}
            for l in open(os.path.join(L, f'p_{V}_{h}.txt')):
                m = re.match(r'\s+V=\d+ h=\d+ U=\(([\d, ]+)\): max sum = h\*b - (\w+)', l)
                if m: log[tuple(int(x) for x in m.group(1).replace(' ', '').split(',') if x)] = m.group(2)
            for U, D in log.items():
                K = maxK(V, U)
                if D != 'None' and K == h * b - int(D): agree += 1
                else: dis += 1; print('   DISAGREE', V, U, 'mine', K, 'log deficit', D)
    print(f'   agree {agree}, disagree {dis}   ({time.time()-t0:.0f} s)')
    print('C. side results with my encoder')
    for V in range(7, 17):
        b = (V - 3) // 2
        print(f'   V={V} b={b}: adjacent pair (0,1): max = {maxK(V, (0, 1))} (2b-2 = {2*b-2});  three consecutive (0,1,2): max = {maxK(V, (0, 1, 2))} (2b-1 = {2*b-1}, 2b = {2*b})   ({time.time()-t0:.0f} s)', flush=True)
    print('D. sparse triples and quadruples, a sample at larger V: my max K vs floor(h(V-2-h)/2)')
    for V, U in [(11, (0, 2, 4)), (11, (0, 3, 6)), (12, (0, 2, 4)), (12, (0, 4, 8)), (13, (0, 2, 4)), (13, (0, 4, 8)), (14, (0, 2, 4)), (14, (0, 3, 6)), (9, (0, 2, 4, 6)), (10, (0, 2, 4, 6)), (11, (0, 2, 4, 6))]:
        h = len(U); print(f'   V={V} U={U}: max = {maxK(V, U)}; bound = {h*(V-2-h)//2}   ({time.time()-t0:.0f} s)', flush=True)
