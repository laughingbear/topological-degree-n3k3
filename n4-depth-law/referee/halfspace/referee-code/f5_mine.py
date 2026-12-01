# Referee's own SAT encoding for F5 (written from CLAIMS.md, not from qb.py), plus a semantic validation of the
# encoding against real maps (exact integer chirotopes).
#   python3 f5_mine.py run V h K [all]   -> SAT/UNSAT of  "exists pair a,b: one open side of hyperplane (0,a,b) has <= h points"
#                                           AND  M_4(0) >= K ,  GP relations on 6-sets through 0 (or on all 6-sets with 'all')
#   python3 f5_mine.py validate <maps.json dir>
import sys, itertools, time, json, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def sgn_perm(t):
    s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s

class Model:
    def __init__(self, V, all_gp=False):
        self.V = V
        self.id = {S: k + 1 for k, S in enumerate(itertools.combinations(range(V), 4))}
        self.n = len(self.id); self.cl = []
        # three-term Grassmann-Pluecker: for x1<x2 (the pair) and a<b<c<d:
        #   [x a b][x c d] - [x a c][x b d] + [x a d][x b c] = 0  => the three signed products are not all equal
        for S in itertools.combinations(range(V), 6):
            if not all_gp and 0 not in S: continue
            for x in itertools.combinations(S, 2):
                a, b, c, d = [y for y in S if y not in x]
                P = [(self.lit(x + (a, b)), self.lit(x + (c, d)), +1),
                     (self.lit(x + (a, c)), self.lit(x + (b, d)), -1),
                     (self.lit(x + (a, d)), self.lit(x + (b, c)), +1)]
                # term_i positive  <=>  (l1 xnor l2) if sign=+1, (l1 xor l2) if sign=-1.
                # forbid all three positive and all three negative: enumerate the 8 sign choices of the first factors
                for target in (True, False):
                    for bits in itertools.product((True, False), repeat=3):
                        clause = []
                        for (l1, l2, sg), b1 in zip(P, bits):
                            # first factor value b1; second factor value forced by target
                            same = (target == (sg > 0))          # need l1 == l2 for term to have value 'target'
                            b2 = b1 if same else (not b1)
                            clause += [-l1 if b1 else l1, -l2 if b2 else l2]
                        self.cl.append(clause)
    def lit(self, t):
        return self.id[tuple(sorted(t))] * sgn_perm(t)
    def new(self):
        self.n += 1; return self.n
    def conj(self, L):
        y = self.new()
        for l in L: self.cl.append([-y, l])
        self.cl.append([y] + [-l for l in L]); return y
    def degree_terms(self):
        """literals pos[G], neg[G]: facet G (not through 0) covers -C_0 with sign +, resp. -."""
        V = self.V; pos = []; neg = []
        for i in range(1, V - 1):
            for j in range(i + 2, V - 1):
                G = (i, i + 1, j, j + 1)
                s = self.lit(G)
                # coordinate k of C_0 in basis G = det(G with k-th replaced by 0)/det(G); need all four < 0
                rep = []
                for k in range(4):
                    H = list(G); H[k] = 0; rep.append(self.lit(tuple(H)))
                pos.append(self.conj([s] + [-r for r in rep]))       # det>0, all replaced dets <0
                neg.append(self.conj([-s] + rep))                    # det<0, all replaced dets >0
        assert len(pos) == (V - 3) * (V - 4) // 2
        return pos, neg
    def side_selectors(self, h):
        V = self.V; sels = []
        for a, b in itertools.combinations(range(1, V), 2):
            others = [c for c in range(1, V) if c not in (a, b)]
            for sg in (1, -1):
                lits = [sg * self.lit((0, a, b, c)) for c in others]       # true = c on the 'sg' side
                s = self.new(); sels.append(s)
                enc = CardEnc.atmost(lits=lits, bound=h, top_id=self.n, encoding=EncType.seqcounter)
                self.n = max(self.n, enc.nv)
                for c in enc.clauses: self.cl.append([-s] + c)
        self.cl.append(sels)

def run(V, h, K, all_gp=False, assume=None):
    M = Model(V, all_gp); pos, neg = M.degree_terms()
    if h is not None: M.side_selectors(h)
    # sum(pos) - sum(neg) >= K   <=>   sum(pos) + sum(not neg) >= K + len(neg)
    bound = K + len(neg); extra = []
    if bound > len(pos) + len(neg): extra = [[]]
    elif bound > 0:
        extra = CardEnc.atleast(lits=pos + [-x for x in neg], bound=bound, top_id=M.n, encoding=EncType.sortnetwrk).clauses
    S = Cadical153(bootstrap_with=M.cl)
    for c in extra: S.add_clause(c)
    r = S.solve(assumptions=assume or []); S.delete(); return r, M

if __name__ == '__main__':
    if sys.argv[1] == 'run':
        V, h, K = map(int, sys.argv[2:5]); allgp = 'all' in sys.argv; b = (V - 3) // 2; f = h * (2 * b + 1 - h) // 2
        t = time.time(); r, _ = run(V, h, K, allgp)
        print(f"MINE V={V} h<={h} M_4>={K} [f_b(h)={f}] GP={'all 6-sets' if allgp else 'through 0'}: {'SAT' if r else 'UNSAT'} ({time.time()-t:.0f}s)", flush=True)
    else:
        sys.path.insert(0, '/home/claude/ref')
        from td import *
        D = sys.argv[2]; rng = random.Random(3)
        maps = {k: Map(v) for k, v in json.load(open(D + '/maps.json')).items() if len(v) <= 12}
        for V in (9, 11): maps[f'cyc{V}'] = Map(cyc_int(V))
        for V in (8, 9, 10): maps[f'rnd{V}'] = rand_map(V, rng)
        for name, m in maps.items():
            V = m.V; deg = m.deg(rng)
            # true h_min over hyperplanes through vertex 0
            hmin = min(min(sum(1 for c in range(1, V) if c not in (a, b) and sg * dot(cross4(m.C[0], m.C[a], m.C[b]), m.C[c]) > 0)
                           for sg in (1, -1)) for a, b in itertools.combinations(range(1, V), 2))
            M0 = Model(V)
            chi = [(M0.id[S] if int(det4(m.C[list(S)])) > 0 else -M0.id[S]) for S in itertools.combinations(range(V), 4)]
            res = []
            for (h, K, expect) in [(None, deg, True), (None, deg + 1, False), (hmin, deg, True), (hmin - 1, deg, False) if hmin > 0 else (hmin, deg, True)]:
                r, _ = run(V, h, K, False, chi); res.append(r == expect)
            # the real chirotope must also satisfy the all-6-sets GP relations
            r, _ = run(V, None, deg, True, chi); res.append(r)
            print(f"{name}: V {V} deg {deg} hmin(through 0) {hmin} | encoding agrees with exact computation: {all(res)} {res}", flush=True)
