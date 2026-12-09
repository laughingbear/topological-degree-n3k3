# Referee's own encoder of the rung-3 window system + exact column gains. Written from the definitions
# (review package 2026-12-08, Part 0), sharing no code with p296..p310.
#
#  Points: rows side 0..R+1 (R = 6), column vertices C_0..C_K with C_i = R+2+i.
#  chi: one Boolean x_T per sorted 4-set T (x_T true <=> chi(T) = +1); an ordered 4-tuple t has chi(t) = sgn(perm) * chi(sorted t).
#  Relation of a 6-set S, for every pair sigma = {s<t} in S and rest a<b<c<d:
#     P1 = chi(s,t,a,b) chi(s,t,c,d),  P2 = -chi(s,t,a,c) chi(s,t,b,d),  P3 = chi(s,t,a,d) chi(s,t,b,c)  not all equal.
#     Encoded with three auxiliary "P_i = +1" variables defined by XNOR/XOR, then (e1 v e2 v e3) & (-e1 v -e2 v -e3).
#  6-sets per column pair (C_i, C_{i+1}): every 6-subset of {0..R} u {C_i, C_{i+1}}, plus {0,1,R,R+1,C_i,C_{i+1}} and {0,R-1,R,R+1,C_i,C_{i+1}}.
#  Cell (r, i) = (r, r+1, C_i, C_{i+1}), r = 1..R. + sink: chi(cell) = +1 and its four 0-replacements (replace one entry by 0,
#     keep the position) are -1; - sink: all five opposite. Gain = #(+) - #(-).
#  Exact gain: per column a one-hot "running net" automaton y[r][v]; y[0][0]; forward implications; y[R][v] false for v != g.
import itertools

def perm_sign(t):
    # parity by explicit bubble sort (independent of inversion-count code elsewhere)
    a = list(t); s = 1
    for i in range(len(a)):
        for j in range(len(a) - 1 - i):
            if a[j] > a[j + 1]: a[j], a[j + 1] = a[j + 1], a[j]; s = -s
    return s

class Enc:
    def __init__(self, K, R=6):
        self.R, self.K = R, K
        self.C = [R + 2 + i for i in range(K + 1)]
        pts = list(range(R + 2)) + self.C
        # own numbering: reverse lexicographic order of 4-sets
        quads = sorted(itertools.combinations(pts, 4), reverse=True)
        self.x = {q: n + 1 for n, q in enumerate(quads)}; self.nv = len(quads); self.cl = []
    def new(self): self.nv += 1; return self.nv
    def L(self, t):  # literal "chi(t) = +1" for an ordered tuple of distinct points
        return perm_sign(t) * self.x[tuple(sorted(t))]
    def eq(self, a, b):  # new var e <-> (a == b)
        e = self.new(); self.cl += [[-e, -a, b], [-e, a, -b], [e, a, b], [e, -a, -b]]; return e
    def sixsets(self):
        R = self.R; out = set()
        for i in range(self.K):
            c, d = self.C[i], self.C[i + 1]
            for S in itertools.combinations(list(range(R + 1)) + [c, d], 6): out.add(tuple(sorted(S)))
            out.add(tuple(sorted((0, 1, R, R + 1, c, d)))); out.add(tuple(sorted((0, R - 1, R, R + 1, c, d))))
        return sorted(out)
    def relations(self):
        for S in self.sixsets():
            for s, t in itertools.combinations(S, 2):
                a, b, c, d = [p for p in S if p not in (s, t)]
                e1 = self.eq(self.L((s, t, a, b)), self.L((s, t, c, d)))
                e2 = self.eq(self.L((s, t, a, c)), -self.L((s, t, b, d)))   # -chi*chi = +1  <=> the two differ
                e3 = self.eq(self.L((s, t, a, d)), self.L((s, t, b, c)))
                self.cl += [[e1, e2, e3], [-e1, -e2, -e3]]
    def cell_lits(self, r, i):
        cell = (r, r + 1, self.C[i], self.C[i + 1])
        reps = [tuple(0 if j == k else cell[j] for j in range(4)) for k in range(4)]
        return self.L(cell), [self.L(q) for q in reps]
    def states(self):
        self.P = {}; self.N = {}
        for i in range(self.K):
            for r in range(1, self.R + 1):
                g, reps = self.cell_lits(r, i)
                p = self.new(); n = self.new(); self.P[(r, i)] = p; self.N[(r, i)] = n
                # p <-> g & all(-rep) ; n <-> -g & all(rep)
                self.cl += [[-p, g]] + [[-p, -q] for q in reps] + [[p, -g] + reps]
                self.cl += [[-n, -g]] + [[-n, q] for q in reps] + [[n, g] + [-q for q in reps]]
    def gains(self, w):
        R = self.R
        for i, g in enumerate(w):
            y = {(0, 0): self.new()}; self.cl.append([y[(0, 0)]])
            for r in range(1, R + 1):
                for v in range(-r, r + 1): y[(r, v)] = self.new()
                p, n = self.P[(r, i)], self.N[(r, i)]
                for v in range(-(r - 1), r):
                    self.cl.append([-y[(r - 1, v)], -p, y[(r, v + 1)]])
                    self.cl.append([-y[(r - 1, v)], -n, y[(r, v - 1)]])
                    self.cl.append([-y[(r - 1, v)], p, n, y[(r, v)]])
            for v in range(-R, R + 1):
                if v != g: self.cl.append([-y[(R, v)]])
    def build(self, w):
        assert len(w) == self.K
        self.relations(); self.states(); self.gains(w); return self.cl

def encode(w, R=6):
    e = Enc(len(w), R); cl = e.build(list(w)); return e, cl

def write_dimacs(fn, nv, cl):
    with open(fn, "w") as fh:
        fh.write(f"p cnf {nv} {len(cl)}\n"); fh.writelines(' '.join(map(str, c)) + " 0\n" for c in cl)
