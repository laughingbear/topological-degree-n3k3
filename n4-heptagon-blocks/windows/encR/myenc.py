# Referee's own encoder for the heptagon window in the span-1 relaxation (written from Addendum 26's definitions, no code reused).
# Points: heptagon h0..h6 = 0..6, column points c_0..c_k = 7..7+k (order = label order).
# Sign variable X[S] for each sorted 4-subset S that lies inside some 9-set {0..6, c_{q-1}, c_q}; X true = chi(S) = +1.
# Relations: for every 6-subset whose column points are a subset of {c_{q-1}, c_q} for some q, and every pair {a,b} in it with the other
# four x<y<z<w: not all of  chi(abxy)chi(abzw), -chi(abxz)chi(abyw), chi(abxw)chi(abyz) are equal (uniform 3-term GP).
# Sink (row r = 1..5, column q): G = (r, r+1, J, K), J = c_{q-1}, K = c_q; sink of sign g: chi(G) = g and chi of G with entry x replaced
# in place by h0 equals -g for x = 0..3.  P_{q,r} -> sink(+);  sink(-) -> N_{q,r}  (one-sided, sound for upper bounds).
# Objective: sum P - sum N >= T  <=>  #P + #(not N) >= T + 5k : own sequential counter, implications towards the inputs only.
import itertools, sys
def perm_sign(t):
    t = list(t); s = 1
    for i in range(len(t)):
        for j in range(i+1, len(t)):
            if t[i] > t[j]: s = -s
            elif t[i] == t[j]: return 0
    return s
class Enc:
    def __init__(self, k, span=1):
        self.k = k; self.n = 0; self.X = {}; self.cl = []
        self.pts = list(range(8 + k))
        self.span = span
    def new(self):
        self.n += 1; return self.n
    def x(self, t):  # literal for chi of the ordered tuple t
        s = perm_sign(t); assert s != 0
        S = tuple(sorted(t))
        if S not in self.X: self.X[S] = self.new()
        return self.X[S] if s > 0 else -self.X[S]
    def allowed6(self, six):
        cs = [p for p in six if p >= 7]
        return (not cs) or (max(cs) - min(cs) <= self.span)
    def prod(self, u, v):  # aux m <-> (lit u == lit v), i.e. the product of the two signs is +
        m = self.new()
        self.cl += [[-m, -u, v], [-m, u, -v], [m, u, v], [m, -u, -v]]
        return m
    def gp(self):
        cnt = 0
        for six in itertools.combinations(self.pts, 6):
            if not self.allowed6(six): continue
            for a, b in itertools.combinations(six, 2):
                x, y, z, w = [p for p in six if p not in (a, b)]
                t1 = self.prod(self.x((a,b,x,y)), self.x((a,b,z,w)))
                t2 = -self.prod(self.x((a,b,x,z)), self.x((a,b,y,w)))  # minus sign
                t3 = self.prod(self.x((a,b,x,w)), self.x((a,b,y,z)))
                self.cl.append([-t1, -t2, -t3]); self.cl.append([t1, t2, t3]); cnt += 1
        return cnt
    def sinks(self):
        self.P = {}; self.N = {}
        for q in range(1, self.k + 1):
            J, K = 7 + q - 1, 7 + q
            for r in range(1, 6):
                G = (r, r + 1, J, K)
                g = self.x(G); subs = [self.x(G[:i] + (0,) + G[i+1:]) for i in range(4)]
                P = self.new(); N = self.new(); self.P[q, r] = P; self.N[q, r] = N
                self.cl.append([-P, g]); self.cl += [[-P, -s] for s in subs]
                self.cl.append([g] + [-s for s in subs] + [N])
    def atleast(self, lits, T):
        # y[t][v] (v = 1..T): "at least v of the first t literals are true"; only the needed direction y -> ...
        prev = {}
        for t, l in enumerate(lits, 1):
            cur = {}
            for v in range(1, min(t, T) + 1):
                y = self.new(); cur[v] = y
                a = prev.get(v)          # at least v among first t-1
                b = prev.get(v - 1) if v > 1 else None  # at least v-1 among first t-1 (v-1 = 0: true)
                # y -> a or (b and l)
                if v == 1:
                    self.cl.append([-y] + ([a] if a else []) + [l])
                else:
                    self.cl.append([-y] + ([a] if a else []) + [b])
                    self.cl.append([-y] + ([a] if a else []) + [l])
            prev = cur
        assert T in prev, "target too large"
        self.cl.append([prev[T]])
    def build(self, T):
        self.sinks(); nrel = self.gp()
        lits = [self.P[q, r] for q in range(1, self.k + 1) for r in range(1, 6)] + \
               [-self.N[q, r] for q in range(1, self.k + 1) for r in range(1, 6)]
        self.atleast(lits, T + 5 * self.k)
        return nrel
    def write(self, fn):
        with open(fn, 'w') as f:
            f.write(f"p cnf {self.n} {len(self.cl)}\n")
            for c in self.cl: f.write(' '.join(map(str, c)) + ' 0\n')
if __name__ == '__main__':
    k, T, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    span = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    e = Enc(k, span); nrel = e.build(T); e.write(fn)
    import json
    json.dump({'X': {','.join(map(str, S)): v for S, v in e.X.items()}, 'P': {f'{q},{r}': v for (q, r), v in e.P.items()},
               'N': {f'{q},{r}': v for (q, r), v in e.N.items()}}, open(fn + '.map.json', 'w'))
    print(f"k={k} T={T} span={span}: vars {e.n} clauses {len(e.cl)} GP relations {nrel} sign vars {len(e.X)}")
