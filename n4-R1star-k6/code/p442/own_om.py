"""own_om.py -- batch-23 referee's OWN lifting encoder (does not import t3.py).
Elements 0..N-1 plus inf = N.  One Boolean variable per 4-subset of {0..N} (inf-sets included; they are fixed by UNIT clauses
to chi(a,b,c), i.e. inf placed last = lifted point (0,0,0,1)).  Variable true <=> sign +1 of the sorted 4-tuple.
3-term GP (rank 4): for x<y and a<b<c<d in E minus {x,y}:  t1=[xyab][xycd], t2=-[xyac][xybd], t3=[xyad][xybc] not all equal.
Encoded with Tseitin XOR auxiliaries (different from t3.py's truth-table clauses): p_k <-> (product of the two signs == required).
Mask convention (rlib22 / CLAIMS s.0): sorted triple a<b<c is bit C(c,3)+C(b,2)+a; bit 1 <=> chi = -1."""
import itertools
from math import comb

def chi_from_mask(N, m):
    return {t: (-1 if (m >> (comb(t[2], 3) + comb(t[1], 2) + t[0])) & 1 else 1) for t in itertools.combinations(range(N), 3)}

def psign(t):
    s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
            elif t[i] == t[j]: return 0
    return s

class Enc:
    def __init__(self, N, chi):
        self.N = N; self.chi = chi; self.nv = 0; self.cl = []
        self.v = {}
        for S in itertools.combinations(range(N + 1), 4):
            self.nv += 1; self.v[S] = self.nv
        for S, var in self.v.items():
            if S[3] == N:
                self.cl.append([var if chi[S[:3]] > 0 else -var])
        self._gp()
    def new(self):
        self.nv += 1; return self.nv
    def sl(self, t):
        """signed literal for an ordered 4-tuple: (var, sign)"""
        s = psign(t); return self.v[tuple(sorted(t))], s
    def _gp(self):
        E = range(self.N + 1)
        for x, y in itertools.combinations(E, 2):
            rest = [e for e in E if e not in (x, y)]
            for a, b, c, d in itertools.combinations(rest, 4):
                terms = [(+1, (x, y, a, b), (x, y, c, d)), (-1, (x, y, a, c), (x, y, b, d)), (+1, (x, y, a, d), (x, y, b, c))]
                ps = []
                for e, t1, t2 in terms:
                    (v1, s1), (v2, s2) = self.sl(t1), self.sl(t2)
                    c0 = e * s1 * s2            # term sign = c0 * X1 * X2  with X = +-1 value of var
                    # term positive <=> X1*X2 == c0 <=> (v1 xnor v2) if c0>0 else (v1 xor v2)
                    p = self.new()
                    if c0 > 0:   # p <-> (v1 <-> v2)
                        self.cl += [[-p, -v1, v2], [-p, v1, -v2], [p, v1, v2], [p, -v1, -v2]]
                    else:        # p <-> (v1 xor v2)
                        self.cl += [[-p, v1, v2], [-p, -v1, -v2], [p, -v1, v2], [p, v1, -v2]]
                    ps.append(p)
                self.cl.append([-ps[0], -ps[1], -ps[2]])   # not all positive
                self.cl.append([ps[0], ps[1], ps[2]])      # not all negative

def gp_check_full(N, val):
    """val: dict sorted 4-subset of {0..N} -> +-1.  Direct check of every 3-term GP relation (no CNF)."""
    def g(t):
        s = psign(t); return s * val[tuple(sorted(t))]
    E = range(N + 1)
    for x, y in itertools.combinations(E, 2):
        rest = [e for e in E if e not in (x, y)]
        for a, b, c, d in itertools.combinations(rest, 4):
            t1 = g((x, y, a, b)) * g((x, y, c, d)); t2 = -g((x, y, a, c)) * g((x, y, b, d)); t3 = g((x, y, a, d)) * g((x, y, b, c))
            if t1 == t2 == t3: return False
    return True

def crossing_sets(N, chi):
    """crossing pairs (i,j), 1<=i, i+2<=j<=N-1, whose 4-set {i-1,i,j-1,j} is positive (lambda one-signed)."""
    out = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            a, b, c, d = i - 1, i, j - 1, j
            lam = (chi[(b, c, d)], -chi[(a, c, d)], chi[(a, b, d)], -chi[(a, b, c)])
            if len(set(lam)) == 1: out[(i, j)] = (a, b, c, d)
    return out

def restrict(chi, L):
    L = sorted(L)
    return {(a, b, c): chi[(L[a], L[b], L[c])] for a, b, c in itertools.combinations(range(len(L)), 3)}
