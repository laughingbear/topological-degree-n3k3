# refenc.py -- referee's independent encoder for the cold review of 2026-12-04 (Universal Gluing / Run Theorem).
# Written from CLAIMS.md section 0 only (not from tp.py). Conventions:
#   chi : sorted 4-subsets of Z_V -> {+1,-1}; for an ORDERED tuple T, chi(T) = sgn(perm sorting T) * chi(sorted T).
#   slot(u, j), j = u+2 .. u-3 (mod V): brackets g=(u-1,u,j,j+1), h=(u+1,u,j,j+1), r0=(u-1,u,u+1,j), r1=(u-1,u,u+1,j+1),
#       each read in chi^N (N = points of the ordering before u): chi^N(T) = (-1)^{|T cap N|} chi(T).
#       slot = +1 iff g>0, h<0, r0>0, r1<0 ; -1 iff g<0, h>0, r0<0, r1>0 ; 0 otherwise.
#   (R) on a 5-set Q = {q0<..<q4}: the five signs (-1)^i chi(Q \ q_i) are not all equal.
#   GP on a 6-set with pair s={s1<s2} and a<b<c<d: with P1=[s a b][s c d], P2=[s a c][s b d], P3=[s a d][s b c] (brackets as ordered tuples
#       (s1,s2,x,y)), the Grassmann-Pluecker identity P1 - P2 + P3 = 0 forbids sign(P1) = sign(-P2) = sign(P3).
#   T(U): (R) on 5-subsets of a window F_U + {j,j+1} meeting U; GP on 6-subsets of a window with pair meeting U.  G(A): the GP part only.
import itertools
from pysat.solvers import Solver
from pysat.card import ITotalizer

def perm_sign(T):
    T = list(T); s = 1
    for i in range(len(T)):
        for k in range(i + 1, len(T)):
            if T[i] > T[k]: s = -s
    return s

class RefEnc:
    def __init__(self, V):
        self.V = V; self.vid = {}; self.n = 0; self.cl = []; self.R5 = set(); self.GP6 = set(); self.nR = 0; self.nGP = 0
    def new(self):
        self.n += 1; return self.n
    def var(self, S):
        S = tuple(sorted(x % self.V for x in S)); assert len(set(S)) == 4, S
        if S not in self.vid: self.vid[S] = self.new()
        return self.vid[S]
    def lit(self, T, N=()):
        """literal that is true iff chi^N(T) > 0 for the ordered tuple T."""
        T = [x % self.V for x in T]; tw = (-1) ** len(set(T) & set(N))
        return perm_sign(T) * tw * self.var(T)
    # ---- relations ----
    def add_R(self, Q):
        Q = tuple(sorted(Q))
        if Q in self.R5: return
        self.R5.add(Q)
        L = [(-1) ** i * self.lit([q for q in Q if q != Q[i]]) for i in range(5)]
        self.cl.append(list(L)); self.cl.append([-l for l in L]); self.nR += 1
    def add_GP(self, six, pair):
        key = (tuple(sorted(six)), tuple(sorted(pair)))
        if key in self.GP6: return
        self.GP6.add(key)
        s1, s2 = sorted(pair); a, b, c, d = sorted(x for x in six if x not in pair)
        B = lambda x, y: self.lit((s1, s2, x, y))
        p1 = (B(a, b), B(c, d)); p2 = (B(a, c), B(b, d)); p3 = (B(a, d), B(b, c))
        # forbid sign(P1) = -sign(P2) = sign(P3) for every sign pattern: enumerate the 2^6 bracket sign vectors
        lits = [p1[0], p1[1], p2[0], p2[1], p3[0], p3[1]]
        for v in itertools.product((1, -1), repeat=6):
            P1 = v[0] * v[1]; P2 = v[2] * v[3]; P3 = v[4] * v[5]
            if P1 == -P2 == P3:
                self.cl.append([-vi * l for vi, l in zip(v, lits)])    # not this pattern
        self.nGP += 1
    def window_relations(self, W, Uset, with_R=True, with_GP=True):
        W = sorted(set(x % self.V for x in W))
        if with_R:
            for Q in itertools.combinations(W, 5):
                if set(Q) & Uset: self.add_R(Q)
        if with_GP:
            for six in itertools.combinations(W, 6):
                for pair in itertools.combinations(six, 2):
                    if set(pair) & Uset: self.add_GP(six, pair)
    # ---- slots ----
    def slot_lits(self, u, j, N):
        V = self.V
        g = self.lit((u - 1, u, j, j + 1), N); h = self.lit((u + 1, u, j, j + 1), N)
        r0 = self.lit((u - 1, u, u + 1, j), N); r1 = self.lit((u - 1, u, u + 1, j + 1), N)
        return g, h, r0, r1
    def slot(self, u, j, N):
        """returns (p, m): p true iff slot = +1, m true iff slot = -1."""
        g, h, r0, r1 = self.slot_lits(u, j, N)
        p, m = self.new(), self.new()
        A = [g, -h, r0, -r1]
        self.cl += [[-p, a] for a in A] + [[p] + [-a for a in A]]
        self.cl += [[-m, -a] for a in A] + [[m] + A]
        return p, m
    def fan_slots(self, u):
        return [(u + i) % self.V for i in range(2, self.V - 2)]

def fixed_block(V, A):
    F = set()
    for a in A: F |= {(a - 1) % V, a % V, (a + 1) % V}
    return F

def build(V, order, fam):
    """fam in {'T','G'}: relations of T(order) or G(order); slots of every fan of `order` with N = points before it. Returns (enc, slots dict)."""
    E = RefEnc(V); U = [x % V for x in order]; Us = set(U); F = fixed_block(V, U)
    for j in range(V):
        E.window_relations(F | {j, (j + 1) % V}, Us, with_R=(fam == 'T'), with_GP=True)
    slots = {}
    for i, u in enumerate(U):
        N = set(U[:i])
        for j in E.fan_slots(u):
            slots[(u, j)] = E.slot(u, j, N)
    return E, slots

def maximise(E, slot_list, solver='cadical195', upper=None):
    """exact maximum of sum(slots) = #plus - #minus over E.cl. Encodes 'sum >= K' as at most n-K of the literals {-p, m} true."""
    lits = []
    for (p, m) in slot_list: lits += [-p, m]
    n = len(slot_list)
    tot = ITotalizer(lits=lits, ubound=len(lits), top_id=E.n)
    S = Solver(name=solver, bootstrap_with=E.cl + tot.cnf.clauses)
    K = n if upper is None else upper
    while K > -n:
        # sum >= K  <=>  (#(-p true) + #(m true)) <= n - K  [since sum = n - (#p false) - #m ... see note]
        # note: sum = #p - #m ; number of true lits among {-p, m} = (n - #p) + #m = n - sum. So sum >= K <=> count <= n - K.
        if S.solve(assumptions=[-tot.rhs[n - K]] if n - K < len(lits) else []): break
        K -= 1
    model = S.get_model(); S.delete()
    return K, model

def max_plus_sign(E, slot_list, solver='cadical195'):
    return maximise(E, slot_list, solver)[0]
