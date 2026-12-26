# Exact geometry (reader 2): integer homogeneous coordinates, Bareiss determinants, Radon splits of 6-sets.
import itertools, re
from fractions import Fraction
from math import lcm

def bareiss_sign(M):
    M = [row[:] for row in M]; n = len(M); sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if M[i][k] != 0: sw = i; break
            if sw is None: return 0
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    d = M[n - 1][n - 1]
    return sign * (1 if d > 0 else -1 if d < 0 else 0)

def homog_int(pt):
    fr = [Fraction(1)] + [Fraction(c) for c in pt]
    L = 1
    for f in fr: L = lcm(L, f.denominator)
    return [int(f * L) for f in fr]   # positive scaling: signs of dependences unchanged

def load_neighborly(path):
    shapes = []
    for line in open(path):
        line = line.strip()
        if not line: continue
        i, rest = line.split(':', 1)
        tups = re.findall(r'\(([^()]*)\)', rest)
        pts = [[Fraction(s.strip()) for s in t.split(',')] for t in tups]
        shapes.append((int(i), pts))
    return shapes

def load_int(path):
    pts = []
    for line in open(path):
        line = line.strip()
        if not line or line.startswith('#'): continue
        pts.append([int(s) for s in line.split()][:4])
    return pts

class Shape:
    def __init__(self, pts):
        self.V = len(pts)
        H = [homog_int(p) for p in pts]
        self.chi = {}
        for S in itertools.combinations(range(self.V), 5):
            s = bareiss_sign([H[i] for i in S])
            if s == 0: raise ValueError("not in general position")
            self.chi[S] = s
        self.sp = {}
        for T in itertools.combinations(range(self.V), 6):
            pos = []
            for j in range(6):
                lam = (-1) ** j * self.chi[T[:j] + T[j + 1:]]
                if lam > 0: pos.append(T[j])
            A = frozenset(pos); Tf = frozenset(T)
            self.sp[Tf] = A if T[0] in A else Tf - A
    def split(self, T):
        T = frozenset(T); A = self.sp[T]; return A, T - A
    def P(self, s, K):
        T = frozenset(K) | {s}; A, B = self.split(T)
        return (A if s in A else B) - {s}
    def same(self, T, a, b):
        A, B = self.split(T); return (a in A) == (b in A)
    def shadow(self, e1, e2, L, E):
        L = frozenset(L)
        for p in E:
            if p in L or p == e1 or p == e2: continue
            A, B = self.split(L | {p, e1, e2})
            if (A if min(L) in A else B) != L: return False
        return True
    def deg3_links(self, e1, e2, E):
        others = [p for p in E if p not in (e1, e2)]
        return [frozenset(L) for L in itertools.combinations(others, 3) if self.shadow(e1, e2, L, E)]
    def cyc_order(self, E7):
        """Lemma 1 test: return a cyclic order of E7 in which all 7 splits alternate, or None."""
        E7 = list(E7); Ef = frozenset(E7)
        def adj(p, q):
            return all(not self.same(Ef - {r}, p, q) for r in E7 if r not in (p, q))
        nb = {p: [q for q in E7 if q != p and adj(p, q)] for p in E7}
        if any(len(nb[p]) != 2 for p in E7): return None
        order = [E7[0], nb[E7[0]][0]]
        while len(order) < 7:
            nxt = [q for q in nb[order[-1]] if q != order[-2]][0]
            order.append(nxt)
        if order[0] not in nb[order[-1]] or len(set(order)) != 7: return None
        for i in range(7):
            o6 = order[:i] + order[i + 1:]
            A = frozenset(o6[0::2])
            Ar, Br = self.split(o6)
            if A != Ar and A != Br: return None
        return order
