"""Exact (integer) evaluation of degrees and link degrees of vertex maps on the cyclic polytope C(V,4).

Conventions (as in the earlier addenda of this repository):
  facets  G = (i, i+1, j, j+1), indices mod V, the closing edge written (V-1, 0);
  s_G     = sign det(C_i, C_{i+1}, C_j, C_{j+1}) with the rows in exactly this order;
  deg     = sum_G s_G [u in the open cone of C_G]  (u generic; independent of u);
  P_G(u)  = set of vertices of G whose coordinate of u in the basis C_G is negative;
  w_T     = sum_{G >= T} s_G [P_G(u) subset of T]   (link degree of the face T; independent of u);
  S(U)    = sum over nonempty faces T of U of (-1)^(|T|-1) w_T  (= deg C - deg C^(U), twist-cost formula).
Every pair of vertices is an edge of C(V,4); a triple is a face only if it contains two cyclic neighbours
(for a triple in no facet the link degree computed below is 0, as it should be).
"""
import random, itertools

def facets(V):
    return [(i, (i + 1) % V, j, (j + 1) % V) for i in range(V) for j in range(i + 2, V) if (j + 1) % V != i]

def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))

def det4(r):
    a, b, c, d = r
    tot = 0
    for k in range(4):
        minor = [[x for m, x in enumerate(row) if m != k] for row in (b, c, d)]
        tot += (-1) ** k * a[k] * det3(*minor)
    return tot

def sgn(x):
    return (x > 0) - (x < 0)

class Map:
    """A vertex map C (list of integer 4-vectors) on C(V,4)."""
    def __init__(self, C):
        self.C = [tuple(int(x) for x in c) for c in C]
        self.V = len(self.C)
        self.F = facets(self.V)
        self.D = [det4([self.C[k] for k in G]) for G in self.F]
        if any(d == 0 for d in self.D):
            raise ValueError("a facet determinant is zero: not a map")

    def all_minors_nonzero(self):
        return all(det4([self.C[k] for k in S]) != 0 for S in itertools.combinations(range(self.V), 4))

    def negsets(self, u):
        """P_G(u) for every facet, by Cramer's rule; raises if u is not generic."""
        out = []
        for G, D in zip(self.F, self.D):
            neg = set()
            for t, k in enumerate(G):
                rows = [self.C[m] for m in G]
                rows[t] = u
                Dk = det4(rows)
                if Dk == 0:
                    raise ValueError("u not generic")
                if sgn(Dk) != sgn(D):
                    neg.add(k)
            out.append(frozenset(neg))
        return out

    def generic_u(self, rng, size=10 ** 12):
        while True:
            u = tuple(rng.randint(-size, size) for _ in range(4))
            try:
                return u, self.negsets(u)
            except ValueError:
                pass

    def deg(self, rng):
        u, P = self.generic_u(rng)
        return sum(sgn(D) for D, p in zip(self.D, P) if not p)

    def w(self, T, rng, P=None):
        T = frozenset(T)
        if P is None:
            _, P = self.generic_u(rng)
        return sum(sgn(D) for G, D, p in zip(self.F, self.D, P) if T <= set(G) and p <= T)

    def S(self, U, rng):
        U = list(U)
        _, P = self.generic_u(rng)
        Fset = {frozenset(G) for G in self.F}
        tot = 0
        for r in range(1, min(len(U), 4) + 1):
            for T in itertools.combinations(U, r):
                if r == 4 and frozenset(T) not in Fset:
                    continue          # a 4-set is a face only if it is a facet
                tot += (-1) ** (r - 1) * self.w(T, rng, P)
        return tot

    def negate(self, U):
        return Map([tuple(-x for x in c) if k in U else c for k, c in enumerate(self.C)])

def lift_points(P, U=()):
    """Points P_k in Z^3 -> vectors (P_k, 1); for k in U the vector -(P_k, 1).  {k in U} is then a strict half-space set
    for the functional l(x, t) = -t."""
    return [tuple(-x for x in (*p, 1)) if k in U else (*p, 1) for k, p in enumerate(P)]

if __name__ == "__main__":
    rng = random.Random(1)
    C = [[rng.randint(-50, 50) for _ in range(4)] for _ in range(9)]
    M = Map(C)
    print("deg at two u:", M.deg(rng), M.deg(rng))
