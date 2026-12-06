"""Referee's own implementation of the published objects (addenda 7-9), written from the statements, not from the bundle.

- A sign function chi on ordered 4-tuples of Z_V, alternating; stored on sorted 4-sets.
- Twist by N: every bracket times (-1)^{|T cap N|}.
- Lemma M (addendum 9, fan side +1), in the published p/q/tau form:
    p_j = [y-1, y, j, j+1], q_j = [y, y+1, j, j+1], tau_k = [y-1, y, k, y+1];
    slot j (edge (j, j+1), j = y+2 .. y-3) covers iff p_j = q_j = tau_{j+1} = -tau_j, and then contributes p_j.
- Geometry: deg C for a real map by cone membership of a generic u (facets of C(V,4): {i,i+1,j,j+1}).
"""
import itertools, numpy as np

def perm_sign(T):
    T = list(T); s = 1
    for i in range(len(T)):
        for j in range(i + 1, len(T)):
            if T[i] > T[j]: s = -s
    return s

class Chi:
    """alternating sign function on 4-tuples of Z_V, given by values on sorted 4-sets"""
    def __init__(self, V, vals):
        self.V = V; self.vals = vals           # dict sorted-tuple -> +-1
    def br(self, T, N=()):
        T = tuple(t % self.V for t in T)
        assert len(set(T)) == 4
        s = perm_sign(T) * self.vals[tuple(sorted(T))]
        if N:
            s *= (-1) ** len(set(T) & set(N))
        return s
    @staticmethod
    def random(V, rng):
        return Chi(V, {S: int(rng.choice([-1, 1])) for S in itertools.combinations(range(V), 4)})
    @staticmethod
    def from_map(C):
        V = len(C)
        return Chi(V, {S: int(np.sign(np.linalg.det(C[list(S)]))) for S in itertools.combinations(range(V), 4)})

def slot(chi, y, j, N=()):
    """value of slot j (edge (j, j+1)) of the side-+1 fan of y in chi^N, by Lemma M"""
    V = chi.V
    p = chi.br((y - 1, y, j, j + 1), N)
    q = chi.br((y, y + 1, j, j + 1), N)
    t1 = chi.br((y - 1, y, j + 1, y + 1), N)
    t0 = chi.br((y - 1, y, j, y + 1), N)
    return p if (p == q == t1 == -t0) else 0

def slots_of(y, V):
    return [(y + d) % V for d in range(2, V - 2)]      # j = y+2 .. y-3  (V-4 slots)

def w(chi, y, N=()):
    return sum(slot(chi, y, j, N) for j in slots_of(y, chi.V))

def ordering_sum(chi, order):
    s = 0
    for i, u in enumerate(order):
        s += w(chi, u, tuple(order[:i]))
    return s

# ---------- geometry ----------
def facets(V):
    return [(i, (i + 1) % V, j, (j + 1) % V) for i in range(V) for j in range(i + 2, V) if (j + 1) % V != i]

def deg(C, u=None, rng=None):
    """degree of the real map C: sum over facets G of sign det(C_G) [u in open cone of C_G]"""
    V = len(C)
    if u is None:
        u = (rng or np.random.default_rng(1)).standard_normal(4)
    d = 0
    for G in facets(V):
        M = C[list(G)].T                       # columns = the four vectors
        lam = np.linalg.solve(M, u)
        if (lam > 0).all():
            d += int(np.sign(np.linalg.det(M)))
    return d

def negate(C, N):
    D = C.copy()
    for n in N: D[n % len(C)] = -D[n % len(C)]
    return D

if __name__ == '__main__':
    rng = np.random.default_rng(7)
    bad = 0; tested = 0; maxw = 0
    for trial in range(60):
        V = int(rng.integers(7, 14))
        C = rng.standard_normal((V, 4))
        # a few trig-like maps for larger |w|
        if trial % 4 == 0:
            b = (V - 3) // 2; t = 2 * np.pi * np.arange(V) / V
            C = np.stack([np.cos(b * t), np.sin(b * t), np.cos((b + 1) * t), np.sin((b + 1) * t)], 1) + 0.05 * rng.standard_normal((V, 4))
        N = tuple(int(x) for x in rng.choice(V, size=int(rng.integers(0, 4)), replace=False))
        CN = negate(C, N)
        chi = Chi.from_map(C)
        d0 = deg(CN, rng=rng)
        for y in range(V):
            if y in N: continue
            geo = d0 - deg(negate(CN, (y,)), rng=rng)
            lm = w(chi, y, N)
            tested += 1; maxw = max(maxw, abs(geo))
            if geo != lm:
                bad += 1; print('MISMATCH', V, y, N, geo, lm)
        # (A1): all ordering sums equal deg C - deg C^(U)
        U = tuple(int(x) for x in rng.choice(V, size=3, replace=False))
        S = deg(C, rng=rng) - deg(negate(C, U), rng=rng)
        for order in itertools.permutations(U):
            if ordering_sum(chi, order) != S:
                bad += 1; print('A1 MISMATCH', V, U, order)
    print(f'Lemma M vs geometry: {tested} (map, y, N) cases, max |w| = {maxw}, mismatches = {bad}')
