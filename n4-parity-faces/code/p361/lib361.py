"""P361 helper: F* faces as dual polygons.  For a labelled sphere (facets = (N-4)-sets as bitmasks), each F* face E has complement
T = (t0..t5) sorted; the facets around E are E u {t_u, t_v}; we record the cycle as a list of dual edges (u, v) (positions in T),
each with its facet index, orientation sign sig (all facets), and H-name (i,j) or None."""
import sys, os, itertools, json, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'p356'))
from fliplib import Setting, bits
def fstar_T(N):
    out = []
    for a in range(1, N - 1):
        for b in range(a + 3, N - 1):
            if b == a + 3 or ((a == 1 or b == N - 2) and b - a >= 5): out.append((a, b))
    return out
def orient_all(fl):
    ridges = {}
    for t, F in enumerate(fl):
        for v in bits(F): ridges.setdefault(F ^ (1 << v), []).append(t)
    sig = [0] * len(fl); sig[0] = 1; st = [0]; pos = [{v: p for p, v in enumerate(bits(F))} for F in fl]
    while st:
        t = st.pop(); F = fl[t]
        for v in bits(F):
            R = F ^ (1 << v); a, b = ridges[R]; u = b if a == t else a; w = bits(fl[u] ^ R)[0]
            s = -sig[t] * (-1) ** (pos[t][v] + pos[u][w])
            if sig[u] == 0: sig[u] = s; st.append(u)
            else: assert sig[u] == s
    return sig, ridges
class Cx:
    def __init__(self, N, facets):
        self.N = N; self.S = Setting(N); self.fl = sorted(facets); self.idx = {F: t for t, F in enumerate(self.fl)}
        self.sig, self.ridges = orient_all(self.fl); ALL = (1 << N) - 1
        self.H = {}   # (i,j) -> sign
        for F, ij in self.S.H.items():
            if F in self.idx: self.H[ij] = self.sig[self.idx[F]]
        self.U = len(self.H); self.k = (N - 2) // 2
        self.cyc = {}
        for (a, b) in fstar_T(N):
            T = (a - 1, a, a + 1, b - 1, b, b + 1); E = ALL
            for v in T: E ^= 1 << v
            around = [t for t, F in enumerate(self.fl) if F & E == E]
            if not around: self.cyc[(a, b)] = []; continue
            # walk
            order = [around[0]]
            while True:
                cur = order[-1]; nxt = None
                for v in bits(self.fl[cur] ^ E):
                    R = self.fl[cur] ^ (1 << v); u = [x for x in self.ridges[R] if x != cur][0]
                    if len(order) == 1 or u != order[-2]: nxt = u; break
                if nxt == order[0]: break
                order.append(nxt)
            assert sorted(order) == sorted(around)
            edges = []
            for t in order:
                uv = tuple(p for p, v in enumerate(T) if self.fl[t] >> v & 1)
                nm = self.S.H.get(self.fl[t]); edges.append(dict(t=t, uv=uv, sig=self.sig[t], H=nm))
            self.cyc[(a, b)] = edges
    def name(self, t):
        F = self.fl[t]; ij = self.S.H.get(F)
        return '(%d,%d)' % ij if ij else 'n' + ''.join(str(v) for v in range(self.N) if not F >> v & 1)
def tname(N, a, b): return f'W{a}' if b == a + 3 else f'E({a},{b})'
