"""Reviewer's independent V0-chain / Omega code.
Chambers and 2-faces are enumerated combinatorially from the vertices (triple / pair intersection rays) of the
arrangement {S_k}; no LP is used for the arrangement.  The 2-chain Z on the sub-faces is parametrised by chamber
potentials F and a base chain c0 = cone from o over -H:  Z_f = F_w - F_u + lambda_f, lambda_f = I(path X_u->m_f->X_w, c0).
V0: Z_f in {-1,0}.  Objective: sum over designated crossings of (-Z).  Solved by scipy milp (integrality enforced)
and, separately, by LP to compare."""
import random, itertools, sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds, linprog
from scipy.sparse import coo_matrix
sys.path.insert(0, '/home/claude/review79/rev')
from geo import *


class Arr:
    def __init__(self, H, qs, seed=0, pts=None):
        """pts: optional list of points defining spheres (S_k = span(v_k, v_{k+1}, pts[k])); default qs."""
        self.H = H; self.qs = qs; n = self.n = len(H)
        P = pts or qs
        self.N = [cross(H[k], P[k], H[(k+1) % n]) for k in range(n)]   # N.y = det(v_k, p_k, v_{k+1}, y)
        # orientation must agree with D_k for qs
        for k in range(n):
            if sg(dot(self.N[k], qs[k])) != 0:
                raise Degen('qs not on sphere')
            # compare with D_k orientation using a test point
        self.rng = random.Random(seed)
        self.r = rvec(self.rng, 10**7)
        self._chambers(); self._faces()

    def sgnv(self, y, skip=()):
        out = []
        for l in range(self.n):
            if l in skip:
                out.append(0); continue
            d = dot(self.N[l], y)
            if d == 0:
                raise Degen('point on sphere %d' % l)
            out.append(1 if d > 0 else -1)
        return tuple(out)

    def _chambers(self):
        n = self.n; N = self.N
        rays = {}
        for tri in itertools.combinations(range(n), 3):
            a, b, c = tri
            g = cross(N[a], N[b], N[c])
            for s in (1, -1):
                rr = scal(s, g)
                base = self.sgnv(rr, skip=tri)
                for sa, sb, sc in itertools.product((1, -1), repeat=3):
                    v = list(base); v[a], v[b], v[c] = sa, sb, sc; v = tuple(v)
                    rays.setdefault(v, []).append(rr)
        from math import comb
        expect = 2*sum(comb(n-1, i) for i in range(4))
        if len(rays) != expect:
            raise Degen('chamber count %d vs %d' % (len(rays), expect))
        self.ch = list(rays); self.idx = {s: i for i, s in enumerate(self.ch)}
        self.X = []
        for s in self.ch:
            # positive combination of all incident rays, normalised to comparable sizes
            mx = [max(abs(t) for t in rr) for rr in rays[s]]
            L = 1
            for m in mx: L = max(L, m)
            X = (0, 0, 0, 0)
            for rr, m in zip(rays[s], mx):
                X = add(X, scal(L // m + 1, rr))
            if self.sgnv(X) != s:
                raise Degen('chamber point')
            self.X.append(X)

    def _faces(self):
        n = self.n; N = self.N; H = self.H
        self.faces = []        # list of dicts: k, sv (sign vector with 0 at k), split(bool), pts {ts: m}
        self.fidx = {}
        from math import comb
        for k in range(n):
            rays = {}
            others = [l for l in range(n) if l != k]
            for a, b in itertools.combinations(others, 2):
                g = cross(N[k], N[a], N[b])
                for s in (1, -1):
                    rr = scal(s, g)
                    base = self.sgnv(rr, skip=(k, a, b))
                    for sa, sb in itertools.product((1, -1), repeat=2):
                        v = list(base); v[a], v[b] = sa, sb
                        rays.setdefault(tuple(v), []).append(rr)
            expect = 2*sum(comb(n-2, i) for i in range(3))
            if len(rays) != expect:
                raise Degen('face count')
            # faces crossed by -h_k
            vk, vk1 = H[k], H[(k+1) % n]
            lams = []
            for j in others:
                A_, B_ = dot(N[j], vk), dot(N[j], vk1)   # N_j.(-((1-l)vk + l vk1)) = 0  <=> (1-l)A + l B = 0
                if A_ == 0 or B_ == 0:
                    continue        # j = k-1 or k+1: endpoint
                if (A_ > 0) != (B_ > 0):
                    lams.append(Fraction(A_, A_ - B_))
            lams = sorted(lams)
            bps = [Fraction(0)] + lams + [Fraction(1)]
            crossed = {}
            for i in range(len(bps)-1):
                lm = (bps[i] + bps[i+1]) / 2
                D = lm.denominator
                y = neg(add(scal(D - lm.numerator, vk), scal(lm.numerator, vk1)))
                sv = self.sgnv(y, skip=(k,))
                crossed[sv] = y
            q = self.qs[k]
            for sv, rl in rays.items():
                f = {'k': k, 'sv': sv}
                mx = [max(abs(t) for t in rr) for rr in rl]; L = max(mx)
                m = (0, 0, 0, 0)
                for rr, mm in zip(rl, mx):
                    m = add(m, scal(L // mm + 1, rr))
                if self.sgnv(m, skip=(k,)) != sv:
                    raise Degen('face point')
                if sv in crossed:
                    y = crossed[sv]
                    pts = {}
                    for ts in (1, -1):
                        T = 10**3
                        while True:
                            mm = add(scal(T, y), scal(ts, q))
                            if self.sgnv(mm, skip=(k,)) == sv:
                                break
                            T *= 1000
                            if T > 10**60:
                                raise Degen('split point')
                        _, _, t = coords(vk, vk1, q, mm, self.r)
                        assert sg(t) == ts
                        pts[ts] = mm
                    f['split'] = True; f['pts'] = pts
                else:
                    f['split'] = False; f['pts'] = {0: m}
                for ts in f['pts']:
                    self.fidx[(k, sv, ts)] = len(self.faces) * 0  # placeholder
                self.faces.append(f)
        # flatten into sub-faces
        self.sub = []; self.sidx = {}
        for f in self.faces:
            for ts, m in f['pts'].items():
                self.sidx[(f['k'], f['sv'], ts)] = len(self.sub)
                self.sub.append((f['k'], f['sv'], ts, m))

    def locate(self, k, c):
        sv = self.sgnv(c, skip=(k,))
        if (k, sv, 0) in self.sidx:
            return self.sidx[(k, sv, 0)]
        H = self.H; n = self.n
        _, _, t = coords(H[k], H[(k+1) % n], self.qs[k], c, self.r)
        if t == 0:
            raise Degen
        return self.sidx[(k, sv, sg(t))]

    def lambdas(self, o):
        """lambda for each sub-face; Z = F_w - F_u + lambda"""
        H = self.H; n = self.n
        negH = [neg(v) for v in H]
        tris = []
        for i in range(n):
            P, Q = negH[i], negH[(i+1) % n]
            tris.append((o, P, Q, cross(o, P, Q)))
        self.lam = []; self.uw = []
        for (k, sv, ts, m) in self.sub:
            su = list(sv); su[k] = -1; sw = list(sv); sw[k] = 1
            u, w = self.idx[tuple(su)], self.idx[tuple(sw)]
            Xu, Xw = self.X[u], self.X[w]
            # bring to comparable scale
            sc = lambda a: a
            lam = 0
            for a, b in ((Xu, m), (m, Xw)):
                for (p, P, Q, nr) in tris:
                    lam += seg_tri(a, b, p, P, Q, nr, self.r)
            self.lam.append(lam); self.uw.append((u, w))

    def Z(self, F):
        return [F[w] - F[u] + lam for (u, w), lam in zip(self.uw, self.lam)]


def solve(arr, weights, lo=-1, hi=0, maximize=False, integral=True):
    """weights: dict subface -> count of designated crossings. Objective: sum w * (-Z). Returns (value, F)."""
    V = len(arr.ch); m = len(arr.sub)
    rows, cols, data = [], [], []
    lb = []; ub = []
    for j, ((u, w), lam) in enumerate(zip(arr.uw, arr.lam)):
        rows += [j, j]; cols += [w, u]; data += [1, -1]
        lb.append(lo - lam); ub.append(hi - lam)
    A = coo_matrix((data, (rows, cols)), shape=(m, V)).tocsr()
    c = np.zeros(V)
    for j, wt in weights.items():
        u, w = arr.uw[j]
        c[u] += wt; c[w] -= wt          # -Z = F_u - F_w - lam
    const = -sum(wt*arr.lam[j] for j, wt in weights.items())
    if maximize:
        c = -c
    bl = np.full(V, -np.inf); bu = np.full(V, np.inf); bl[0] = bu[0] = 0
    res = milp(c, constraints=[LinearConstraint(A, lb, ub)], bounds=Bounds(bl, bu),
               integrality=np.ones(V) if integral else np.zeros(V))
    if res.status != 0:
        return None, None
    F = [int(round(v)) for v in res.x]
    Zs = arr.Z(F)
    assert all(lo <= z <= hi for z in Zs), 'rounded solution infeasible'
    val = sum(wt*(-Zs[j]) for j, wt in weights.items())
    return val, F
