"""Batch-15 referee library (OWN code).  Nothing from the authors' p398-p405 drivers is imported.

Conventions are derived from the definitions only (Addendum 28 section 1, Addendum 29 section 2):
  * a path is a list of N = 2k+2 vectors g_0..g_{N-1} in R^3 (exact Fractions); arc i = (g_{i-1}, g_i), i = 1..N-1;
  * pair (i, j), 1 <= i, i+2 <= j <= N-1, uses the four labels S_ij = (i-1, i, j-1, j);
  * with a,b,c,d = g_{i-1}, g_i, g_{j-1}, g_j the Cramer dependence is
        dep = (det(b,c,d), -det(a,c,d), det(a,b,d), -det(a,b,c)),  dep_a a + dep_b b + dep_c c + dep_d d = 0;
    the pair CROSSES iff dep has one strict sign sigma; then alpha = sigma*dep > 0 and iota = -sigma;
  * X(h) = sum over crossing pairs of iota * sign(alpha . (h_{i-1}, h_i, h_{j-1}, h_j)).
The sign convention is NOT taken on trust: check_4d() lifts (g, h) to R^4 with M = e_4 and recomputes x = sum s_t [+-M in cone]
directly from 4x4 determinants and cone membership (the Addendum 28 definition), and compares with X(h).

The 'oracle' (reviewed batch-10/14 game DP and tables) is imported only by game_oracle() / U0_oracle()."""
import itertools, os, sys, json, random
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# ------------------------------------------------------------------------------------------------ exact basics
def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))

def det_exact(M):
    """exact determinant of a square Fraction matrix (Gaussian elimination)"""
    M = [list(r) for r in M]; n = len(M); d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]; iv = 1 / M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] * iv; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d

def solve_exact(A, b):
    """exact solution of a square nonsingular system A x = b"""
    n = len(A); M = [list(A[r]) + [b[r]] for r in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]; iv = 1 / M[c][c]; M[c] = [x * iv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[r][n] for r in range(n)]

def nullspace_exact(cols, nrows):
    """basis of {x : sum_q x_q cols[q] = 0} (cols: list of Fraction vectors of length nrows)"""
    m = len(cols); M = [[cols[q][r] for q in range(m)] for r in range(nrows)]
    piv = []; r = 0
    for c in range(m):
        p = next((x for x in range(r, nrows) if M[x][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; iv = 1 / M[r][c]; M[r] = [x * iv for x in M[r]]
        for x in range(nrows):
            if x != r and M[x][c] != 0:
                f = M[x][c]; M[x] = [y - f * z for y, z in zip(M[x], M[r])]
        piv.append(c); r += 1
        if r == nrows: break
    out = []
    for fc in [c for c in range(m) if c not in piv]:
        v = [Fr(0)] * m; v[fc] = Fr(1)
        for x, pc in enumerate(piv): v[pc] = -M[x][fc]
        out.append(v)
    return out

def to_fr(x):
    """JSON coordinate -> exact Fraction: strings are read as written ('-767/1000', '0.699'); floats as their exact binary value"""
    if isinstance(x, str): return Fr(x)
    return Fr(float(x))

def load_path(fn, index=None):
    """returns (G, meta).  Accepts {'g': ...}, {'certs': [...]} (index) or a .jsonl of hits (index = line)"""
    if fn.endswith('.jsonl'):
        lines = [json.loads(l) for l in open(fn) if l.strip()]
        d = lines[0 if index is None else index]
    else:
        d = json.load(open(fn))
        if 'certs' in d: d = d['certs'][0 if index is None else index]
    G = [tuple(to_fr(x) for x in p) for p in d['g']]
    return G, d

# ------------------------------------------------------------------------------------------------ chirotope, genericity
def chirotope(G):
    """dict sorted triple -> sign of det; raises on a zero (non-generic path).  Also returns min |det| / (product of norms)."""
    N = len(G); t = {}; mn = None
    nrm = [float(sum(x * x for x in g)) ** 0.5 for g in G]
    for a, b, c in itertools.combinations(range(N), 3):
        v = det3(G[a], G[b], G[c])
        if v == 0: raise ValueError('non-generic triple %s' % ((a, b, c),))
        t[(a, b, c)] = 1 if v > 0 else -1
        r = abs(float(v)) / (nrm[a] * nrm[b] * nrm[c]); mn = r if mn is None else min(mn, r)
    return t, mn

def chi_call(t, a, b, c):
    s = 1; x = [a, b, c]
    for i in range(3):
        for j in range(i + 1, 3):
            if x[i] > x[j]: s = -s
    return s * t[tuple(sorted(x))]

# ------------------------------------------------------------------------------------------------ the 2D model
def dep4(a, b, c, d):
    return (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))

def crossing_pairs(G):
    """list of (pair (i,j), alpha placed in R^N as a dict {label: coeff}, iota).  Pairs with a zero dependence coefficient
    raise (cannot happen on a generic path)."""
    N = len(G); out = []
    for i in range(1, N):
        for j in range(i + 2, N):
            lab = (i - 1, i, j - 1, j)
            dep = dep4(*(G[x] for x in lab))
            assert all(x != 0 for x in dep)
            if all(x > 0 for x in dep) or all(x < 0 for x in dep):
                sg = 1 if dep[0] > 0 else -1
                out.append(((i, j), {l: sg * c for l, c in zip(lab, dep)}, -sg))
    return out

def X_of_h(P, h):
    """X(h) and the eta pattern; raises if h is not generic for some crossing pair"""
    X = 0; eta = []
    for (ij, al, io) in P:
        v = sum(c * h[l] for l, c in al.items())
        if v == 0: raise ValueError('non-generic heights at pair %s' % (ij,))
        e = 1 if v > 0 else -1; eta.append(e); X += io * e
    return X, eta

def check_4d(G, h):
    """ground truth from R^4 (Addendum 28 definitions) for the polygon Gamma = (M, C_0..C_{N-1}), M = e_4, C_l = (g_l, h_l):
    x = sum over facets t not containing M of s_t [M or -M in cone(C_t)], s_t = sign det(C_{i-1}, C_i, C_{j-1}, C_j).
    Returns (x, per-pair dict (i,j) -> (s_t, +1/-1/0))."""
    N = len(G); C = [tuple(G[l]) + (h[l],) for l in range(N)]; M = (Fr(0), Fr(0), Fr(0), Fr(1))
    x = 0; per = {}
    for i in range(1, N):
        for j in range(i + 2, N):
            cols = [C[i - 1], C[i], C[j - 1], C[j]]
            D = det_exact([list(r) for r in cols])       # rows = the four points; det of rows = det of columns
            assert D != 0
            s = 1 if D > 0 else -1
            A = [[cols[q][r] for q in range(4)] for r in range(4)]     # columns = points
            lam = solve_exact(A, list(M))
            assert all(v != 0 for v in lam)
            hit = 1 if all(v > 0 for v in lam) else (-1 if all(v < 0 for v in lam) else 0)
            per[(i, j)] = (s, hit)
            if hit: x += s
    return x, per

# ------------------------------------------------------------------------------------------------ Gordan certificates
class Flip:
    """exact realisability tests for sign patterns eta on the crossing pairs of one path"""
    def __init__(self, G, seed=15):
        self.G = G; self.N = len(G); self.P = crossing_pairs(G); self.U = len(self.P)
        self.iota = [io for _, _, io in self.P]
        self.vec = [[al.get(r, Fr(0)) for r in range(self.N)] for _, al, _ in self.P]
        A = np.array([[float(x) for x in v] for v in self.vec]).T.reshape(self.N, self.U)           # N x U
        self.scale = np.abs(A).max(axis=0) if self.U else np.zeros(0); self.Af = A / self.scale[None, :]
        self.rng = np.random.default_rng(seed); self.nlp = 0

    def pattern(self, flips):
        s = list(self.iota)
        for p in flips: s[p] = -s[p]
        return s

    def verify_cert(self, s, lam):
        """lam: dict p -> Fraction.  Exact check: lam > 0 on its support, sum 1, sum lam_p s_p alpha_p = 0."""
        if not lam or any(v <= 0 for v in lam.values()) or sum(lam.values()) != 1: return False
        for r in range(self.N):
            if sum(lam[p] * s[p] * self.vec[p][r] for p in lam) != 0: return False
        return True

    def certify(self, s, tries=8):
        """exact Gordan certificate for pattern s or None.  None also means 'the LP is infeasible' (then realise() decides)."""
        U, N = self.U, self.N
        Aeq = np.vstack([self.Af * np.array(s, float)[None, :], np.ones((1, U))]); beq = np.r_[np.zeros(N), 1.0]
        for t in range(tries):
            c = np.zeros(U) if t == 0 else self.rng.random(U)
            meth = 'highs-ds' if t % 2 == 0 else 'highs-ipm'
            self.nlp += 1
            res = linprog(c, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * U, method=meth)
            if res.status == 2: return None
            if res.status != 0: continue
            S = [p for p in range(U) if res.x[p] > 1e-9]
            B = nullspace_exact([[s[p] * self.vec[p][r] for r in range(N)] for p in S], N)
            lam = None
            if len(B) == 1:
                v = B[0]
                if all(x <= 0 for x in v): v = [-x for x in v]
                if all(x > 0 for x in v): lam = v
            elif len(B) > 1:      # project the float solution onto the exact null space and rationalise
                Bf = np.array([[float(x) for x in b] for b in B]).T
                xs = np.array([res.x[p] / self.scale[p] for p in S])
                coef, *_ = np.linalg.lstsq(Bf, xs, rcond=None)
                for den in (10 ** 3, 10 ** 6, 10 ** 9):
                    cq = [Fr(float(c_)).limit_denominator(den) for c_ in coef]
                    v = [sum(cq[a] * B[a][q] for a in range(len(B))) for q in range(len(S))]
                    if all(x > 0 for x in v): lam = v; break
            if lam is None: continue
            tot = sum(lam); L = {S[q]: lam[q] / tot for q in range(len(S))}
            if self.verify_cert(s, L): return L
        return None

    def realise(self, s):
        """exact rational heights h with s_p alpha_p.h >= 1 > 0 for all p (scale-free LP), or None"""
        U, N = self.U, self.N
        A = -(np.array([[float(x) for x in v] for v in self.vec]) * np.array(s, float)[:, None])
        for t in range(3):
            c = np.zeros(N) if t == 0 else self.rng.standard_normal(N) * 1e-3
            res = linprog(c, A_ub=A, b_ub=-np.ones(U), bounds=[(None, None)] * N, method='highs')
            if res.status != 0:
                if res.status == 2: return None
                continue
            for den in (10 ** 4, 10 ** 8, 10 ** 12):
                h = [Fr(float(x)).limit_denominator(den) for x in res.x]
                if all(s[p] * sum(self.vec[p][r] * h[r] for r in range(N)) > 0 for p in range(U)): return h
        return None

    def X_eta(self, h):
        return X_of_h(self.P, h)

    def greedy_up(self, h, maxit=400):
        """lower-bound heuristic (exact): from heights h, repeatedly try to make one disagreeing pair agree while every
        currently agreeing pair keeps agreeing (scale-free LP: iota_p alpha_p.h >= 1 on the kept set + p, others free).
        Every accepted step raises X by >= 2.  Returns (X, exact h)."""
        U, N = self.U, self.N
        V = np.array([[float(x) for x in v] for v in self.vec]) * np.array(self.iota, float)[:, None]   # rows iota_p alpha_p
        X, eta = X_of_h(self.P, h)
        for it in range(maxit):
            agree = [p for p in range(U) if eta[p] == self.iota[p]]
            dis = [p for p in range(U) if eta[p] != self.iota[p]]
            if not dis: break
            self.rng.shuffle(dis); moved = False
            for p in dis:
                S = agree + [p]
                res = linprog(np.zeros(N), A_ub=-V[S], b_ub=-np.ones(len(S)), bounds=[(None, None)] * N, method='highs')
                self.nlp += 1
                if res.status != 0: continue
                for den in (10 ** 6, 10 ** 10, 10 ** 14):
                    h2 = [Fr(float(x)).limit_denominator(den) for x in res.x]
                    try: X2, eta2 = X_of_h(self.P, h2)
                    except ValueError: continue
                    if X2 > X: h, X, eta = h2, X2, eta2; moved = True; break
                if moved: break
            if not moved: break
        return X, h

    def milp_lower(self, B=1e4, tlimit=60, seed=0):
        """lower bound on Phi_true by a big-M MILP (z_p = 1 iff pair p agrees with iota; margin 1, |h| <= B); the optimum h is
        rationalised and X(h) recomputed EXACTLY, then raised by greedy_up.  A certified lower bound only (big-M cuts thin cells)."""
        from scipy.optimize import milp, LinearConstraint, Bounds
        U, N = self.U, self.N
        V = np.array([[float(x) for x in v] for v in self.vec]) * np.array(self.iota, float)[:, None]
        V = V / np.abs(V).sum(axis=1, keepdims=True)
        Mbig = B + 1.0
        # variables: h (N), z (U)
        A1 = np.hstack([V, -Mbig * np.eye(U)]); lb1 = np.full(U, 1 - Mbig)          # V h - M z >= 1 - M
        A2 = np.hstack([V, -Mbig * np.eye(U)]); ub2 = np.full(U, -1.0)               # V h - M z <= -1
        c = np.r_[np.zeros(N), -np.ones(U)]
        res = milp(c, constraints=[LinearConstraint(A1, lb1, np.inf), LinearConstraint(A2, -np.inf, ub2)],
                   integrality=np.r_[np.zeros(N), np.ones(U)], bounds=Bounds(np.r_[-B * np.ones(N), np.zeros(U)], np.r_[B * np.ones(N), np.ones(U)]),
                   options=dict(time_limit=tlimit, disp=False, presolve=True))
        if res.x is None: return None, None, res.status
        best = (None, None)
        for den in (10 ** 6, 10 ** 10):
            h = [Fr(float(x)).limit_denominator(den) for x in res.x[:N]]
            try: X, h = self.greedy_up(h)
            except ValueError: continue
            if best[0] is None or X > best[0]: best = (X, h)
        return best[0], best[1], (res.status, -res.fun if res.fun is not None else None)

    def exact_phi(self, maxit=3000, tlimit=60, log=None, seed_h=None):
        """Phi_true by combinatorial cutting planes (own): maximise sum iota_p eta_p over eta in {+-1}^U subject to 'no-good' cuts,
        one per Gordan certificate found (support S, pattern s: eta must differ from s somewhere on S; also from -s, since
        lambda certifies -s too).  Each MILP optimum eta* is tested: realisable (exact h) => it is Phi_true (the cut set only
        removes unrealisable patterns, so the MILP value is an upper bound); else its certificate becomes a cut.
        The upper bound rests on HiGHS's optimality for a 0/1 program with integer data; the lower bound is exact."""
        from scipy.optimize import milp, LinearConstraint, Bounds
        U = self.U; io = np.array(self.iota, float); cuts = []; lower = None; best_h = None; self.certlist = []
        if seed_h is not None:
            lower, best_h = X_of_h(self.P, seed_h)[0], seed_h
        def add_cut(s, S):
            self.certlist.append((list(s), list(S)))
            for sg in (1, -1):
                row = np.zeros(U); rhs = 1.0
                for p in S:
                    if sg * s[p] > 0: row[p] -= 1; rhs -= 1      # (1 - y_p) term
                    else: row[p] += 1                            # y_p term
                cuts.append((row, rhs))
        for it in range(maxit):
            c = -2 * io      # maximise sum io (2y - 1)
            cons = [LinearConstraint(np.array([r for r, _ in cuts]), np.array([b for _, b in cuts]), np.inf)] if cuts else []
            if lower is not None:   # only look for strictly better patterns
                cons.append(LinearConstraint((2 * io)[None, :], lower + io.sum() + 1 - 1e-6, np.inf))
            res = milp(c, constraints=cons, integrality=np.ones(U), bounds=Bounds(np.zeros(U), np.ones(U)),
                       options=dict(time_limit=tlimit, disp=False))
            if res.status == 2 or res.x is None:     # infeasible: nothing better than `lower` survives the cuts
                return dict(phi=lower, exact=True, iters=it, cuts=len(cuts) // 2, h=best_h, status='proved: no pattern above lower survives the cuts')
            if res.status != 0:
                return dict(phi=None, lower=lower, exact=False, iters=it, cuts=len(cuts) // 2, status='milp status %d' % res.status)
            y = np.round(res.x).astype(int); s = [1 if v else -1 for v in y]
            val = int(round(float(np.dot(io, s))))
            L = self.certify(s)
            if L is not None:
                add_cut(s, list(L.keys()))
            else:
                h = self.realise(s)
                if h is None:
                    return dict(phi=None, lower=lower, exact=False, iters=it, status='undecided pattern')
                lower, best_h = val, h
                if log: log('      iter %d: realisable pattern with X = %d (exact h)' % (it, val))
            if log and it % 200 == 0: log('      iter %d: cuts %d, current MILP optimum %d, lower %s' % (it, len(cuts) // 2, val, lower))
        return dict(phi=None, lower=lower, exact=False, iters=maxit, status='iteration cap')

    def verify_cuts_exact(self, cutlist, fmax, nodecap=5_000_000):
        """Solver-free check (own): with exact certificates cutlist = [(s, support)], show that every flip set F with |F| <= fmax
        is excluded.  DFS over G subset of F: at G pick an applicable certificate (pattern(G) = +-s on its support S); a realisable F
        containing G must flip some p in S - G.  Returns (True, nodes) if no node survives, (False, G) for a surviving G."""
        io = self.iota; U = self.U
        cuts = []
        for s, S in cutlist:
            Sm = 0; req = 0
            for p in S:
                Sm |= 1 << p
                if s[p] != io[p]: req |= 1 << p
            cuts.append((Sm, req)); cuts.append((Sm, Sm ^ req))
        seen = set(); stack = [0]; nodes = 0
        while stack:
            G = stack.pop()
            if G in seen: continue
            seen.add(G); nodes += 1
            if nodes > nodecap: return None, nodes
            best = None
            for Sm, req in cuts:
                if G & Sm == req:
                    ch = Sm & ~G
                    if best is None or bin(ch).count('1') < bin(best).count('1'): best = ch
                    if best == 0: break
            if best is None: return False, G
            if bin(G).count('1') >= fmax: continue          # children would exceed fmax
            p = 0; b = best
            while b:
                if b & 1: stack.append(G | (1 << p))
                b >>= 1; p += 1
        return True, nodes

    def decide(self, flips):
        """('U', certificate) or ('R', heights) or ('?', None)"""
        s = self.pattern(flips)
        L = self.certify(s)
        if L is not None: return 'U', L
        h = self.realise(s)
        if h is not None: return 'R', h
        return '?', None

    def enumerate(self, maxf, log=None):
        """brute force: every pattern with <= maxf flips.  Returns dict m -> (n_unrealisable, n_total, n_realisable, n_undecided)."""
        out = {}; supp = []
        for m in range(maxf + 1):
            nu = nr = nq = n = 0
            for F in itertools.combinations(range(self.U), m):
                n += 1; st, c = self.decide(F)
                if st == 'U': nu += 1; supp.append(len(c))
                elif st == 'R': nr += 1
                else: nq += 1
            out[m] = (nu, n, nr, nq)
            if log: log('    enumerate: %d-flip patterns: %d unrealisable (exact certificates), %d realisable, %d undecided, of %d' % (m, nu, nr, nq, n))
        return out, supp

    def tree(self, maxdepth, stop_at_realisable=True, log=None, nodecap=200000):
        """hitting-set search (own algorithm).  Node G = set of flipped pairs.  A certificate with support S for G also certifies
        every F with F cap S = G cap S, so any realisable F containing G must flip some p in S - G: children G + {p}.
        All nodes of depth <= d certified  =>  every pattern with <= d flips is unrealisable  =>  Phi_true <= U - 2(d+1).
        A realisable node at depth d (exact h)  =>  Phi_true >= U - 2d.  Returns dict with per-depth counts and the result."""
        level = {frozenset()}; res = dict(depth_counts=[], realisable=None, undecided=[], certs={})
        for d in range(maxdepth + 1):
            nxt = set(); nU = nR = nQ = 0
            for Gs in sorted(level, key=lambda z: sorted(z)):
                st, c = self.decide(sorted(Gs))
                if st == 'U':
                    nU += 1; res['certs'][tuple(sorted(Gs))] = {p: str(v) for p, v in c.items()}
                    if d < maxdepth:
                        for p in c:
                            if p not in Gs: nxt.add(Gs | {p})
                elif st == 'R':
                    nR += 1
                    if res['realisable'] is None:
                        res['realisable'] = (d, sorted(Gs), [str(x) for x in c])
                else:
                    nQ += 1; res['undecided'].append(sorted(Gs))
            res['depth_counts'].append((d, len(level), nU, nR, nQ))
            if log: log('    tree depth %d: %d nodes: %d certified unrealisable, %d realisable, %d undecided (LPs so far %d)' % (d, len(level), nU, nR, nQ, self.nlp))
            if nQ: break
            if nR and stop_at_realisable: break
            if d == maxdepth: break
            level = nxt
            if len(level) > nodecap: res['capped'] = True; break
        return res

# ------------------------------------------------------------------------------------------------ own parity LP
def windows(k):  return [(2 * s - 1, 2 * s + 2) for s in range(1, k)]
def blocks(k):   return [(2 * s - 1, 2 * t) for s in range(1, k + 1) for t in range(s + 2, k + 1)]
def T_of(a, b):  return (a - 1, a, a + 1, b - 1, b, b + 1)

def is_crossing4(G, Q):
    a, b, c, d = sorted(Q); dep = dep4(G[a], G[b], G[c], G[d])
    return all(x > 0 for x in dep) or all(x < 0 for x in dep)

def face_cycle(G, T):
    """facets of the face with label set T: 4-sets T - {u, v} that cross; the edges {u, v} form one cycle (checked);
    returned as the facets (frozensets) in cyclic order"""
    edges = [(u, v) for u, v in itertools.combinations(T, 2) if is_crossing4(G, [x for x in T if x not in (u, v)])]
    if not edges: return []
    deg = {}
    for e in edges:
        for x in e: deg[x] = deg.get(x, 0) + 1
    assert all(v == 2 for v in deg.values()), ('not 2-regular', T, edges)
    order = [edges[0]]; cur = edges[0][1]; used = {edges[0]}
    while len(order) < len(edges):
        e = next(e for e in edges if e not in used and cur in e); used.add(e); order.append(e)
        cur = e[0] if e[1] == cur else e[1]
    assert cur == edges[0][0], ('not one cycle', T, edges)
    return [frozenset(x for x in T if x not in e) for e in order]

def parity_lp(G):
    """Phi_P = max sum_H iota eta_H, eta in [-1,1] on every facet of a parity-face cycle, and for every face cycle e_0..e_{m-1}
    and i<j<l<n: |eta_i - eta_j + eta_l - eta_n| <= 2.  H = crossing pairs S_ij.  Returns dict with the float LP value, an exact
    feasible eta (rounded primal) and its exact objective (a lower bound), and an exact dual bound b.y + |c - A^T y|_1 (an upper
    bound valid for every y >= 0)."""
    N = len(G); k = (N - 2) // 2
    P = crossing_pairs(G); H = {frozenset((i - 1, i, j - 1, j)): io for (i, j), _, io in P}
    var = {}; rows = []
    for f in windows(k) + blocks(k):
        cyc = face_cycle(G, T_of(*f))
        ix = [var.setdefault(Q, len(var)) for Q in cyc]
        for sub in itertools.combinations(range(len(ix)), 4):
            rows.append(tuple((ix[q], (-1) ** p) for p, q in enumerate(sub)))
    missing = [Q for Q in H if Q not in var]
    assert not missing, 'an H-facet lies on no parity face cycle'
    n = len(var); c = np.zeros(n)
    for Q, io in H.items(): c[var[Q]] = io
    rr, cc, vv = [], [], []
    for r, row in enumerate(rows):
        for j, s in row: rr += [2 * r, 2 * r + 1]; cc += [j, j]; vv += [s, -s]
    A = coo_matrix((vv, (rr, cc)), shape=(2 * len(rows), n)).tocsr()
    res = linprog(-c, A_ub=A, b_ub=2 * np.ones(2 * len(rows)), bounds=[(-1, 1)] * n, method='highs')
    assert res.status == 0
    eta = [Fr(float(x)).limit_denominator(60) for x in res.x]
    feas = all(-1 <= e <= 1 for e in eta) and all(abs(sum(s * eta[j] for j, s in row)) <= 2 for row in rows)
    lower = sum(io * eta[var[Q]] for Q, io in H.items())
    # exact dual: y >= 0 on the 2*len(rows) relation rows (marginals of A_ub), any rational y gives an upper bound
    y = [Fr(float(max(0.0, -x))).limit_denominator(60) for x in res.ineqlin.marginals]
    cfr = [Fr(int(v)) for v in c]; ATy = [Fr(0)] * n
    for r, row in enumerate(rows):
        yp, ym = y[2 * r], y[2 * r + 1]
        if yp or ym:
            for j, s in row: ATy[j] += s * (yp - ym)
    upper = 2 * sum(y) + sum(abs(cfr[j] - ATy[j]) for j in range(n))
    return dict(k=k, lp_float=float(-res.fun), eta_feasible=feas, lower=lower, upper=upper, nvar=n, nrows=len(rows), nH=len(H),
                U=len(P))

# ------------------------------------------------------------------------------------------------ oracle game (reviewed DP)
_OR = None
def oracle():
    global _OR
    if _OR is None:
        sys.path.insert(0, os.path.join(ROOT, 'oracle'))
        import rlib10 as RL, item3_game_vs_lp as I
        bt, wt = I.load_tables(os.path.join(ROOT, 'oracle'))
        _OR = (RL, I, bt, wt)
    return _OR

def abstract_oracle(t, N):
    RL, I, bt, wt = oracle()
    chi = RL.Chi(N, dict(t)); Gd = I.build(chi); Gd['chi'] = chi
    return I.abstract(Gd), Gd

def game_oracle(t, N):
    RL, I, bt, wt = oracle(); k = (N - 2) // 2
    A, Gd = abstract_oracle(t, N)
    return int(I.game_dp(A, k, bt, wt)), A

def U0_oracle(A, k):
    """game cost with every shared facet unpriced (tau = 0), minimised over the singleton bits mu_2..mu_{k-1} (brute force)"""
    RL, I, bt, wt = oracle(); best = None
    for bits in itertools.product((0, 1), repeat=max(0, k - 2)):
        lab = {('mu', s): b for s, b in zip(range(2, k), bits)}
        v = sum(I.face_cost(fa, lab, bt, wt, k) for fa in A.values())
        best = v if best is None else min(best, v)
    return int(best)

def reverse_path(G):  return list(reversed(G))
def mirror_path(G):   return [(-g[0], g[1], g[2]) for g in G]

def logger(fn):
    os.makedirs(os.path.dirname(fn) or '.', exist_ok=True); L = open(fn, 'w')
    def log(*a):
        s = ' '.join(str(x) for x in a); print(s, flush=True); L.write(s + '\n'); L.flush()
    return log
