"""Referee batch 14 -- own library.  No project code imported.  Only the two reviewed tables (json) are read.

Definitions used (CLAIMS section 0 and the reviewed batch-10 conventions):
  path P = (g_0..g_{N-1}), N = 2k+2;  chi(a,b,c) = sign det(g_a, g_b, g_c).
  S_ij = {i-1, i, j-1, j};  a 4-set {a<b<c<d} is crossing iff (det bcd, -det acd, det abd, -det abc) has one sign.
  faces:  W(s) = labels 2s-2..2s+3 (s = 1..k-1);  B(s,t) = {2s-2,2s-1,2s,2t-1,2t,2t+1} (1 <= s, s+2 <= t <= k).
  a facet of a face = a 4-subset Q of its labels that is crossing (= complement of an edge of the face cycle).
  ports (by label SET, not by position):  X(s,t) = {2s, 2t-1, 2t, 2t+1},  Y(s,t) = {2s-2, 2s-1, 2s, 2t+1}
     block B(s,t):  Xlo = X(s,t), Xup = X(s-1,t), Ylo = Y(s,t), Yup = Y(s,t-1)
     window W(s):   Xup = X(s-1,s+1), Ylo = Y(s,s+1)
  H-facets of a block: ab = S(2s-1,2t), ab1 = S(2s-1,2t+1), a1b = S(2s,2t), a1b1 = S(2s,2t+1); c = number on the cycle.
  H-facets of a window: a3 = S(2s-1,2s+2), a4 = S(2s-1,2s+3), b3 = S(2s,2s+2), b4 = S(2s,2s+3), Sl = S(2s-1,2s+1) (singleton s),
     Su = S(2s+1,2s+3) (singleton s+1).
  a port is priceable iff its facet lies on the cycles of two faces ('shared').  labels: shared facets (0/1) and mu_s, s = 2..k-1.
  window weights: sl = 1 if s == 1 else mu_s;  su = 1 if s == k-1 else 1 - mu_{s+1}.
  cost: block BT[(c, ports on cycle, priced)], window WT[(tile, sing, ports, priced, sl, su)];  game = min over labels of the sum.
Exactness: coordinates are read as the exact binary rationals of the stored floats; determinants in Python integers.
"""
import itertools, json, os, collections
from fractions import Fraction as Fr
import numpy as np

# ----------------------------------------------------------------------------------------------- tables
def load_tables(bfile, wfile):
    bt = {}; wt = {}
    for k, v in json.load(open(bfile)):
        bt[(int(k[0]), frozenset(k[1]), frozenset(k[2]))] = int(Fr(v))
    for k, v in json.load(open(wfile)):
        wt[(frozenset(k[0]), frozenset(k[1]), frozenset(k[2]), frozenset(k[3]), int(k[4]), int(k[5]))] = int(Fr(v))
    return bt, wt

# ----------------------------------------------------------------------------------------------- signs
def _int_vec(v):
    fs = [exact(x) for x in v]
    den = 1
    for f in fs:
        den = _lcm(den, f.denominator)
    return [int(f * den) for f in fs]

def exact(x):
    """stored coordinate -> exact rational: a decimal string is read as that decimal, a float as its exact binary value"""
    if isinstance(x, Fr): return x
    if isinstance(x, str): return Fr(x)
    return Fr(float(x))

def _lcm(a, b):
    from math import gcd
    return a * b // gcd(a, b)

def chi_from_coords(g):
    """full antisymmetric int8 array chi[a,b,c]; None if some det is 0.  Positive rescaling of a vector keeps all signs."""
    G = [_int_vec(v) for v in g]; N = len(G)
    C = np.zeros((N, N, N), dtype=np.int8)
    for a, b, c in itertools.combinations(range(N), 3):
        A, B, D = G[a], G[b], G[c]
        d = A[0] * (B[1] * D[2] - B[2] * D[1]) - A[1] * (B[0] * D[2] - B[2] * D[0]) + A[2] * (B[0] * D[1] - B[1] * D[0])
        if d == 0:
            return None
        s = 1 if d > 0 else -1
        for (x, y, z), p in (((a, b, c), 1), ((b, c, a), 1), ((c, a, b), 1), ((b, a, c), -1), ((a, c, b), -1), ((c, b, a), -1)):
            C[x, y, z] = s * p
    return C

def chi_from_vec(vec, N):
    """sign vector on sorted triples in itertools.combinations order -> full array"""
    C = np.zeros((N, N, N), dtype=np.int8)
    for s, (a, b, c) in zip(vec, itertools.combinations(range(N), 3)):
        s = int(s)
        for (x, y, z), p in (((a, b, c), 1), ((b, c, a), 1), ((c, a, b), 1), ((b, a, c), -1), ((a, c, b), -1), ((c, b, a), -1)):
            C[x, y, z] = s * p
    return C

def vec_of(C):
    N = C.shape[0]
    return np.array([C[a, b, c] for a, b, c in itertools.combinations(range(N), 3)], dtype=np.int8)

def reverse_chi(C, eps):
    """sign array of P^rev = (eps g_{N-1}, ..., eps g_0): det(eps g_{s a}, eps g_{s b}, eps g_{s c}) = eps * det(g_{s a}, g_{s b}, g_{s c})"""
    N = C.shape[0]; s = np.arange(N - 1, -1, -1)
    return (eps * C[np.ix_(s, s, s)]).astype(np.int8)

def crossing(C, Q):
    a, b, c, d = sorted(Q)
    s = (C[b, c, d], -C[a, c, d], C[a, b, d], -C[a, b, c])
    return s[0] == s[1] == s[2] == s[3]

# ----------------------------------------------------------------------------------------------- faces
def Sset(i, j): return frozenset((i - 1, i, j - 1, j))
def Xset(s, t): return frozenset((2 * s, 2 * t - 1, 2 * t, 2 * t + 1))
def Yset(s, t): return frozenset((2 * s - 2, 2 * s - 1, 2 * s, 2 * t + 1))

def face_list(k):
    F = [('W', s) for s in range(1, k)]
    F += [('B', (s, t)) for s in range(1, k + 1) for t in range(s + 2, k + 1)]
    return F

def face_labels(f):
    kind, x = f
    if kind == 'W':
        s = x; return tuple(range(2 * s - 2, 2 * s + 4))
    s, t = x; return (2 * s - 2, 2 * s - 1, 2 * s, 2 * t - 1, 2 * t, 2 * t + 1)

def face_named_sets(f):
    """name -> 4-set for the H-facets and ports of face f (by the set definitions in the module doc)"""
    kind, x = f
    if kind == 'B':
        s, t = x
        H = {'ab': Sset(2 * s - 1, 2 * t), 'ab1': Sset(2 * s - 1, 2 * t + 1), 'a1b': Sset(2 * s, 2 * t), 'a1b1': Sset(2 * s, 2 * t + 1)}
        P = {'Xlo': Xset(s, t), 'Xup': Xset(s - 1, t), 'Ylo': Yset(s, t), 'Yup': Yset(s, t - 1)}
    else:
        s = x
        H = {'a3': Sset(2 * s - 1, 2 * s + 2), 'a4': Sset(2 * s - 1, 2 * s + 3), 'b3': Sset(2 * s, 2 * s + 2),
             'b4': Sset(2 * s, 2 * s + 3), 'Sl': Sset(2 * s - 1, 2 * s + 1), 'Su': Sset(2 * s + 1, 2 * s + 3)}
        P = {'Xup': Xset(s - 1, s + 1), 'Ylo': Yset(s, s + 1)}
    return H, P

class State:
    """faces, cycles, keys, shared facets and label variables of one sign array C (k from N)"""
    def __init__(self, C):
        self.C = C; N = C.shape[0]; self.N = N; k = (N - 2) // 2; assert N == 2 * k + 2; self.k = k
        self.faces = face_list(k)
        self.cyc = {}; self.H = {}; self.ports = {}
        owners = collections.defaultdict(list)
        for f in self.faces:
            T = face_labels(f)
            facets = [frozenset(T) - {T[p], T[q]} for p, q in itertools.combinations(range(6), 2)]
            facets = [Q for Q in facets if crossing(C, Q)]
            Hn, Pn = face_named_sets(f)
            inv = {}
            for nm, Q in list(Hn.items()) + list(Pn.items()):
                assert Q <= frozenset(T)
                inv[Q] = nm
            for Q in facets:
                owners[Q].append(f)          # facets of no named type ('other') are kept: they carry no label and no key part
            self.cyc[f] = facets
            self.H[f] = frozenset(inv[Q] for Q in facets if Q in inv and inv[Q] in Hn)
            self.ports[f] = {inv[Q]: Q for Q in facets if Q in inv and inv[Q] in Pn}
        self.owners = owners
        self.shared = {Q for Q, fs in owners.items() if len(fs) == 2}
        assert all(len(fs) <= 2 for fs in owners.values())
        # variables
        self.vars = sorted((Q for Q in self.shared if any(Q in self.ports[f].values() for f in owners[Q])), key=sorted)
        self.vars = [('P', Q) for Q in self.vars] + [('mu', s) for s in range(2, k)]
        self.vix = {v: i for i, v in enumerate(self.vars)}
        # sanity: every shared facet is a port of both faces, or a singleton shared by two windows
        self.odd_shared = []
        for Q in self.shared:
            f1, f2 = owners[Q]
            is_port = [Q in self.ports[f].values() for f in (f1, f2)]
            if not (all(is_port) or (not any(is_port) and f1[0] == 'W' and f2[0] == 'W')):
                self.odd_shared.append((Q, f1, f2))

    def is_shared(self, Q): return Q in self.shared

    def key(self, f, priced, sl=None, su=None):
        """table key of face f for the set 'priced' of port names (must be shared ports on the cycle)"""
        if f[0] == 'B':
            return (len(self.H[f]), frozenset(self.ports[f]), frozenset(priced))
        tile = frozenset(x for x in self.H[f] if x[0] in 'ab'); sing = frozenset(x for x in self.H[f] if x[0] == 'S')
        return (tile, sing, frozenset(self.ports[f]), frozenset(priced), sl, su)

    def factor(self, f, bt, wt, fixed=None, force=None, slfix=None, want_odd=False):
        """(list of variable indices, cost array) for face f.  fixed: var -> 0/1 clamps.  force: set of (f, portname) priced
        regardless of sharing (used for Lemma 2+).  slfix: dict s -> forced sl value for window s."""
        fixed = fixed or {}; force = force or set()
        k = self.k
        pv = []   # (name, var or None-with-forced-value)
        for nm, Q in self.ports[f].items():
            if (f, nm) in force:
                pv.append((nm, ('const', 1)))
            elif Q in self.shared:
                v = ('P', Q)
                pv.append((nm, ('const', fixed[v]) if v in fixed else ('var', self.vix[v])))
        extra = []
        if f[0] == 'W':
            s = f[1]
            if slfix and s in slfix: slv = ('const', slfix[s])
            elif s == 1: slv = ('const', 1)
            else:
                v = ('mu', s); slv = ('const', fixed[v]) if v in fixed else ('var', self.vix[v])
            if s == k - 1: suv = ('const', 0)        # stores mu_{s+1}-like value; su = 1 - this
            else:
                v = ('mu', s + 1); suv = ('const', fixed[v]) if v in fixed else ('var', self.vix[v])
        vset = {x[1] for _, x in pv if x[0] == 'var'}
        if f[0] == 'W':
            for x in (slv, suv):
                if x[0] == 'var': vset.add(x[1])
        vlist = sorted(vset)
        arr = np.zeros((2,) * len(vlist), dtype=np.int64)
        odd = np.zeros((2,) * len(vlist), dtype=np.int64) if want_odd else None
        for bits in itertools.product((0, 1), repeat=len(vlist)):
            val = dict(zip(vlist, bits))
            get = lambda x: x[1] if x[0] == 'const' else val[x[1]]
            pr = frozenset(nm for nm, x in pv if get(x))
            if f[0] == 'B':
                c = bt[self.key(f, pr)]
                if odd is not None:
                    odd[bits] = (c - bt[self.key(f, frozenset())] - len(pr)) % 2
            else:
                sl_, su_ = get(slv), 1 - get(suv)
                c = wt[self.key(f, pr, sl_, su_)]
                if odd is not None:
                    tile, sing = self.key(f, pr)[:2]
                    odd[bits] = (c - wt[self.key(f, frozenset(), 0, 0)] - len(pr) - ('Sl' not in sing) * sl_ - ('Su' not in sing) * su_) % 2
            arr[bits] = c
        if want_odd:
            return vlist, arr, odd
        return vlist, arr

def minplus_eliminate(factors, order_vars_last_use):
    """factors: list of (vars, array) in processing order.  Returns the exact minimum of the sum."""
    last = {}
    for i, (vs, _) in enumerate(factors):
        for v in vs: last[v] = i
    cur_vars = []; cur = np.zeros((), dtype=np.int64)
    for i, (vs, arr) in enumerate(factors):
        new = cur_vars + [v for v in vs if v not in cur_vars]
        A = cur.reshape(cur.shape + (1,) * (len(new) - len(cur_vars)))
        # place arr on the axes of 'new'
        perm_axes = [new.index(v) for v in vs]
        shape = [1] * len(new)
        for ax in perm_axes: shape[ax] = 2
        order = np.argsort(perm_axes)
        B = np.transpose(arr, order) if len(vs) > 1 else arr
        B = B.reshape(shape)
        cur = A + B; cur_vars = new
        drop = [j for j, v in enumerate(cur_vars) if last[v] == i]
        if drop:
            cur = cur.min(axis=tuple(drop))
            cur_vars = [v for j, v in enumerate(cur_vars) if j not in drop]
    assert not cur_vars
    return int(cur)

def game(S, bt, wt, fixed=None, faces=None, force=None, slfix=None, order='row'):
    faces = faces if faces is not None else S.faces
    if order == 'row':
        key = lambda f: (f[1], 0) if f[0] == 'W' else (f[1][0], f[1][1])
    else:   # column-major: process by t descending is irrelevant for correctness; used as an independent order
        key = lambda f: ((f[1] + 1, 0) if f[0] == 'W' else (f[1][1], -f[1][0]))
    fs = sorted(faces, key=key)
    facs = [S.factor(f, bt, wt, fixed, force, slfix) for f in fs]
    return minplus_eliminate(facs, None)

def U0(S, bt, wt):
    fixed = {v: 0 for v in S.vars if v[0] == 'P'}
    return game(S, bt, wt, fixed)

def brute_game(S, bt, wt):
    best = None
    for bits in itertools.product((0, 1), repeat=len(S.vars)):
        fx = dict(zip(S.vars, bits))
        v = sum(int(S.factor(f, bt, wt, fx)[1]) for f in S.faces)
        best = v if best is None else min(best, v)
    return best
