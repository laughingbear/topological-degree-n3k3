
# rev.py -- referee's own encoder for the E2 cold review (2026-12-03). Written from the conventions in refenc.py's header and the
# facet definition of a slot; shares no code with tchain.py / abschain.py / refenc.py.
import itertools
NEG = None
def psign(T):
    T = list(T); s = 1
    for i in range(len(T)):
        for k in range(len(T) - 1 - i):
            if T[k] > T[k+1]: T[k], T[k+1] = T[k+1], T[k]; s = -s
    return s
def twist(u, t): return () if u == 0 else ((0,) if u == 1 else (0, 1))
def fanslots(V, u): return [(u + i) % V for i in range(2, V - 2)]
def facet_slot_tuples(V, u, j):
    """facet tuple of edges (u-1,u), (j,j+1): smaller starting label first; then u+1 substituted for each entry other than u"""
    a, c = (u - 1) % V, j % V
    lo, hi = (a, c) if a < c else (c, a)
    g = (lo, (lo + 1) % V, hi, (hi + 1) % V)
    subs = [tuple((u + 1) % V if k == pos else g[k] for k in range(4)) for pos in range(4) if g[pos] != u % V]
    return g, subs
class Mdl:
    def __init__(s, V, t): s.V, s.t = V, t; s.U = {0, 1, t}; s.vid = {}; s.n = 0; s.cl = []; s.sl = {}; s.r5 = set(); s.g6 = set()
    def new(s): s.n += 1; return s.n
    def var(s, S):
        S = tuple(sorted(S)); assert len(set(S)) == 4
        if S not in s.vid: s.vid[S] = s.new()
        return s.vid[S]
    def br(s, T, N=()): return psign(T) * (-1 if len(set(T) & set(N)) % 2 else 1) * s.var(T)
    def addR(s, Q):
        L = [(-1 if i % 2 else 1) * s.br(Q[:i] + Q[i+1:]) for i in range(5)]; s.cl += [L, [-x for x in L]]
    def addGP(s, six, pair):
        p = tuple(sorted(pair)); a, b, c, d = [x for x in six if x not in p]
        B = lambda x, y: s.br(p + (x, y))
        terms = [(B(a, b), B(c, d), 1), (B(a, c), B(b, d), -1), (B(a, d), B(b, c), 1)]      # P1 - P2 + P3 = 0
        lits = [x for (x, y, _) in terms] + [y for (x, y, _) in terms]
        for vals in itertools.product((1, -1), repeat=6):
            sg = [vals[i] * vals[i + 3] * terms[i][2] for i in range(3)]
            if sg[0] == sg[1] == sg[2]: s.cl.append([-v * l for v, l in zip(vals, lits)])
    def relations(s, P):
        P = tuple(sorted(set(P)))
        for Q in itertools.combinations(P, 5):
            if Q not in s.r5 and set(Q) & s.U: s.r5.add(Q); s.addR(Q)
        for six in itertools.combinations(P, 6):
            if six in s.g6: continue
            s.g6.add(six)
            for pr in itertools.combinations(six, 2):
                if set(pr) & s.U: s.addGP(six, pr)
    def slot(s, u, j):
        key = (u, j % s.V)
        if key in s.sl: return s.sl[key]
        N = twist(u, s.t); g, subs = facet_slot_tuples(s.V, u, j); lg = s.br(g, N); S = [s.br(T, N) for T in subs]
        p, m = s.new(), s.new()
        s.cl += [[-p, lg]] + [[-p, -x] for x in S] + [[p, -lg] + S]
        s.cl += [[-m, -lg]] + [[-m, x] for x in S] + [[m, lg] + [-x for x in S]]
        s.sl[key] = (p, m); return p, m
    def row(s, u, i): V = s.V; return s.br(((u - 1) % V, u % V, (u + 1) % V, i % V), twist(u, s.t))
    def k(s, j): return (j - s.t - 2) % s.V
    def typ(s, j): return 'D' if s.k(j) % 2 == 0 else 'A'
    def trow(s, i):
        k = s.k(i); assert k <= s.V - 4, (i, k)
        s.cl.append([s.row(s.t, i) if k % 2 == 0 else -s.row(s.t, i)])
    def tstep(s, j):
        k = s.k(j); assert k <= s.V - 5, (j, k)
        p, m = s.slot(s.t, j); s.trow(j); s.trow(j + 1); s.cl.append([p] if k % 2 == 0 else [-m])
def F7(V, t): return {V - 1, 0, 1, 2, t - 1, t, t + 1}
def local(V, t, free, own):
    """F7 + free points (0, 1 or 2 consecutive); kept relations inside; Lemma T on t's three slots in F7, rows at free points, step condition on own edges"""
    m = Mdl(V, t); F = F7(V, t); assert len(F) == 7 and not (set(free) & F)
    m.relations(F); m.relations(F | set(free))
    for j in (V - 1, 0, 1): m.tstep(j)
    for p in free: m.trow(p)
    for e in own:
        if e % V in fanslots(V, t): m.tstep(e)
    return m
LAB = lambda V, t: {'ym': V - 1, 'y': 0, 'x': 1, 'xp': 2, 'tm': t - 1, 't': t, 'tp': t + 1}
