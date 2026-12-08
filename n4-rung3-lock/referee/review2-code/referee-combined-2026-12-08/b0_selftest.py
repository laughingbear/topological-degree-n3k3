# Referee self-tests of ref_enc.py (no package code involved).
# 1. GP clauses hold for real determinant signs (random 4-vectors), and reject random sign vectors mostly.
# 2. Number of 6-point chirotopes satisfying the 3-term GP relations: brute force over 2^15 sign vectors with a separate
#    numpy evaluation of X - Y + Z "not all equal"; expected 3840 (Addendum 21).
# 3. eps = +1 on staircase cells: exact integer determinants on the moment curve.
# 4. Sink encoding exact for ">=": for random sign patterns of one column, SAT max gain under unit clauses = direct gain.
import itertools, random, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, perm_sign, sys_allgp
from fractions import Fraction

random.seed(7); rng = np.random.default_rng(7)

# 1
V = 9; e = Enc(); sys_allgp(e, V); bad = 0
for trial in range(20):
    C = rng.standard_normal((V, 4))
    val = {S: (1 if np.linalg.det(C[list(S)]) > 0 else -1) for S in itertools.combinations(range(V), 4)}
    m = {e.var[S]: val[S] for S in e.var}
    bad += sum(1 for cl in e.cl if not any((m[abs(l)] > 0) == (l > 0) for l in cl))
print(f"1. real determinant signs, V={V}, 20 maps, {len(e.cl)} GP clauses ({e.nrel} relations): violated clauses = {bad}")
viol = 0
for trial in range(20):
    m = {v: random.choice((1, -1)) for v in e.var.values()}
    viol += any(not any((m[abs(l)] > 0) == (l > 0) for l in cl) for cl in e.cl)
print(f"   random sign vectors violating some clause: {viol}/20")

# 2  brute force, own evaluation
pts = (0, 1, 2, 3, 4, 5); S4 = list(itertools.combinations(pts, 4)); idx = {S: i for i, S in enumerate(S4)}
bits = ((np.arange(2 ** 15)[:, None] >> np.arange(15)) & 1) * 2 - 1          # all sign vectors
ok = np.ones(2 ** 15, bool)
def col(t): return bits[:, idx[tuple(sorted(t))]] * perm_sign(t)
for s in itertools.combinations(pts, 2):
    a, b, c, d = [x for x in pts if x not in s]
    X = col(s + (a, b)) * col(s + (c, d)); Y = -col(s + (a, c)) * col(s + (b, d)); Z = col(s + (a, d)) * col(s + (b, c))
    ok &= ~((X == Y) & (Y == Z))
print("2. six-point chirotopes (3-term GP), brute force:", int(ok.sum()), "(expected 3840)")
e = Enc(); e.gp6(pts)
cnt = 0
from pysat.solvers import Cadical153
with Cadical153(bootstrap_with=e.cl) as so:
    vs = sorted(e.var.values())
    while so.solve():
        m = so.get_model(); cnt += 1; so.add_clause([-m[v - 1] for v in vs])
print("   same count from the encoder's clauses by SAT enumeration:", cnt)

# 3  exact eps on the moment curve: orientation of facet G (sorted) = sign det[hom v; hom G] must be the same for all v not in G
def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); d = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return 0
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n): M[r][c] -= f * M[i][c]
    return d
for V in (12, 17):
    hom = lambda t: [1, t, t * t, t ** 3, t ** 4]
    ref = None; bad = 0; ncell = 0
    for (i, c) in [(0, 2)] + [(i, c) for i in range(1, V) for c in range(i + 2, V - 1)]:
        G = (i, i + 1, c, c + 1); sg = {1 if det([hom(v)] + [hom(g) for g in G]) > 0 else -1 for v in range(V) if v not in G}
        assert len(sg) == 1
        if ref is None: ref = sg.pop(); continue          # (0,1,2,3) normalises
        ncell += 1; bad += (sg.pop() != ref)
    print(f"3. V={V}: staircase cells with orientation different from (0,1,2,3): {bad} of {ncell}")

# 4  exactness of the one-directional sink encoding
R = 6; c = 9; mism = 0; trials = 400
for trial in range(trials):
    e = Enc(); L = e.column(R, c)
    assign = {v: random.choice((1, -1)) for v in e.var.values()}
    e2cl = list(e.cl) + [[v * s] for v, s in assign.items()]
    # direct gain
    def val(t): return assign[e.var[tuple(sorted(t))]] * perm_sign(t)
    w = 0
    for i in range(1, R + 1):
        G = (i, i + 1, c, c + 1); g = val(G)
        if all(val(G[:k] + (0,) + G[k + 1:]) == -g for k in range(4)): w += g
    from pysat.card import CardEnc, EncType
    for g in (w, w + 1):
        enc = CardEnc.atleast(lits=L, bound=g + R, top_id=e.nv, encoding=EncType.totalizer) if 0 < g + R <= len(L) else None
        with Cadical153(bootstrap_with=e2cl + (enc.clauses if enc else [])) as so: r = so.solve()
        mism += (r != (g == w))
print(f"4. sink encoding, {trials} random columns (R=6): 'gain >= w' SAT and 'gain >= w+1' UNSAT mismatches = {mism}")
