# Referee Part A checks with the referee's own encoder (ref_enc.py).
#  1. F6 words: controls of Theorem 22.1 at the sharp ranges (first column 8, V = 8 + len + 1) and at a later column.
#  2. Window maxima ("local gain law") of rung 3 in F6, next to F_R and to all GP.
#  3. Lemma 22.2: Phi(chi) = -chi o pi applied to explicit F6 / all-GP models: GP relations kept, gains reversed, anchors complemented;
#     and SAT(w) == SAT(reverse w) on a word list in F6 and under all GP.
#  4. The lock words against the window law L_3: which window of each word exceeds L_3.
# Run: python3 a_checks.py
import sys, os, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref_enc import Enc, perm_sign, sys_allgp, sys_FR, max_total, word_sat, Lj
SHAPES = [(0, 1, 2, 3), (0, 2, 3, 4), (0, 3, 4, 5), (0, 4, 5, 6), (0, 1, 3, 5), (0, 1, 5, 6)]
def sys_F6(e, cols):
    for c in cols:
        for A in SHAPES: e.gp6(A + (c, c + 1))
def W(s): return [None if ch == 'x' else int(ch) for ch in s]
def sat(system, word, J=8, V=None):
    e = Enc(); n = len(word)
    if system == "F6": sys_F6(e, range(J, J + n))
    elif system == "FR": sys_FR(e, 6, list(range(J, J + n)), "full")
    else: sys_allgp(e, V or J + n + 1)
    return word_sat(e, 6, J, W(word))

print("1. F6 controls (first column 8, V = 8 + len + 1; and first column 11)")
for w, exp in [("233", False), ("2323", False), ("23133", False), ("23223", False), ("231323", False), ("232223", False),
               ("2313223", False), ("2322133", False), ("231313223", False), ("33", True), ("23", True), ("323", True),
               ("2313", True), ("2322", True), ("231322", True), ("332", False), ("3232", False), ("33132", False), ("32232", False)]:
    r8, r11 = sat("F6", w, 8), sat("F6", w, 11)
    print(f"   {w:10s} F6: column 8 {'SAT' if r8 else 'UNSAT'}, column 11 {'SAT' if r11 else 'UNSAT'}   expected {'SAT' if exp else 'UNSAT'}: {'ok' if r8 == r11 == exp else 'MISMATCH'}")

print("2. rung-3 window maxima, k = 1..7 columns from column 8")
rows = {}
for name in ("F6", "FR"):
    out = []
    for k in range(1, 8):
        e = Enc(); cols = list(range(8, 8 + k))
        sys_F6(e, cols) if name == "F6" else sys_FR(e, 6, cols, "full")
        out.append(max_total(e, 6, cols)[0])
    rows[name] = out; print(f"   {name}: {out}")
out = []
for k in range(1, 6):
    e = Enc(); cols = list(range(8, 8 + k)); sys_allgp(e, 8 + k + 1); out.append(max_total(e, 6, cols)[0])
print(f"   all GP (V = 8 + k + 1), k = 1..5: {out};   L_3(k), k = 1..7: {[Lj(3, k) for k in range(1, 8)]}")

print("3. Lemma 22.2 on explicit models")
def phi_check(system, word, J=8):
    n = len(word); V = J + n + 1; e = Enc()
    if system == "F6": sys_F6(e, range(J, J + n))
    else: sys_allgp(e, V)
    gp_clauses = list(e.cl); nchi = dict(e.var)
    if not word_sat(e, 6, J, W(word)): return None
    r, m = e.solve()
    pi = lambda x: (2 * J + n - x) if J <= x <= J + n else x
    val = {S: (1 if m[v - 1] > 0 else -1) for S, v in e.var.items()}
    for S in itertools.combinations(range(V), 4): val.setdefault(S, random.choice((1, -1)))      # signs in no clause: free
    def chi(t): return val[tuple(sorted(t))] * perm_sign(t)
    phi = {S: -chi(tuple(pi(x) for x in S)) for S in val}
    def chi2(t): return phi[tuple(sorted(t))] * perm_sign(t)
    gp_ok = all(any((phi[S] > 0) == (l > 0) for l in cl for S in [inv[abs(l)]]) for inv in [{v: S for S, v in nchi.items()}] for cl in gp_clauses)
    def gain(f, c):
        w = 0
        for i in range(1, 7):
            G = (i, i + 1, c, c + 1); g = f(G)
            if all(f(G[:k] + (0,) + G[k + 1:]) == -g for k in range(4)): w += g
        return w
    g1 = [gain(chi, c) for c in range(J, J + n)]; g2 = [gain(chi2, c) for c in range(J, J + n)]
    anch = all(phi[A] == -val[A] for A in SHAPES)
    return gp_ok, g1, g2, g2 == g1[::-1], anch
random.seed(3)
for system in ("F6", "allGP"):
    for w in ("23", "2313", "232213", "3132", "313", "33113"):
        r = phi_check(system, w)
        if r is None: print(f"   {system} {w}: UNSAT, skipped"); continue
        print(f"   {system:5s} {w:7s}: Phi(model) satisfies the GP clauses: {r[0]}; gains {r[1]} -> {r[2]} reversed: {r[3]}; anchor signs complemented: {r[4]}")
words = ["233", "332", "2323", "3232", "23133", "33132", "23223", "32232", "2313", "3132", "323", "313", "232", "3223", "2332", "1332", "2331",
         "3113", "31213", "23033", "33032", "331133", "22322", "3322", "2233"]
for system in ("F6", "allGP"):
    bad = [w for w in words if sat(system, w) != sat(system, w[::-1])]
    print(f"   {system}: SAT(w) == SAT(reverse w) on {len(words)} words: mismatches {bad}")
print("   status under all GP (V = 8 + len + 1):", {w: ('SAT' if sat('allGP', w) else 'UNSAT') for w in ["323", "313", "232", "233", "2313", "2322", "23033", "33032", "331133", "33x32"]})

print("4. lock words against L_3 (arithmetic): shortest window whose letter sum exceeds L_3(length)")
def first_violation(w):
    best = None
    for a in range(len(w)):
        for b in range(a + 1, len(w) + 1):
            if sum(w[a:b]) > Lj(3, b - a) and (best is None or b - a < best[1] - best[0]): best = (a, b)
    return best
allviol = True; minlen = {}
for t in range(0, 7):
    for Bs in itertools.product(((1, 3), (2, 2)), repeat=t):
        mid = [x for B in Bs for x in B]
        for fam, w in (("23B^t3", [2, 3] + mid + [3]), ("23B^t23", [2, 3] + mid + [2, 3])):
            v = first_violation(w); allviol &= v is not None
            if v: minlen.setdefault((fam, t), set()).add(v[1] - v[0])
print("   every word of both families, t = 0..6, has a window above L_3:", allviol)
print("   lengths of the shortest violating window, by family and t:", {k: sorted(v) for k, v in sorted(minlen.items())})
