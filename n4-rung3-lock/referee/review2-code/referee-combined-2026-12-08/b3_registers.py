# Referee B3 (P294): the window law and the two-register condition, pure combinatorics. The equivalence is PROVED in the report;
# this script is only a mechanical cross-check of the proof's statements.
#  (a) exhaustive: all words of length <= Lmax over letters -j..j (j = 2, 3) and over a wider integer alphabet: law(w) == registers(w),
#      with initial values O = E = -infinity (no window ends before the first letter), and also with the clipped form E >= 0.
#  (b) the explicit words u_r = j j (1 j)^r j: every proper window legal, the whole word above L_j by exactly j-1 (j = 2..8, r = 1..10);
#  (c) W_m (all windows of length <= m legal) first exceeds the law at length m+2 (m odd) / m+1 (m even), by exactly j-1
#      (exhaustive DP over all integer letters in -j..j, j = 2..4, m = 1..7).
import itertools
NEG = float('-inf')
def L(j, k): return j * ((k + 2) // 2) + (k - 1) // 2
def law(w, j): return all(sum(w[a:b]) <= L(j, b - a) for a in range(len(w)) for b in range(a + 1, len(w) + 1))
def reg(w, j):
    O = E = NEG
    for g in w:
        O, E = max(0, E) + 2 * g - (j + 1), O + 2 * g - (j + 1)
        if O > j - 1 or E > 2 * (j - 1): return False
    return True
def reg_clipped(w, j):                      # the P295 form: E includes the empty window
    O, E = NEG, 0
    for g in w:
        O, E = E + 2 * g - (j + 1), max(0, O + 2 * g - (j + 1))
        if O > j - 1 or E > 2 * (j - 1): return False
    return True
n = bad = 0
for j, alphabet, Lmax in ((2, range(-2, 3), 9), (3, range(-3, 4), 7), (2, range(-4, 6), 6), (3, range(-1, 7), 6), (5, (-7, 0, 1, 2, 4, 5, 6), 7)):
    for ln in range(1, Lmax + 1):
        for w in itertools.product(alphabet, repeat=ln):
            n += 1; a = law(w, j); bad += (a != reg(w, j)) + (a != reg_clipped(w, j))
print(f"(a) words checked exhaustively: {n}; mismatches law vs registers (either form): {bad}")
ok = True
for j in range(2, 9):
    for r in range(1, 11):
        u = [j, j] + [1, j] * r + [j]; k = len(u)
        proper = all(sum(u[a:b]) <= L(j, b - a) for a in range(k) for b in range(a + 1, k + 1) if b - a < k)
        ok &= proper and (sum(u) - L(j, k) == j - 1) and k == 2 * r + 3
print("(b) u_r = j j (1 j)^r j: all proper windows legal and whole word = L_j(2r+3) + (j-1), for j = 2..8, r = 1..10:", ok)
for j in (2, 3, 4):
    out = []
    for m in range(1, 8):
        # max sum of a k-window among words all of whose windows of length <= m are legal: DP over the last m-1 letters
        rng = range(-j, j + 1)
        def legal_tail(w): return all(sum(w[-ln:]) <= L(j, ln) for ln in range(1, min(m, len(w)) + 1))
        best = {(): 0}; first = None
        for k in range(1, m + 4):
            nb = {}
            for s, v in best.items():
                for g in rng:
                    t = s + (g,)
                    if legal_tail(t):
                        key = t[-(m - 1):] if m > 1 else ()
                        if nb.get(key, -10**9) < v + g: nb[key] = v + g
            best = nb; mx = max(best.values())
            if mx != L(j, k) and first is None: first = (k, mx - L(j, k))
        out.append((m, first))
    print(f"(c) j={j}: (m, (first k with max > L_j(k), excess)): {out}")
