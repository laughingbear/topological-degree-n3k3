# Solver-free check of the saved attainment witnesses (witness_allgp_<word>.json): every three-term GP relation on EVERY 6-subset of
# the point set holds, and the column gains equal the word. Needs only Python 3 (no SAT solver, no package code).
import json, itertools, sys, glob
def sgn(t): return 1 if sum(1 for i in range(4) for j in range(i + 1, 4) if t[i] > t[j]) % 2 == 0 else -1
for fn in sorted(sys.argv[1:] or glob.glob("witness_allgp_*.json")):
    d = json.load(open(fn)); pts = d["points"]; m = {tuple(map(int, k.split(','))): v for k, v in d["chi_sorted_4sets"].items()}
    chi = lambda t: sgn(t) * m[tuple(sorted(t))]
    bad = sum(1 for S in itertools.combinations(pts, 6) for s, t in itertools.combinations(S, 2)
              for a, b, c, e in [[p for p in S if p not in (s, t)]]
              if chi((s, t, a, b)) * chi((s, t, c, e)) == -chi((s, t, a, c)) * chi((s, t, b, e)) == chi((s, t, a, e)) * chi((s, t, b, c)))
    C = [p for p in pts if p >= 8]; gains = []
    for i in range(len(C) - 1):
        g = 0
        for r in range(1, 7):
            cell = (r, r + 1, C[i], C[i + 1]); v = chi(cell); reps = [chi(tuple(0 if j == k else cell[j] for j in range(4))) for k in range(4)]
            if all(x == -v for x in reps): g += v
        gains.append(g)
    print(f"{fn}: word {d['word']}, GP violations {bad}, gains {gains}, total {sum(gains)}, OK {bad == 0 and ''.join(map(str, gains)) == d['word']}")
