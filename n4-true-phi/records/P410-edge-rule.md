# P410 — the integer edge rule certifies Φ ≤ k² on every test path, including the k = 8, 9, 10 game paths, with margin 3 to 29 (2026-12-12, 11:21–12:59 PT, Opus 5.5)

**Status: UNREVIEWED; FINAL.** Prereg `math-lab/g1arch/prereg11.txt`: P410 at 11:21, a note at 11:33 (bug fix), interim and addendum at 11:50, FINAL RESULT at 12:59.
- Code and logs: `math-lab/p410/p410_final_code_logs.tar.xz` (SHA256 a990fb6d…c9ff), extracted under `math-lab/p410/final/`. The interim archive `p410_interim.tar.xz` is superseded.
- Final summary: `p410/sum410_final.py` → `p410/out/sum410_final.log`.
- Context: the P406–P409 and P411 records.

## The relaxation
Addendum 29 (D4), in planar terms (own code):
- A 4-set S of labels is **positive** if its four vectors have a strictly positive dependence. These are the facets of the Gale polytope; the crossing pairs are the positive 4-sets of domino form {i−1, i, j−1, j}.
- A 6-set T is a **codimension-2 face** iff it contains a positive 4-set. Its positive 4-subsets then form one cycle (the edges T ∖ S on T's labels).
- **Edge rule:** a pattern η ∈ {±1} on all positive 4-sets changes sign at most twice around every such cycle. Every realisable pattern (η_S = sign α_S·h) obeys it.
- **Φ_edge** = max over η obeying the rule of Σ over crossing pairs of ι·η. Computed as a MILP (HiGHS, gap 0). **Not an exact certificate.**
- So Φ_true ≤ Φ_edge ≤ Φ_face (LP) ≤ Φ_P.

## Results (`p410/out/sum410_final.log`)
**Controls:**
- c1: on every path, 200 random generic heights give patterns that obey the rule on every cycle (0 violations). So the cycle construction is right.
- c2: Theorem C, k = 3–6: Φ_edge = 9, 16, 25, 36 = k² exactly.
- c3: 200 random k = 3 paths: max Φ_edge = 7 (Theorem 29.6 proves ≤ 9).

**Test paths.** The edge rule gives Φ ≤ k² on every one:

| paths | k | Φ_edge | Φ_P | Φ_true | k² |
|---|---|---|---|---|---|
| K6 (P398) | 6 | **25** | 37 | 21 | 36 |
| P404 game-2 path | 7 | **33** | 51 | 29–41 | 49 |
| P408, all 61 with U > k² | 4 | max k² − 3 | | Φ_edge − Φ_true ∈ {0 (41), 2 (20)} | 16 |
| P408, all 69 with U > k² | 5 | max k² − 3 | | {0 (31), 2 (35), 4 (3)} | 25 |
| P408, all 25 with U > k² (incl. #35 = 28, #39 = 23) | 6 | max k² − 7 | | {0 (7), 2 (10), 4 (6), 6 (2)} | 36 |
| P404 game-2 path | 8 | **16 ≤ Φ_edge ≤ 44** (dual bound, 3,600 s) | | | 64 |
| P404 game-3 path | 9 | **12 ≤ Φ_edge ≤ 56** (dual bound) | | | 81 |
| s911 (P401) | 10 | **1 ≤ Φ_edge ≤ 71** (dual bound) | 103 | | 100 |

**The big paths** were not solved to optimality in 3,600 s each; s911 alone has 1,163 positive 4-sets and 28,919 cycles of length ≥ 4. But the solver's proven upper bounds are already 20, 25 and 29 below k². So Φ_true ≤ k² − 20, k² − 25 and k² − 29 on these paths, which are exactly the paths where Φ_P overshoots by the most.

## Reading
- **The edge rule removes almost all of the relaxation gap.** Φ_P overshoots k² on these paths, while Φ_edge sits far below it and usually within 0–2 of Φ_true.
- So the true value's distance below k² comes from a **purely combinatorial, local-per-face condition**, maximised globally. Fable's P409 objection (no fixed local budget works) does not apply to it: the constraints are local, but the bound is a global optimum.
- If Φ_edge ≤ k² holds for every planar path, R1\* follows. So does the exact degree bound at odd V and the constant 1/8 (batch-15 reduction). And the statement no longer mentions heights: it is Addendum 29's §7 conjecture, restricted to Gale polytopes of planar paths.
- **The margin grows with k** on the game paths: 11, 16, ≥ 20, ≥ 25, ≥ 29 at k = 6–10. This is the opposite of Φ_P, which overshoots more as k grows.
- **Caveats:**
  - MILP optima and dual bounds are floating-point solver output, not exact rational certificates. The margins at k ≥ 8 are large, so tolerance cannot matter there, but an exact re-check would be a separate step.
  - The test set is the violating paths and designed samples, not an enumeration.
  - Φ_edge ≤ k² for every planar path is still a conjecture (target (E), Fable's P412).
