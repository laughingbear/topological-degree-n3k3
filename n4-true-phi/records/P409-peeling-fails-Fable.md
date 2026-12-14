# P409 — peeling inductions for R1\* all fail; exact failing configurations (2026-12-12, Fable 5.1) — UNREVIEWED

**Status: UNREVIEWED.** Nothing here is proved beyond the trivial lemmas stated as such. Prereg: `math-lab/g1arch/prereg11.txt`, P409 entries 11:28, 11:34, 11:39, 11:41 (correction), 11:44 PT. Code, logs and JSON: `math-lab/p409/` (archive `p409_code_logs.tar.xz`, sha256 `6c1c5995…e5296`). Exact values throughout come from the batch-15 referee library `lib15.py` (exact Φ_true by cutting planes + solver-free cut check + R⁴ recount), run on bears-pc (device shell, scipy 1.15.3 installed there for this run).

## 0. One paragraph

The brief asks for (J) or R1\* (Φ_true ≤ k²) by an argument, or the exact step where an argument fails. I tried the natural induction on the number of arcs: peel the end of the path and charge the peeled column its hierarchical budget ⌈(j−2)/2⌉ from Theorem 29.2(c) (these budgets sum to k² = B(n), which is where k² comes from in Theorem 29.3). Every version fails on explicit paths, and the failures all have one mechanism: **a path can put all of its crossing pairs into a short window of columns and realise all of them, while the rest of the path is sparse.** A peeled window then scores more than its budget with nothing left in the sub-path to pay for it (slack 0 at the maximising heights). So no proof of R1\* can charge columns, rows, or end-windows a fixed budget and use only the sub-path's own Φ: the excess is paid for by *absent or mismatched crossings elsewhere*, i.e. the argument must use U globally — exactly the U > k² regime of the brief. The failing step and configurations are exact (§3). Nothing positive is proved.

## 1. Definitions (planar model, Addendum 29 §2; lib15 conventions)

Generic path g₀,…,g_{N−1}, n = N−1 arcs (N = 2k+2 for the degree problem, but everything below makes sense for every N). Pair (i, j), 1 ≤ i, i+2 ≤ j ≤ n. Column j = all pairs (i, j); row i = all pairs (i, j). T_j(h) = contribution of column j to X(h) (sum of ι·sign ℓ over the crossing pairs of column j). Budgets: c_j := ⌈(j−2)/2⌉ (Theorem 29.2(c): |Σ_{column j} ι| ≤ c_j, since the arcs i ≤ j−2 pierce the great circle of arc j alternately; the same for rows by reversal). B(n) := Σ_{j=3}^{n} c_j = Σ_{m=1}^{n−2} ⌈m/2⌉, so B(2k+1) = k², B(2k) = k(k−1), and B(n) − B(n−1) = c_n, B(n) − B(n−2) = n − 2.
Sub-paths: γ⁻ = drop g_n (loses column n), ⁻γ = drop g₀ (loses row 1), γ[:-2], γ[2:], γ[1:-1].

**Trivial lemma L1.** If for every generic path with n ≥ 4 arcs at least one of (P1end) Φ(γ) ≤ Φ(γ⁻) + c_n, (P1start) Φ(γ) ≤ Φ(⁻γ) + c_n holds, then Φ ≤ B(n) for all n (base n ≤ 3: Φ ≤ U ≤ 1 = B(3)), hence R1\* at every odd V. Likewise for the two-vertex peels with budget n − 2, and for (AC) below (pair the columns (4,5),(6,7),…; column 3 has one pair, T₃ ≤ 1 = c₃).

## 2. What was tested (all exact)

| statement | meaning | result |
|---|---|---|
| (P1end) / (P1start) | one-vertex peel at one end, budget c_n | **fail**, even both at once (P1min) |
| (P2end) / (P2start) | drop g_{n−1}, g_n (resp. g₀, g₁), budget n − 2 | hold on all 280 k = 4 paths and 599 random paths; **fail at N = 9** (search) |
| (P2both) | drop g₀ and g_n, budget n − 2 | **fail** (8 k = 4 paths) |
| (AC) | for all h and 4 ≤ j ≤ n: T_{j−1}(h) + T_j(h) ≤ c_{j−1} + c_j = j − 2 | **fail** (2 k = 4 paths) |
| Theorem C | all of the above | tight (equality) at every k = 3, 4, 5, in every column pair |

Test sets: all 100 P408 k = 4 paths (`samples408_k4.json`), all 180 P407 k = 4 paths (`samples407_k4.json`), 200 random paths at each of N = 8, 9, 10 (seed 409), Theorem C planar paths k = 3, 4, 5 (regenerated with `gen407.thmC_planar`), and the adversarial search `search409.py` (float local search maximising the (P2end) violation, candidates decided exactly). Every exact value passed `verify_cuts_exact` and the R⁴ recount (`check_4d`).

Drivers (cwd `math-lab/`, command lines in the logs): `p409/peel409.py` (P1, per-h decomposition at h\*), `p409/peel409b.py` (P2 variants), `p409/ac409.py` (single- and adjacent-column exact maxima, via `Flip` restricted to a column set), `p409/search409.py`, `p409/excess409.py` (descriptive). Shards: `*_sh0..3`. (A first, un-sharded run of `peel409.py` on the two k = 4 sets was lost when background jobs were killed by the shell; it was rerun sharded with identical results for the paths it had reached.)

## 3. The failing step, exactly

**(P1min) fails on P408 k = 4 paths #7, #35, #36, #57 and P407 k = 4 path #111** (indices in the samples files; exact coordinates and h\* in `peel409_p408k4_sh3.json` etc.). Path #7: U = 18, Φ_true = 12 (B = 16); Φ(γ⁻) = 7 and Φ(⁻γ) = 7, both against budget c₉ = 4: 7 + 4 = 11 < 12. At the maximising h\* column 9 has 5 crossing pairs, all realised (T₉ = 5 = c₉ + 1), and X restricted to γ⁻ equals Φ(γ⁻) = 7 already (slack 0); the same at row 1. So **the exchange step of the induction — "if the last column scores c_n + e, the sub-path can be re-heighted to gain e" — is impossible: the sub-path is already at its maximum.** #35, #36, #57 (U = 19, Φ = 13, both peels give 8) and #111 (U = 23, Φ = 13, peels 8 and 7, row 1 scoring 6 = c + 2) are the same picture.

Among the 280 k = 4 paths, Φ(γ) − Φ(γ⁻) reaches 5 (budget 4) with up to 7 crossing pairs in column n; the single-column maximum max_h T_j reaches j − 2 (every pair of the column realised at once, e.g. #13 column 7: 5 of 5, #47 column 8: 6 of 6) — a column alone is never constrained below its full count.

**(AC) fails:** P408 k = 4 #13, max_h (T₆ + T₇) = 6 > 5; #47, max_h (T₇ + T₈) = 7 > 6 (`ac409_p408k4_sh1/sh3.log`). Equivalently the "last two columns" of the prefixes g₀..g₇ resp. g₀..g₈ can jointly exceed n − 2.

**(P2end) fails at N = 9** on two search paths (`search409_N9_s1.json` #1, `search409_N9_s2.json` #2; decided in `peel409b_searchN9_s1/s2.log`): U = 7, all seven crossing pairs in columns 7 and 8, all realised, Φ = 7; γ[:-2] has no crossing pair, budget n − 2 = 6; 7 > 0 + 6. (The N = 9 case is not itself the degree problem, but the induction needs every n.) At N = 10 the same search found only violation 0 in 24 restarts; the random sets never violate (P2end); so (P2end) is "usually" true but is not a lemma.

**(P2both) fails** on P408 k = 4 #34, #50, #52, #57, #67 and P407 k = 4 #98, #108, #119, e.g. #50: U = 12, Φ = 12, Φ(γ[1:-1]) = 4, 4 + 7 = 11 < 12.

Descriptive (`excess409.log`, 679 paths, at h\*): max single-column excess E_j = T_j − c_j is −1/0/+1/+2 on 248/296/119/16 paths, rows alike; total positive column excess up to 5. Excess columns at h\* are separated by deficit columns (e.g. #28: columns 6..9 have E = +1, −2, +2, −3), but (AC) shows this is not a law for arbitrary h.

## 4. What this says about a proof

1. Any argument of the form "peel a piece, charge it a fixed budget, induct on the rest" fails, because for **sparse** paths (U small) Φ = U and the crossings can sit anywhere. Such paths are trivially fine for R1\* (Φ ≤ U ≤ k²) but they kill the inductive step. So an induction must carry U (or the number of *non*-crossing cells) in its hypothesis — and the only case with content is U > k², where some pairs must be mismatched for every h (depth form, brief §2.3). The budget per column then has to be U-dependent, not c_j.
2. The per-column view is still the right geometry: after the shear h_{n−2} = h_{n−1} = h_n = 0 (three degrees of freedom; generic), the column-n sign of pair (i, n) is the sign of the lifted path's height at the point where arc i pierces the antipodal window −arc n on the great circle of arc n, and column n − 1 likewise on −arc (n−1). Over-scoring = the lifted path alternating above/below the lifted window along its piercings. The excess is therefore a winding/linking quantity, and the identity that bounds it must involve the piercings of the *whole* great circle (the windows arc n and the two complementary arcs), not only the crossing window. I did not get to test the closed-curve identity (Σ over all piercings of one great circle of ι·over/under = constant); it is the natural next computation.
3. Theorem C is tight in every peel and every adjacent column pair, so the budgets c_j are the right *totals*; what is false is their *local* validity.

## 5. Suggested next step

Not more peeling. Two options, in order:
- **(a)** Test the great-circle identity of §4.2 numerically (one driver: for each path, each arc j, each generic h: the piercings of C_j by arcs i ≤ j−2 split into the windows −arc j (crossing pairs), arc j (ordinary intersections) and the rest; record Σ ι·sign(H − L_j) per window). If the total is an invariant, the column-n excess is paid by the other windows of the same circle, which are *not* crossing pairs of column n but intersections of the path with arc j itself — a genuinely different accounting that an induction can carry.
- **(b)** Wait for Opus's P410 (edge rule at V ≥ 11). If Φ_edge ≤ k² holds on the violating paths, the combinatorial route is alive and the failing paths above (P408 #7, #13, #47, #50; search N9 s1 #1) are the right first test cases for any local lemma, since they break every local budget.

No pushes, no emails. Everything above is UNREVIEWED.
