# P398 — prefix test of the inductive end statement: false; and a real game-+1 path at k = 6 (2026-12-11, 21:47–23:29 PT, Opus 5.5)

**Status: UNREVIEWED.** Prereg in `math-lab/g1arch/prereg11.txt`: P398 at 21:47, addendum 21:55, result 23:29. The run was cancelled at 23:17 because the batch-14 kill made its question moot; 13,359 of about 13,435 states had finished. Code and logs: `math-lab/p398/` (archive `p398_p399_code_logs.tar.xz`, SHA256 84cf0eeb…de6d6). Context: batch-14 register `claude/results/topdeg-batch14-coldreview-outcome-2026-12-11.md`.

## Question
The P394 record (§4) proposed the inductive statement **(S): max over prepended pairs (g₀, g₁) of R₁(g₀, g₁; P′) ≤ −game(P′)**. Here R₁ is the row-1 chain game of Lemma 2. (S) was tested by search on stored real paths P′, and on "peeled" paths: a stored path minus its first two vectors, whose true prefix gives a known R₁ to calibrate the search.

## Method
- `pre398.py`. R₁ is computed from the row-1 faces only; this matches the peel395 code path on 2,000/2,000 random prefixes.
- Search: random and path-like starts, then annealed moves. Budgets 600 / 2,000 / 6,000 evaluations per state (6,000 for game-0 states at k′ ≥ 8).
- Every best prefix was re-signed with exact rationals, and game(P) was computed with the reviewed DP.
- States: 6,540 census paths with coordinates; 360 boundary, 651 referee and 242 P393 states; and 5,642 peeled paths.

## Results
- **(S) is false.** 833 failures; R₁ was re-checked exactly on all of them.
  - Failures occur on every game-0 boundary state: bound 25/25, P393 40/40, and peel groups similar. Census: 439 of 1,222 game-0 states.
  - Calibration: the search reached the known R₁ on 4,041/4,588 census-peel, 291/293 bound-peel, 135/135 P393-peel and 538/550 referee-peel states.
- **Mechanism** (`why398.py`, descriptive, on a frozen snapshot). On the failures, the optimal labelling of P **prices X(1,t)** at row-1 B3 blocks whose only port is Xlo.
  - These facets are the partnerless Xup ports of P′'s first row.
  - Each priced facet saves 1 in row 1 and 1 in the rest of the path, so Lemma 2's gap is 4–12 at failures.
  - The batch-14 referee proved the exact form game(P) = min over (x, μ₂) of [R₁ + Γ(P′)], which needs both boundary variables.
- **Kill at k = 6 (N = 14, V = 15).** One found prefix gives **exact game(P) = +1**.
  - The path is census#12610 (wave1 realA N14_s14 idx 914, real, game 0) with its first two vectors replaced. File: `p398/out/kill398_k6.json`.
  - Post-hoc checks (labelled in the prereg as descriptive verification of a preregistered hit):
    - reviewed game_dp 1, U0 1;
    - isolated B3 at (1,3), (1,4), (1,5), all in row 1 with Xup on the cycle; **no interior hexagram**;
    - **parity LP 37 > 36 = k²**, with an exact feasible η (batch-14 `lp_cert.py`, `p398/out/lpcert398_k6.log`). So Conjecture P fails at V = 15.
  - U = 37, so the LP optimum is η = ι on every crossing pair. Over heights, the best strict margin for that sign pattern is 0 (LP, floating point; `heights398_k6.json`). So the pattern is not realisable, and **Φ_true ≤ 35 < 36**: R1\* holds on this path. An exact Farkas certificate is still to do.
- Predictions: (S) holds (30 %): FAILED. A failure on a game(P′) = 0 state (70 %): MET. No kill (90 %): FAILED.

## Reading
- The end-induction (S) is false for a simple reason: a prefix can pair the old row's partnerless Xup ports and price them. Any inductive statement has to carry boundary prices (the referee's exact form).
- The k = 6 kill shows that Conjecture P and "game ≤ 0" fail already at V = 15, by a boundary mechanism, without the interior hexagram block of the referee's k = 9 kill. On this path the true quantity stays below k². The relaxations fail; R1\* does not.

---
**Package note (batch 15):** the "exact Farkas certificate still to do" was done in P403 (record 2; `p403/out/gordan403_k6.log`). The P398 search outputs (`main398_part*.json`, 26 MB) are not shipped; the kill and its certificates are (`p398/out/`).
