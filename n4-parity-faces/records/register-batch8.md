# Batch-8 cold review — outcome register (P361–P365; recorded 2026-12-11 06:40 PT, Opus 5.5)

**This register wins over the records it corrects.** Referee: Fable, run by Bear on `batch8-review-2026-12-11-package.zip` (SHA256 06e2efe5…1bc2, verified by the referee). Report: `claude/results/topdeg-batch8-coldreview-REPORT-2026-12-11.md` (also `math-lab/REPORT-batch8-coldreview-2026-12-11.md`). Referee code and logs: `math-lab/referee-batch8-2026-12-11.zip` (SHA256 b86415ac…cbea7), unpacked in `math-lab/referee-batch8/referee-batch8-2026-12-11/` (`sh run_all.sh`, ~4 min; own library `reflib8.py`, numpy + scipy only).

## 1. Now PROVED (reviewed)
- **Theorem A (P364 §2), all k ≥ 2:** F5(Z_k) ≤ parity LP(Z_k) ≤ k² − k + 1. With the batch-5 dictionary and the batch-6 Fact: **R1\* holds on Z_k for every k** (U = 2k² − 2k + 1).
- **F\* is false for every k ≥ 6** (P361; k ≥ 13 by hand, k = 6…12 by exact integral primal solutions, re-checked with the referee's own code).
- **Lemma G** (P364 §3.2), with fix E3.
- **Conjecture P and P′ at V = 9** (P364 §3.4): every labelled simplicial 3-sphere on ≤ 8 of the labels 0..7 with U ≥ 10 has parity LP ≤ 8, by 241 weight-1 clean certificates on T(1,4), T(3,6), T(1,6) (LP-optimal); trivially ≤ U ≤ 9 otherwise (wording fix E7). Third proof of R1\* at V = 9.
- **Local lemmas, all k:** Z1, Z2 (fix E5), L1, L2, L3, L4; **L5 without its last sentence** (E2); P363 3a (parity tiling) and 3b (odd tails tile-nominal, exact N = 8…16).
- The 165 V = 11 parity certificates (P365) check exactly: evidence for P on those states. 163 of the 165 are clean packings (indices 72 and 110 leave one non-H facet uncancelled).

## 2. Not proved
F5, P or P′ for any V ≥ 11 beyond sampled states; the exact values of F5(Z_k), Φ(Z_k); any discharging rule.

## 3. Corrections (apply when reading P361–P365)
- **E1 (P364 §3.6) — "free faces are rare" is wrong.** Lemma G's sharing rule makes X− (edge t1t2) private on row s = 1 and Y+ (edge t3t4) private on column t = k. Counted that way, a three-crossing parity block with no shared facet on its cycle ("grid-free") occurs in 1,518/1,600, 855/1,050, 467/918, 400/400 stored near-tight states at V = 11, 13, 15, 17. That is 6,051 faces, **all on row 1 or column k, none in the interior**. Each reaches local tile sum 3 whatever the prices. The "12 local types with 1–2 currency facets" table also ignores the boundary. The warning in §3.6 is genuine and stronger than stated.
- **E2 (P361 L5, last sentence) — parity reversed.** Correct: for consecutive cycle edges uv, vw, σ(uv) = σ(vw) iff [v between u and w] + e(u, w) is **odd**. (Holds on all 166,224 tested pairs; the stated version on none.) Re-derive any half-unit chaining rule with this.
- **E3 (Lemma G, uniqueness).** The window T(2t−1, 2t+2) also contains Δ_{2t} but not 2s; the window T(2s−3, 2s) contains Δ_{2s−1} but not 2t+1; four consecutive labels a+1..a+4 lie only in T(a, a+3) and T(a+2, a+5). The conclusion stands.
- **E4 (P364 §2).** θ ∈ [π/2, π) (label 1 has τ = 1). Cosmetic.
- **E5 (P361 after Z2).** "Around an end block iff i ≤ 2 or j ≥ n−1" should be (i ≤ 2 and j ≥ 6) or (j ≥ n−1 and i ≤ n−5). The conclusion stands.
- **E6 (P361 theorem).** U_free = (k−4)(2k−7) only for k ≥ 4; used only for k ≥ 13.
- **E7 (P364 §3.4).** Wording of the V = 9 statement: see §1.
- **E8 (Lemma A1).** The step "one-signed ⇒ 0 ∈ int conv" uses that the unique dependence has nonzero coordinate sum. Elided, not an error.

## 4. Consequences
- Addendum material now reviewed (write-up review first; push only on Bear's OK): Theorem A, F\* refutation, Lemma G, P at V = 9, together with the batch-6 items.
- For Conjecture P: the referee recommends a **boundary lemma** first (row s = 1, column t = k), with the 6,051 grid-free faces as test set (`item9b_freefaces.py`). That is P366.
