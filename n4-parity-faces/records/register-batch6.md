# Batch-6 cold review — outcome register (P355–P360; recorded 2026-12-10 23:15 PT, Opus 5.5)

**This register wins over the records it corrects.** Referee: Fable, run by Bear on the version-1 package `batch6-review-2026-12-10-package.zip` (SHA256 5b7fb244…4c55, verified by the referee). Report: `claude/results/topdeg-batch6-coldreview-REPORT-2026-12-10.md` (also `math-lab/REPORT-batch6-coldreview-2026-12-10.md`). Referee code and logs: `math-lab/referee-batch6/` (zip `referee-batch6-2026-12-10.zip`, SHA256 5eeb9e5f…1894; runs from an empty folder with `./run_all.sh`). **P361 and P362 were not in this package and remain unreviewed.**

## 1. Verdicts
| Claim | Verdict |
|---|---|
| 1a fliplib Φ_face = Φ_face | CONFIRMED |
| 1b odd-tail family (U = Φ_face = k² for odd t, k² − k + 1 for even t; k distinct complexes each) | CONFIRMED, sharpened (N = 6…12, own code; at N = 8 the three Φ_face = 9 complexes are exactly the odd tails, by an own exhaustive decision over all 1,030 complexes with U = 9) |
| 1c V = 11 flip walk | evidence only (reproduced from stored tallies) |
| 2a mutlib Φ_LP = reviewed Φ_LP | CONFIRMED by the referee's own comparison (1,046 paths); the shipped control fails (E8) |
| 2b Φ_LP not a chirotope invariant | CONFIRMED WITH FIXES (E7) |
| 2c, 2d | evidence only |
| 3a Fact + converse | CONFIRMED (E10) |
| 3b certificate soundness (weak duality) | CONFIRMED |
| 3c P358 V = 9 certificate file | CONFIRMED (864 / 864, max cost 8) |
| 3d §5.1 cell identity | CONFIRMED WITH FIXES (E1, E9) |
| 3d §5.2 explicit realisation | CONFIRMED WITH FIXES (E2, E3) |
| 3d §5.3 viewpoint bound 4k | CONFIRMED WITH FIXES (E4) |
| 3d §5.4 mutations | CONFIRMED WITH FIXES as an explanation, not a proof (E5) |
| 3e, 4c | evidence only |
| 4a checker + coverage 241 = 241 | CONFIRMED |
| 4b F\* at V = 9 (+ smaller families fail) | CONFIRMED |
| 5a F\* certificates (241 at V = 9, 11,601 at V = 11) | CONFIRMED WITH FIXES (E6) |
| 5b packing counterexample | CONFIRMED (own exact construction; Φ_face = 8 exhaustive; Φ_LP = 8 with Farkas certificate) |
| P355 | not checked (context only) |

## 2. Now PROVED (reviewed)
- **(P1) R1\* at V = 9, second proof**, by weight-1 certificates using only 4-term relations on windows and the end block {0,1,2,5,6,7}. It rests on the batch-5 dictionary and the referee's 47-sphere enumeration (1, 2, 5, 39, matching the literature). Logically the same theorem as F9; the proof is now a short list of linear certificates. Sharp form re-proved: Φ_face = 9 exactly on the three odd-tail labellings of ∂C(8,4), and nowhere else.
- **(P2) Hand lemmas, all k:**
  - the Fact and its converse (for ±1 vectors the 4-term relations are exactly the "≤ 2 changes" rule; 6-term relations only tighten LPs);
  - weak duality for certificates;
  - the cell identity 4Φ = Σ σ(cell) with nominal total 4k²;
  - the over-full classification: σ ≤ nominal + 1, with equality only for an interior cell with exactly three good crossing pairs or an end half-cell with both pairs good;
  - hence, for every admissible colouring, Φ ≤ k² ⟺ #over-full cells ≤ total deficit.
- **(P3) Exact computations:** odd/even-tail values at N = 6…12; the packing counterexample; the off-mutation events of P357.
- **Not proved:** R1\* for V ≥ 11; Conjectures F\* (and P361 says it is false), T; uniqueness of the odd tails as extremal types for k ≥ 4; a real realisation of every odd tail with Φ_LP = k² for k ≥ 5 (see E2).

## 3. Corrections (apply when reading records 2–6)
- **E1 (P358 §5.1).** "Every extremal type (all odd tails) has every cell at its nominal value" is **false** except for the standard labelling (t = 1, equivalently N − 1). For t = 3, …, N − 3 the all-good colouring has exactly four cells off nominal: over-full end half-cells (0, N − t) and (N − t − 1, n); deficient 1-cells (0, n) and (N − t − 1, N − t). (n = N − 1.)
  **Post-review check P363 (`p362/tiling_tails.py`, `tiling_tails.log`):** in P362's *parity tiling* ({2s−1, 2s} × {2t, 2t+1}, t ≥ s+1, plus the singletons (2s−1, 2s+1)), every odd-tail type has **every tile exactly at nominal** (N = 8…14, all odd t). The parity tiling is tight on the whole extremal family; the overlapping cells are not.
- **E2 (P358 §0, §5.2; P356 §4 bracket).** The explicit parabola realisation gives Φ_LP = k² for odd tails only for N ≤ 10. At N = 12, t = 5, 7 it gives 23 < 25; at N = 14, t = 5, 7 it gives 32 and t = 9 gives 34 (exact Farkas certificates). Other convex positions do realise these types with k² where tested (random circle points, exact witnesses). So: "explicit real realisation of every odd tail with Φ_LP = k²" holds for V ≤ 11 only. Sharpness at V = 13 and 15 is shown by realisations found by search, not by the formula.
- **E3 (P358 §5.2).** The chord (arc 2a+1) crosses exactly the odd-numbered arcs; with this the count a(a−1) + a + b(b−1) + b + 2ab = k² is correct.
- **E4 (P358 §5.3).** Φ = D(p) − D(−p) (sign convention). The stated reason gives only 8k. Correct argument: p → p′ and −p → −p′ lie on one great circle, which meets each great 2-sphere in one antipodal pair, and a spherical triangle contains at most one point of such a pair. So the two arcs together cross each of the 4k boundary triangles at most once. This gives |ΔΦ| ≤ 4k, under general position.
- **E5 (P358 §5.4).** ΔU and ι rules proved (17,779 events). "Fixed-height sum unchanged" is false when |ΔU| = 1, and "hence Φ moves ≤ 2" does not follow; slides change Φ_LP by ±2 in 25 of 1,250 events. Observed jumps stay in [−2, 2], but there is no proof.
- **E6 (P360 §0).** Weights: 30,557 equal 1, 173 equal ½, 15 equal ⅓, 9 equal ⅔ (total 30,754).
- **E7 (P357 §0/§3, offmut.py).** At an off-mutation event a rank-size set of crossing forms becomes dependent (rank 4 < N − 3 at 2 of 8 events). The minimum over all (N−3)-subsets is vacuous when a block quadrilateral is present, because four forms in one 6-set are always dependent. The referee's refined test confirms a genuine new dependence at every event.
- **E8 (package README).** `p357/control_phi_hiU.py` needs `../p353/climb9b_s36*.json`, which was not shipped.
- **E9 (P358 §5.1).** "At most two of the three 4-sets of five consecutive points cross": the complement of a 5-set is a ridge (2 facets) or not a face (0). The cells (0, 1) and (n−1, n) have nominal 0.
- **E10 (P358 §1).** Fact proof: a_q = 2·(alternating sum over the + block), using even length.
- Not an error: 4 of the 241 V = 9 F\* certificates contain a relation that saves nothing.

## 4. Consequences
- The V = 9 certificate proof is review-confirmed and can go into an addendum (write-up review first; push only on Bear's OK), together with the odd-tail family (1b), the packing counterexample (5b) and the cell identity (P2).
- For the hand step: E1 + P363 say the **parity tiling** is the right frame (tight on every extremal type). The Fable brief has been updated.
- The version-2 package (`batch6v2-…`) re-reviews P355–P360. It is superseded by a smaller batch-7 package with only P361–P363 (see `claude/handoff-2026-12-10-review6.md`).
