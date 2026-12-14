# P430 — spot check of Fable's P428 with our own P420/P422 code (Opus 5.5, 2026-12-13, 10:06–10:07 PT) — UNREVIEWED

- Prereg `prereg11-P428-P430.txt`: P430 at 10:06 PT, RESULT at 10:07 PT.
- Code: `tree/p430/p430.py` is the two notebook cells of `p430_cells.ipynb` joined, with only the import paths and the output folder changed. It uses:
  - `p420/lib420.py` (P420's library: structure, rows, exact Lemma-2 certificate; sha256 2dce5276…b389);
  - `b422.py` (P422's encoding);
  - its own minor map and its own exactly checked rational primal point.
- It does **not** use the batch-20 referee's om20/lp20/enc20/dend20, which P428 used. It is a spot check by the same author family, not a cold review.

## (a) The four (D-end) counterexamples of P428 §4.3 (N = 12, n − 2 = 9)
- Φ(γ) = 64/3 exactly on all four: the exact primal point equals the certificate.
- Φ(γ_L), Φ(γ_R) = (11, 12), (11, 12), (11, 12), (12, 12) exactly.
- So d_L, d_R ≥ 31/3, 28/3 for the first three and 28/3, 28/3 for the fourth. All exceed 9: **(D-end) fails at both ends on all four.**
- U = 26, 26, 26, 28. The first table equals P428's listing.
- Each mask satisfies all 63,361 three-term GP clauses of b422 with χ(012) = +. Realisability was NOT tested.

## (b) Lemma R6 (P428 §2.1, §2.2)
- b422 gives 11,904 chirotopes on 6 labels with χ(012) = +.
- G1, G2, the block, G2′ and G1′ all cross on 12, 12, 60, 12 and 12 of them, matching P428.
- In every case the four sets are members of the cell of {0…5} and, in its cyclic order, have coefficients ±(1, −1, 1, −1) equal to ι: one alternating row. There are 0 exceptions.
- No chirotope has all five corner pairs (1,3), (1,4), (1,5), (2,4), (2,5). The pairs (1,3), (1,4), (2,4) never all cross.

Predictions: (a) MET (85 %); (b) MET (90 %).
