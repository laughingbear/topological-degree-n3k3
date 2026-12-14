# P406 — tight paths are rare and rigid: every Φ_true = k² case has U = k²; 4.6 M search steps find nothing above k² (2026-12-12, 10:04–10:36 PT, Opus 5.5)

**Status: UNREVIEWED.** Prereg `math-lab/g1arch/prereg11.txt`: P406 at 10:04, note 10:08 (bug fix), interim and post-hoc addendum 10:24, result 10:36. Code and logs: `math-lab/p406/` (archive `p406_code_logs.tar.xz`, SHA256 3d71ce6d…2897). Tools: the batch-15 referee library `lib15.py` (exact Gordan certificates, exact Φ_true, R⁴ recount) and `model2d.planar_data`. Context: batch-15 register `claude/results/topdeg-batch15-coldreview-outcome-2026-12-12.md`.

## Questions
1. Can a planar path beat k² (an R1\* counterexample)?
2. The referee's question (T): does Φ_true = k² force U = k² (U = number of crossing pairs)?

## Results
**(A) Control.** Φ_true(K6) = 21 exactly, reproduced (455 certificates, solver-free DFS over ≤ 7 flips, optimum recounted in R⁴).

**(B) Known tight vertices** (`tight406.py`; every x_v exact in R⁴, every Φ_true exact both sides; 86 vertices, no mismatch between x_v and X(h)):
- **Theorem C, k = 3–7, all 65 vertices:** x_v = X(h) = U = Φ_true = k².
- **Addendum 28 mixed-sign tight map, V = 11 (k = 4, deg 9):**
  - one vertex has x_v = k² = 16; there **U = 16** and Φ_true = 16 exactly;
  - at every vertex the actual heights realise the all-ι pattern (x_v = U, U = 14–16).
- **Addendum 28 V = 9 map:** x_v = −U at every vertex (mirror type). |x_v| = 9 = k² at one vertex, with U = 9.

**(C) Adversarial search** (`search406.py`):
- Method: float search over paths g and heights h, with exact 1-D line moves in each height and tie-break toward large U.
- Runs: k = 4, 5, 6, two seeds, 900 s each, starts half from Theorem C, half random; 2.84 M steps.
- **Best X = k² exactly at every size, never above.** X = k² was reached often (about 230,000 accepted moves), **always with U = k²**, although the objective pushed U up.
- Nothing was saved, so there was nothing to verify exactly.

**(C′) Post-hoc, random starts only** (labelled before running):
- k = 4, 5, 6; 600 s each; 1.79 M steps; 1,634 restarts.
- **Best X − k² = −1, −2, −5. Random starts never reached k².** So every k² state in (C) came from the Theorem C neighbourhood.
- The best states of the k = 4 restarts show high U only at lower X: (X − k², U − k²) = (−2, +2), (−3, +5), (−4, +8).

**Predictions:**
- no X > k²: MET;
- no R1\* counterexample at tight vertices: MET;
- Theorem C U = k²: MET;
- V11 tight vertex U = k²: MET;
- "some X = k² with U > k² found" (40 %): FAILED;
- "random starts reach k² at k = 4" (60 %): FAILED.

**Process:**
- A path-shadowing bug crashed the first part-B launch. It was logged and relaunched.
- (C′) is post-hoc and was labelled as such before it ran.

## Reading
- **R1\* survives a new kind of attack.** This search optimises over paths and heights directly, with an exact line search over heights. It never beat k² in 4.6 M steps at k = 4–6. This adds to Addendum 28's 16 M map-space annealing states.
- **(T) holds on every tight case we have:** 65 Theorem C vertices, the V = 11 tight vertex, the V = 9 mirror vertex, and every k² state the search reached.
- **The tight set looks rigid.** Random starts don't get within 1 of k², and near Theorem C the search can't add crossing pairs while staying at k². This matches Theorem 29.6 at k = 3, where equality forces the cyclic Gale polytope C(8,4) with exactly nine H-facets.
- **Reformulation (to check against the literature and Addendum 29).**
  - For generic h, X(h) = U − 2·#flips. So Φ_true = U − 2·d, where d = min over h of #{p : sign(α_p·h) ≠ ι_p}. That d is the halfspace (Tukey) depth of the origin among the U vectors ι_p α_p (in the shear quotient R^{2k−1}; Addendum 29 (D2)).
  - **R1\* ⟺ d ≥ (U − k²)/2 for every generic path. (T) ⟺ d > (U − k²)/2 whenever U > k².**
  - R1\* is trivial when U ≤ k², so all its content is in the range U > k².
- **A pattern worth testing exactly (search data, not Φ_true values):** along the k = 4 restart bests, X drops as U rises: (−2, +2), (−3, +5), (−4, +8). Compare K6: U − k² = 1 and Φ_true − k² = −15. If something like "Φ_true ≤ k² − c·(U − k²)" held, R1\* would come with a margin that grows with U.

## Suggested next
1. **Exact test of the margin pattern:** exact Φ_true against U − k² on many paths at k = 4, 5 (cheap there), including random and search-found paths. Is k² − Φ_true bounded below by a function of U − k²?
2. **Rigidity:** exact Φ_true on small perturbations of Theorem C paths. Does every perturbation that raises U drop Φ_true below k²? That is the local form of (T).
3. **Proof attempt (Fable)** on the depth form: d ≥ (U − k²)/2, starting with the equality case U = k² and the Gale polytope C(2k+2, 2k−2).
