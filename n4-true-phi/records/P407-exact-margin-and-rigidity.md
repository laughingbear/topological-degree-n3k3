# P407 — exact Φ_true on 360 paths at k = 4, 5: a gap above U = k², and Theorem C is rigid (2026-12-12, 10:38–10:41 PT, Opus 5.5)

**Status: UNREVIEWED.** Prereg `math-lab/g1arch/prereg11.txt` P407 at 10:38, result 10:41. Code and logs: `math-lab/p407/` (archive `p407_code_logs.tar.xz`, SHA256 92f90c69…72a7; summary `p407/out/sum407.log`). Tools: the batch-15 referee library `lib15.py` (exact Φ_true both sides, solver-free DFS, R⁴ recount). Previous: P406 record.

## Samples (k = 4, 5; 60 per class per k)
- **R:** random Gaussian paths.
- **S:** search-found paths (local search on (g, h) maximising X + λU, λ ∈ {0.001, 0.25, 0.5, 1}). These supply the U > k² cases.
- **C:** Theorem C planar path (vertex 0) perturbed with noise 0.003, 0.01, 0.03, 0.1. This is the rigidity test.

All 360 were solved exactly from both sides: no unsolved cases, no MILP-only values, and the R⁴ recount equals Φ_true on all. **Caveat: only 18 paths (S only, 9 per k) have U > k², the range where R1\* has content.**

## Results
- **R1\* holds** on all 360.
- **(T) holds.** Φ_true = k² on 75 paths (41 at k = 4, 34 at k = 5), all with U = k², all perturbed Theorem C paths.
- **Rigidity.** Perturbing Theorem C **never raised U** (0 of 120). Φ_true = U on every perturbed path.

  | noise scale | paths keeping U = k² (k = 4) | (k = 5) |
  |---|---|---|
  | 0.003 | 15/15 | 15/15 |
  | 0.01 | 15/15 | 15/15 |
  | 0.03 | 11/15 | 4/15 |
  | 0.1 | 0/15 | 0/15 |
- **A gap above U = k².**
  - For every U ≤ k² in the data, the best path reaches Φ_true = U (the all-ι pattern is realised).
  - As soon as U > k², the best Φ_true falls well below k²:

    | k | U − k² | best Φ_true − k² |
    |---|---|---|
    | 4 | 1, 2, 3, 7 | −5, −6, −5, −3 |
    | 5 | 1, 2, 4, 5 | −7, −4, −8, −7 |
  - Minimum slack over U > k²: 3 at k = 4, 4 at k = 5. Compare K6 (U − k² = 1): slack 15.
- **Linear margin laws are false.** L2 (2Φ_true + U ≤ 3k²) and L3 (Φ_true ≤ 2k² − U) both fail on one k = 4 path (U − k² = +7, Φ_true − k² = −3). The slack does not grow with U − k²; it jumps once and then stays roughly flat.

**Predictions:**
- R1\*: MET.
- (T): MET.
- L2 holds (40 %): FAILED.
- L3 fails somewhere: MET.
- Rigidity: MET, and stronger than predicted, since U never rose at all.

## Reading
- **The data have a two-regime shape.**
  - U ≤ k²: R1\* is trivial (Φ_true ≤ U), and the bound Φ_true = U is attained.
  - U > k²: the all-ι pattern is never realisable, and Φ_true drops at least 3 below k².
  - So the content of R1\* looks like a **jump statement**: "U > k² ⇒ the all-ι pattern and everything near it are unrealisable". That fits P403–P405, where U > k² paths had all patterns within (U − k²)/2 flips unrealisable.
- **Theorem C is a local maximum of U** (within noise 0.1, U never exceeds k²). Paths with U > k² exist (S class; K6; the P401/P404 paths), but they lie far from Theorem C.
- **A candidate statement for a proof**, in the depth form (Φ_true = U − 2d, d = halfspace depth of 0 among {ι_p α_p}):

  > If U > k², then d ≥ (U − k²)/2 + 1, i.e. Φ_true ≤ k² − 2 (parity included: Φ_true ≡ U).

  The data support a stronger gap, Φ_true ≤ k² − 3, at k = 4, 5. Together with the trivial Φ_true ≤ U, this would give R1\* and (T).

## Suggested next
1. **More data in the decisive range (Opus):** exact Φ_true on many paths with U > k² at k = 4–6, built deliberately (search maximising U subject to staying close to high X). Does the gap persist, and how does the minimum slack depend on k (3, 4, …)?
2. **Fable:** prove the jump statement in the Gale-polytope / depth form. Start with the cheapest piece: U > k² ⇒ the all-ι pattern is unrealisable. Theorem 29.6 already does k = 3 by enumeration.
