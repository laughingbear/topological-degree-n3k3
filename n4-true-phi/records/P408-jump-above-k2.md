# P408 — the jump holds on 153 exact paths with U > k²: Φ_true ≤ k² − 3 there, and the gap grows with k (2026-12-12, 10:44–11:16 PT, Opus 5.5)

**Update 11:39 PT: all 240 paths are now solved.** The last two k = 6 paths have Φ_true = 22 and 21 (slack 14 and 15). That makes 155 paths with U > k² (25 at k = 6), and nothing changes. Final logs: `math-lab/p408/final/` (b341ab42…c3aa).

**Status: UNREVIEWED.** Prereg `math-lab/g1arch/prereg11.txt`: P408 at 10:44, note 10:46 (penalty 3 → 10, before the full run), note 11:16 (written on 238 of 240), result 11:16. Code and logs: `math-lab/p408/` (archive `p408_code_logs.tar.xz`, SHA256 db3cfd78…852b; the updated exact driver is in `p408/code_exact407_v2/`). Previous: P406, P407.

## Method
- `gen408.py`: from a random start, a local search on (g, h) maximising X − 10·max(0, k² + e − U). This first forces U ≥ k² + e, then pushes X (a lower bound on Φ_true) as high as possible.
- Targets e ∈ {1, 2, 3, 5, 8}. Paths: 100 at k = 4, 100 at k = 5, 40 at k = 6.
- Exact Φ_true for each path with the batch-15 referee library (`exact407.py`): MILP and greedy lower bound recounted in R⁴, cutting planes from exact Gordan certificates, and a solver-free DFS.

## Results (238 of 240 solved exactly both sides; the last two k = 6 paths were still running at write-up)
- **153 paths have U > k²:** 61 at k = 4 (U − k² = 1–8), 69 at k = 5 (1–9), 23 at k = 6 (1–8).
- On all of them:
  - **R1\*** holds (Φ_true ≤ k²);
  - **(T)** holds (Φ_true < k²);
  - **J2** holds (Φ_true ≤ k² − 2);
  - **J3** holds (Φ_true ≤ k² − 3).
- **The minimum slack grows with k:**

  | k | min k² − Φ_true over U > k² | best Φ_true − k² for U − k² = 1, 2, 3, … |
  |---|---|---|
  | 4 | 3 | −5, −4, −3, −4, −5, (8) −4 |
  | 5 | 5 | −5, −6, −5, −8, −7, −8, −9, −8, −7 |
  | 6 | 9 | −11, −12, −9, −10, −9, −10, (8) −12 |

  For comparison, the k = 6 kill (P398) has slack 15.
- **U ≤ k² (85 paths):** Φ_true ≤ U, with equality attained.
- **Predictions:** R1\*, (T), J2 (75 %), J3 (55 %) and "larger min slack at k = 6" (50 %): all MET.

## Reading (with P406, P407)
Across 360 (P407) + 238 (P408) exact paths and 4.6 M search steps (P406), the data have a sharp two-regime shape:
- **U ≤ k²:** Φ_true ≤ U, attained.
- **U > k²:** Φ_true drops well below k², by at least 3, 5 and 9 at k = 4, 5, 6 in these samples, with no sign of approaching k² as U grows.

So R1\* looks like a **jump statement**:

> **(J)** For every generic planar path of N = 2k + 2 vectors with U > k² crossing pairs, Φ_true ≤ k² − 2.

With the trivial Φ_true ≤ U, (J) gives R1\* and (T). By the confirmed reduction (batch 15) it gives the exact degree bound D(V) at odd V and the constant 1/8 at every V. A weaker form already suffices for those: **Φ_true ≤ k² + 1 for every path**.

**Caveats:**
- These are designed samples, not an exhaustive enumeration.
- The searches that built them push X up, but the true worst case could be a rarer path.
- The minimum slack depends on how hard the search tried.

## Next
- Fable brief: `claude/fable-brief-P409-jump-2026-12-12.md` (P409 reserved for Fable).
- Opus, optional and in parallel: test the **integer edge-rule relaxation** on the violating paths. This is Addendum 29's untested conjecture for V ≥ 11 (§7): at most two sign changes around every codimension-2 face of the Gale polytope. If it stays ≤ k², the proof target becomes purely combinatorial.
