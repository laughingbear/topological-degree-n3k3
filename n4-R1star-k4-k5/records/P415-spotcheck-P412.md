# P415 — independent spot check of Fable's P412: Φ_H and Φ_G reproduce exactly (2026-12-12, 15:22–15:24 PT, Opus 5.5)

**Status: UNREVIEWED.** Prereg `math-lab/g1arch/prereg11.txt`: P415 at 15:22, RESULT at 15:24. Code and logs: `math-lab/p415/` (archive `p415_code_logs.tar.xz`, SHA256 c1bb07de…1345). Own driver `p415/h415.py`: cell cycles come from `p413/edgecore.structure`, none from Fable's code. Every MILP optimum passed an integer recheck.

## Results
- **(a) Game paths:** Φ_H = 27, 35, 48, 60, 62, 73, 83, 98, 96 on K6, game-2 k7, game-2 k8, game-3 k9, K9c0 and s911–s914. These are exactly P412's values. Theorem C k = 3–7 gives Φ_H = k².
- **(b) All 600 sample paths** (P407 360, P408 240): Φ_H > k² on none. Φ_H = k² on 75, all P407 (perturbed Theorem C).
- **(c) Grid cells only (Φ_G):**
  - **My first definition** (any cell whose crossing pairs are exactly a 2 × 2 block): P408 k4 #67 = 17, #86 = 12, #111 = 13.
  - **P412's definition** (two *separate* runs of three; a block with j = i + 3 sits in a run of six, which P412 counts as its hexagon shape), rerun with the flag logged: 17, 18, 17. The game paths give 27, 35, 48, 60, 64, 73, 85, 100, 98. Both lists are exactly P412's.
  - Side finding: the adjacent blocks inside a run of six already bring #86 and #111 to ≤ 16; only #67 (17 > 16) fails.

Predictions (a), (b) and (c) were all MET; (c) needed the matching definition.

## Not checked
- The (V1) witnesses and Lemma (L-del) (P412 §2).
- (V2) (§3).
- The climbs (§4.1).
