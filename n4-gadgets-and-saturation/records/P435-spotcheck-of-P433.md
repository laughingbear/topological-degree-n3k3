# P435: spot check of Fable's P433, and realisability of its counterexamples (2026-12-13, 13:44–13:52 PT, Opus 5.5) — UNREVIEWED

**Status: UNREVIEWED.** Own code only: lib420 (sha 2dce5276…), b422, and `p432.free_test` from `tree/p432/`. Neither Fable's `p433lib` nor the referee's `r21lib` was used. Prereg (`prereg11-P431-P435.txt`): P435 at 13:44, NOTE 1 at 13:51 (post-hoc patch, labelled before running), RESULT at 13:52. Archive `math-lab/p435/p435.tar.gz` (sha 98725797…c8fe); shipped unpacked as `tree/p435/`. Ran on Bear's PC.

## Headline
**All four checked parts of P433 hold, and every counterexample in it is realisable by integer vectors.** So **(FB) is false for real paths** at N = 11, 12, 13. One-sided (FB), (DEG1) and (DEG2) are also false for real paths.

## Results
| part | what was checked | outcome |
|---|---|---|
| (a) | The 4 (FB) masks (N = 11 ×2, 12, 13) and the 3 (DEG) masks (N = 7 ×2, 8) | All 3-term GP clauses hold; U, degrees c_1…c_n, a_L, a_R exactly as in P433; exactly free (rational point checked) on all 7. **PASS** (`p435_a.log`) |
| (b) | C_t built from g_i = (−1)^i (1, x_i, x_i²), N = 6…14, every t | table = T_t, U = k², free on all, k distinct masks per N; **equal as sets to P432's saturated lists at N = 8, 10, 12**. **PASS** (`p435_b.log`, `p435_b_vs_p432.txt`) |
| (c) | Lemma R7: all 7-label chirotopes (χ(012) = +) with the six pairs crossing | counts 20, 10, 24, 14 for H1–H4 and the same for the mirrors (= P433); exact dual bound = 4 on every one. **PASS** (`p435_c.log`) |
| (d) + (e) | realisability search (p431a-style, any N) | **7 of 7 realised in Z³**; every determinant nonzero with the right sign, rechecked by recomputing each mask from its vectors (`p435_realise_recheck.txt`; vectors in `p435_d*.log`, `p435_e*.log`). |

Notes on (d) + (e):
- The first (d) launch was void: my edit of p431a introduced an IndentationError, so nothing ran (logs in `void/`).
- In the relaunch (`p435d.py`), 5 masks were realised. The first N = 11 mask and the N = 13 mask reached all-correct float signs but were never rounded, because p431a rounds only once every margin is ≥ 0.02. NOTE 1 added exact rounding whenever all signs are right (`p435e.py`); both were then realised within seconds.

## Not checked here
P433 §2.3 (C_max step), §3.3 at N = 14 (rests on class blocking alone), §3.4–3.6, and Theorem S beyond N = 14 ((b) checks freeness of C_t by our own exact test at N ≤ 14 only, not Fable's type argument).
