# P413 — the edge rule stays at or below k² on 445 broad paths and in a direct hunt; it hits k² only on perturbed Theorem C with U = k² (2026-12-12, 13:02–13:37 PT, Opus 5.5)

**Status: UNREVIEWED.** Prereg `math-lab/g1arch/prereg11.txt`: P413 at 13:02, RESULT at 13:37.
- Code and logs: `math-lab/p413/p413_code_logs.tar.xz` (SHA256 0043a36b…a625), extracted in `math-lab/p413/`. The driver is `p413/edge413.py`; its core functions are copied verbatim from `p410/edge410.py` into `p413/edgecore.py`.
- Summary: `p413/sum413.py` → `p413/out/sum413.log`.

## Part A — every exact path not yet run (445)
P407 at k = 4 and 5 (60 each of classes R random, S search-found, C perturbed Theorem C) and the P408 paths with U ≤ k² (39, 31 and 15 at k = 4, 5, 6).
- All MILPs were solved to optimality. Control c1 found 0 violations, and U matched the exact files on every path.
- **Φ_edge > k² on none.**

| group | n | max U | max Φ_edge − k² | Φ_edge = k² | Φ_edge − Φ_true |
|---|---|---|---|---|---|
| P407 k4 R | 60 | 10 | −8 | 0 | 0 (60) |
| P407 k4 S | 60 | 23 | −1 | 0 | 0 (57), 2 (3) |
| P407 k4 C | 60 | 16 | 0 | 41 | 0 (60) |
| P407 k5 R | 60 | 14 | −14 | 0 | 0 (59), 2 (1) |
| P407 k5 S | 60 | 30 | −4 | 0 | 0 (43), 2 (16), 4 (1) |
| P407 k5 C | 60 | 25 | 0 | 34 | 0 (60) |
| P408 k4 E | 39 | 16 | −2 | 0 | 0 (26), 2 (13) |
| P408 k5 E | 31 | 25 | −6 | 0 | 0 (16), 2 (15) |
| P408 k6 E | 15 | 36 | −8 | 0 | 0 (4), 2 (8), 4 (3) |

- **Equality case:** Φ_edge = k² on 75 paths. All are class C, and all have U = k² and Φ_true = k². This is the edge-rule analogue of (T).
- **Gap Φ_edge − Φ_true:** 0 on 385 paths, 2 on 56, 4 on 4. Always even.

## Part B — direct hunt on Φ_edge at k = 4 (no heights)
- Hill climb on the path, with objective (Φ_edge, U), 1,800 s per walk.
- **B1, random starts:** 19,570 steps, best Φ_edge = 14. It reached U = 25 but only at Φ_edge = 13.
- **B2, from Theorem C:** 45,485 steps, best Φ_edge = 16 = k². It never found Φ_edge = 16 with U > 16.
- Control c1 was clean on every record. **Nothing above k².**

## Predictions
All three were MET:
1. Φ_edge ≤ k² everywhere, with equality only on class C paths with U = k².
2. Every gap is even and in {0, 2, 4}.
3. The hunt's maximum is 16 = k², never above.

## Reading
- Target (E) survives a broad and an adversarial test, not just the violating paths. Its equality case looks rigid, exactly as for Φ_true: k² is reached only on Theorem C-like paths with U = k².
- The relaxation is exact on most paths; the gap is at most 4 here, against 6 on the P408 k = 6 paths with U > k². The 5-set (oriented-matroid lifting) rule from the literature check should close part of that gap (P414).
- **Caveats:**
  - The MILP is floating-point, not an exact certificate.
  - The hunt covered k = 4 only.
  - The test paths are samples, not an enumeration.
