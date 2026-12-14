# P420 — (E_LP) and the gadget packing (P_pack) at N = 9: no failure; exhaustive for U ≥ 15, a 1/50 share for U = 13, 14 (2026-12-12, 19:46–21:52 PT, Opus 5.5) — UNREVIEWED; part A final; part B CANCELLED

**Status: UNREVIEWED.**
- Prereg `prereg11-P419-P423.txt`: P420 at 19:46.
  - NOTE 1 (19:52): the control.
  - NOTE 2 (20:16): a bug (64-bit mask at N = 9), found by an assert before any result.
  - NOTE 3 (20:19): the 128-bit fix validated, and part A's scope amended before any N = 9 result.
  - NOTE 4 (20:57): the part A result.
  - NOTE 5: part B cancelled, because (P_pack) is already refuted at N = 10 (P421, confirmed by P422).
- Code and logs: `math-lab/p420/p420_code_logs.tar.xz` (30ce42fa…5b4a); in this package `tree/p420/`.
- Log-label nit: the `ext420b` summary lines print the stale labels "U7>=2", "U8>=7", "U9>=13"; the thresholds actually used are T−11, T−6, T (NOTE 3).

## Tools (own code, written for P420)
- **`lib420.py`:** from a chirotope it builds positive sets, ι, crossing pairs, cells (by share-3 adjacency; asserts each cell is a cycle) and Lemma-1 rows. It computes the LP with an exact Lemma-2 certificate, and the maximum crossing-disjoint packing of gadgets A/B by exact ILP. Each packing is verified as an exact certificate X ≤ U − 2ν.
- **Control (`ctl420.py`):** on the 28,985 N = 8 chirotopes it reproduces the batch-18 referee's (U, LP bound) counts exactly. Packing holds on all of them, with ν = need on exactly 11, as the referee found.
- **`ext420b.c`:** an N = 9 extender with a 128-bit mask.
  - The first version (64-bit, `ext420.c`) was wrong at N = 9, where C(9,3) = 84 bits are needed. Its dumps are void and kept as `*_void64`. No value was computed from them.
  - The 128-bit core reproduces P419's N ≤ 8 counts and dumps byte for byte.

## Part A — N = 9 (n = 8, B(8) = 12)
| set | chirotopes | max exact LP bound | (P_pack) | ν = need on |
|---|---|---|---|---|
| **every chirotope with U ≥ 15** (exhaustive, χ(012) = +1) | 53,012 (U 15: 41,050; 16: 11,566; 17: 368; 18: 28) | **11** | holds on all | 5,782 (all U = 15) |
| 1/50 share of 7-prefixes, U ≥ 13 | 83,826 (U 13–16) | **11** | holds on all | 442 |

- **So (E_LP), hence (E), holds at N = 9 for every chirotope with U ≥ 15, and on the share with U = 13, 14.** The margin is ≥ 1, as at N = 7 and 8.
- The packing bound is never below the LP bound. The maximum packing bound is also 11.
- U = 13, 14 is sampled here, not exhausted. (P421 and P422 later covered all of N = 9 by SAT; see records/3 and 4.)
- P422(a) used these dumps as a non-SAT cross-check: the 53,012 chirotopes carry exactly 180 crossing tables, the same as the SAT list's tables with U ≥ 15.
- P422(e) (`p420/e422.py`, `p420/out/e422.log`) checked P421's counterexample with lib420: realisable, U = 17, 0 gadgets, LP 15.
