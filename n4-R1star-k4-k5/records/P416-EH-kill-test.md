# P416 — preregistered kill test of (E_H): false at k = 4 (Φ_H = 17 > 16), true on every k = 3 table met; (E) untouched (2026-12-12, 15:27–17:36 PT, Opus 5.5) — UNREVIEWED

**Status: UNREVIEWED** (goes to batch 18).
- Prereg `math-lab/g1arch/prereg11.txt`: P416 at 15:27, NOTE 15:30 (self-test), NOTE 2 16:55 (kill event), NOTE 3 16:59 (follow-up), NOTE 4 17:14 (referee-code cross-check, written before it ran) and its result, RESULT 17:36.
  - One stamp correction appended: the RESULT header says 17:39, typed before the clock was read.
- Code and logs: `math-lab/p416/p416_code_logs.tar.xz` (SHA256 `ac1c6940…a58b`), extracted in `math-lab/p416/p416/`. Interim snapshots are in `math-lab/p416/snapshots/`.
- Summary: `p416/sum416.py` → `p416/out/sum416.log`.

## Setup
- **(E_H)** (Fable's P412): Φ_H ≤ k², where Φ_H is the edge rule restricted to crossing pairs and to the cells holding ≥ 4 of them.
- **Part A, k = 3 sweep:** random integer paths with Φ_H computed on each, cached by crossing-table signature. Two workers, 2 h each.
- **Part B, k = 4 hill climbs** on (Φ_H, U):
  - B1 from random starts;
  - B2 from the 600 P407/P408 sample paths.
- **Checks:** any value above k² was re-decided by a second, independent routine. The jobs were resumable: append-only results, 30-s state checkpoints and a supervisor. No worker crashed.

## Results
**Part A (k = 3):**
- 33.8 M random paths, giving **32,545 distinct crossing tables**.
- **Max Φ_H = 9 = k²**, reached on 27 tables, all with U = 9. Tables with U = 10, 11, 12 reach only 8, 7, 6.
- (E_H) held on every realisable k = 3 table the sweep met. This is a sample, not an enumeration.

**Part B (k = 4):**
- **B1 (1.7 M steps) found 473 distinct paths with Φ_H = 17 > 16**, all with U = 17, all confirmed by the second routine. They came from one climb segment, between 16:36:43 and 16:37:01 PT.
- **B2 (0.8 M steps):** best Φ_H = 16, at U = 18. No violation.

**Follow-up on 5 of the 473** (indices 0, 118, 236, 354, 472):

| | value |
|---|---|
| U | 17 |
| Φ_H, own code, P415 code, and the batch-17 referee's code | **17**, 17, 17 |
| H-cells | 4, of 4 crossing pairs each; η = ι already has ≤ 2 sign changes on all of them |
| Φ_edge (MILP, optimal, integer recheck) | **13** |
| Φ_OM (5-set rule) | **13** |
| exact Φ_true (lib15, cuts verified, R⁴ recount) | **13** |
| k² | 16 |

- The referee's code builds its cells independently of `edgecore.structure`. Its crossing sets equal ours, and its cell orders equal ours up to rotation and reflection. The Theorem C control gives 16.
- First candidate's H-cells, in cyclic order with ι: [0123− 0134+ 2345+ 1245−]; [0123− 0189− 1289+ 2389−]; [2345+ 3456− 4567+ 2367+]; [3456− 4567+ 5678− 3478−].

**Predictions:**
1. None above k² in Part A (80 %): MET.
2. None in Part B (65 %): **FAILED**.
3. More than 1,000 signatures (60 %): MET, with 32,545.
4. Equality with U > k² in Part B (50 %): MET.

## Reading
- **(E_H) is false at k = 4.** The H-only rule has no grip when a path has few H-cells and η = ι already fits them; then Φ_H = U, and U can exceed k².
- **(E) and R1\* are untouched.** On these paths the full edge rule, the 5-set rule and the true value all give 13. The cut from 17 to 13 comes from positive 4-sets that are **not** crossing pairs.
- That is the information a proof of (E) has to use. Fable's P417 asks exactly which cells make the cut.
- **The chain Φ_true ≤ Φ_edge ≤ Φ_dom ≤ Φ_H stays proved** (batch 17). Only its top statement fails.
- **At k = 3, (E_H) survived 32,545 real tables.** The failure needs room: at k = 4 a path can have U > k² with sparse H-cells.

## Next
- **Fable P417:** (V2) and (E) exhaustively at N = 7, a chirotope walk at k = 4 scored by the (V2) margin and Φ_edge, and the cells that cut 17 to 13. Brief: `claude/fable-brief-P417-V2-and-E-2026-12-12.md`.
- **To batch 18:** this record, with NOTE 4's cross-check.

No pushes, no emails.
