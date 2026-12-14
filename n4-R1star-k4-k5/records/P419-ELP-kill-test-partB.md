# P419 — kill test of (E_LP): it holds for every chirotope on 8 labels (exact); real-path and chirotope climbs at k = 5, 6 (2026-12-12, 18:45–21:50 PT, Opus 5.5) — part A REVIEWED in batch 18; part B UNREVIEWED (this batch)

**Batch-18 cold review (19:42 PT; records/0):** part A is **CONFIRMED WITH FIXES and PROVED** (computer-assisted, exact).
- Own enumerator: the same 28,985 chirotopes as a set, with the same U.
- Own LP: max certified bound 8, attained by exact rational points.
- **E1:** "6,973,440 seven-vertex prefixes" should read **1,743,360**. Each part printed the full total and the four were added. The 17,882 and 5,846,292 are right.
- Nit: Q = −Q already; the relevant fact is X(η; −ι) = X(−η; ι).
- Part B was not reviewed. **Part B is what this batch asks you to look at.**

- Prereg `prereg11-P419-P423.txt`: P419 at 18:45. NOTE 1 at 18:49 gives the part A result and a change to the part B score made before launch. NOTE 2 at 18:50 records the launch. NOTE 3: B4 died (disk full). P419 RESULT at 21:50.
- Part A code and logs: `math-lab/p419/p419_partA.tar.xz` (SHA256 `717841c9…4f97`). Final archive (both parts): `math-lab/p419/p419_code_logs.tar.xz` (c294ad82…d96e); in this package `tree/p419/`.

## (E_LP)
- Q is the set of η ∈ [−1, 1] on the positive 4-sets with |η_p − η_q + η_r − η_s| ≤ 2 for every cell and every p < q < r < s in its cyclic order.
- **(E_LP)** says max over Q of X ≤ B(n). By Lemmas 1–3 (proved, batch 18), (E_LP) ⟹ (E) ⟹ R1\*.

## Part A — every chirotope on 8 labels (n = 7, B(7) = 9) — PROVED in batch 18
- Own extender `p419/ext419.c`; validated at N = 3…7.
- Only U ≥ 10 needs an LP; U(γ) = U(labels 0…6) + #{i = 1…5 : (i, 7) crosses}; χ(012) = +1 by the global-sign symmetry.
- **28,985 with U ≥ 10** (U = 10: 27,997; 11: 823; 12: 164; 13: 1); certified bound ≤ 8 on every one.

## Part B — climbs (3 h each, ended 21:50 PT)
- B1–B3 use own code (`p419/h419.py`): real integer paths, with cells from `p413/edgecore` (batch 17/18 package).
  - The score is (U > k², LP value, U). It was changed from (LP, U) after a 20-s smoke test showed the climb could not cross to U > k² (NOTE 1). Nothing had run with the old score.
  - Any LP value above k² is re-decided exactly from a rational point of Q.
- **Workers** (supervisor `p419/sup419.py`, resumable):
  - B1: k = 5, random starts;
  - B2: k = 5, from the P408 and P407 samples;
  - B3: k = 6, from the P408 samples;
  - B4: P417's chirotope walk `walkLP417.py X 12` (k = 5, realisable or not).
- **B4 died at 722 s with "No space left on device"** (NOTE 3). My batch-18 self-test copies had filled the shared disk; they are now deleted.
  - Up to then: 1,266,851 chirotope evaluations, 19,526 LPs, best = B(n) only at U = 25, no excess.
  - It was not relaunched: it is not resumable, and its state dump would fill the disk again.
- **Results (prereg P419 RESULT 21:50; `p419/sum419.py` → `p419/out/sum419.log`):**

| worker | steps | LPs solved | best LP (at U) | k² |
|---|---|---|---|---|
| B1, k = 5, random starts | 682,390 | 84,395 | 22 (U 28) | 25 |
| B2, k = 5, samples | 543,374 | 192,098 | 22 (U 30) | 25 |
| B3, k = 6, samples | 155,711 | 94,374 | 32 (U 40) | 36 |

  - No LP value above k². LP = k² with U > k² was never seen.
  - Predictions B1 (no LP > k², 75 %) and B2 (LP = k² with U > k² never seen, 55 %) were MET.
  - This is evidence only (heuristic search).
