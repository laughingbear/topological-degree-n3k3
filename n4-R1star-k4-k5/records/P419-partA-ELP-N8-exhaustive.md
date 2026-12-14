# P419 — kill test of (E_LP): it holds for every chirotope on 8 labels (exact); real-path and chirotope climbs at k = 5, 6 running (2026-12-12, from 18:45 PT, Opus 5.5) — UNREVIEWED, INTERIM (part A final, part B running)

**Package note:** only part A is under review in batch 18. Part B (climbs) was still running when the package was built and goes to the next batch.

**Status: UNREVIEWED.**
- Prereg `math-lab/g1arch/prereg11.txt`: P419 at 18:45. NOTE 1 at 18:49 gives the part A result and a change to the part B score made before launch. NOTE 2 at 18:50 records the launch.
- Part A code and logs: `math-lab/p419/p419_partA.tar.xz` (SHA256 `717841c9…4f97`), extracted in `math-lab/p419/p419/`.

## (E_LP)
- Q is the set of η ∈ [−1, 1] on the positive 4-sets with |η_p − η_q + η_r − η_s| ≤ 2 for every cell and every p < q < r < s in its cyclic order.
- **(E_LP)** says max over Q of X ≤ B(n). By P417's Lemmas 1–3 (unreviewed; Lemma 1 rechecked in P418), (E_LP) ⟹ (E) ⟹ R1\*.

## Part A — every chirotope on 8 labels (n = 7, B(7) = 9)
- **Own extender** `p419/ext419.c`. It extends by one element, assigning the new triples depth-first, with incremental 3-term Grassmann–Plücker checks.
  - Validation: it gives 2, 16, 384, 23,808 and 3,486,720 chirotopes at N = 3…7, and exactly P417's U histogram at N = 7.
- **Only U ≥ 10 needs an LP**, since X ≤ U. U splits along the path: U(γ) = U(labels 0…6) + #{i = 1…5 : (i, 7) crosses}. So only the 7-vertex prefixes with U ≥ 5 can matter. Every extension of those prefixes was generated, and every one with U ≥ 10 was kept.
- **Global sign:** only χ(012) = +1 was enumerated. Flipping all signs keeps the positive sets and cells, negates ι, and maps Q to −Q, so the LP value is unchanged.
- **Counts:**
  - 6,973,440 seven-vertex prefixes;
  - 17,882 with U ≥ 5;
  - 5,846,292 extensions of those;
  - **28,985 with U ≥ 10** (U = 10: 27,997; 11: 823; 12: 164; 13: 1).
- **LP:** P417's `lp417b.py` (cells from the batch-17 referee's `core17`, exact Lemma-2 certificates) on all 28,985:
  - **certified bound ≤ 8 on every one** (max − B(7) = −1, reached on 7);
  - each certificate equals the LP value.
- **So (E_LP), and hence (E), holds for every chirotope on 8 labels**, realisable or not (all are realisable at rank 3 on 8 elements by Goodman–Pollack). There is a margin of 1 wherever U > 9.
- Side result: (S_LP), A + Z ≤ 2(n − 2), has max excess 0 at N = 8. The S-rule fails only from N = 9 (P417).
- Predictions A1–A4 were all met.

## Part B — climbs (running until about 21:51 PT)
- B1–B3 use own code (`p419/h419.py`): real integer paths, with cells from `p413/edgecore`.
  - The score is (U > k², LP value, U). It was changed from (LP, U) after a 20-s smoke test showed the climb could not cross to U > k² (NOTE 1). Nothing had run with the old score.
  - Any LP value above k² is re-decided exactly from a rational point of Q.
- **Workers** (supervisor `p419/sup419.py`, resumable):
  - B1: k = 5, random starts;
  - B2: k = 5, from the P408 and P407 samples;
  - B3: k = 6, from the P408 samples;
  - B4: P417's chirotope walk `walkLP417.py X 12` (k = 5, realisable or not).
- **Results:** to be added at the end.

## Reading so far
- With P417's N ≤ 7 result, (E) and (E_LP) are now exact theorems for N ≤ 8, i.e. k ≤ 3, at chirotope level.
- At N = 8 the LP leaves a margin of 1 on every chirotope with U > B(7).
- These go to batch 18 with P416–P418.
