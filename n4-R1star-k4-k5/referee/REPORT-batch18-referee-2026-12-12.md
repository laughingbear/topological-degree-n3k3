# Referee report — batch 18 (P416, P417, P418, P419 part A), 2026-12-12

Package: `batch18-review-2026-12-12-pkg.zip`, SHA256 `af28d6fd642b37bd668a136209c86f15f0770eb5d851ede7f289e5e22c68905d`. All 635 files pass `MANIFEST.sha256`.
Referee code and logs: `referee-batch18-2026-12-12.zip` (`run_all.sh` reruns everything from the unpacked zip in about 9 minutes on 2 cores, tested from a clean unpack in another folder; the s913 LP is a separate 15-minute command).
Everything below marked OWN was computed with my own code. No package code was imported. The package was used only as data: chirotope strings, coordinates, realisation vectors, the logged witnesses and certificates, and P419's dumps for a set comparison.

## 0. Headline

- **Nothing in the batch is refuted.**
- **Every number I rechecked reproduces exactly:**
  - N = 7: 3,486,720 chirotopes, 208,893,600 edge-rule patterns, all four histograms, and the 512-chirotope equality set (132 orbits);
  - N = 8: the same 28,985 chirotopes with U ≥ 10, the same U histogram, max certified LP bound 8;
  - the kill paths: Φ_H 17, Φ_edge = Φ_true 13;
  - all three violators;
  - all eight game and Theorem C certificates asked for.
- **Lemmas 1, 2 and 3 are correct.** Lemma 3's base case N = 5 needs the count part of (L-del) (batch 17), which the record does not cite. So **(V2_LP) ⟹ (E_LP) ⟹ (E) ⟹ R1\*** is a proved chain of implications, given batch 16 (Φ_true ≤ Φ_edge).
- **(E_LP), hence (E), holds for every chirotope on 8 labels.** This is a computer-assisted exact result: two independent enumerations and two independent LP codes with exact certificates. The margin is ≥ 1 wherever the bound is not trivial, and also at N = 7.
- **Errors E1–E8 are all wording, counting or process.** None changes a result (§9).
- **Two results that go beyond the batch** (§7, §5):
  1. **A 0/1 "gadget packing" dual.** It certifies (E_LP)-strength bounds on every case tested: all 28,985 N = 8 chirotopes, the 5 kill paths, all 600 sample paths, and the game paths. It also **certifies s913: X ≤ 94 < 121**, the one path P417 could not certify. My plain LP then finished too, at 19604/215 ≈ 91.18. It is the most concrete candidate so far for the "general dual" the authors want.
  2. **R-end and the S-rule hold for true heights** on all three violator realisations. Every crossing pattern that would break them is exactly non-realisable there.

## 1. Item 1 — CLAIMS 2b–2d: Lemmas 1, 2, 3 (proofs)

### Lemma 1: CONFIRMED (proof checked)
- For ±1 entries, η_p − η_q + η_r − η_s ∈ {0, ±2, ±4}. It equals ±4 exactly when the four entries alternate.
- **(⟹)** Restricting a cyclic sequence to a cyclic subsequence never increases the number of cyclic sign changes: each change between consecutive kept entries forces at least one change in the arc of the original between them, and those arcs are disjoint. An alternating 4-subsequence has 4 changes.
- **(⟸)** Cyclic changes are even. ≥ 4 changes means ≥ 4 maximal runs; take one entry from each of four cyclically consecutive runs. Their signs alternate cyclically. Sorted by index they are a rotation of that cyclic order, and a 4-term alternating pattern is rotation-invariant.
- The row family is independent of where the cyclic listing starts and of its direction. Rotation by one flips the sign of the expression, and both signs are rows.
- Cells with ≤ 3 members give no rows, correctly.
- My own exhaustive check: every 6-set's positive 4-subsets form one cycle under "share 3 labels" (sizes 0, 3, 4, 5, 6 only) over all 3,486,720 chirotopes at N = 7 and all N = 8 chirotopes used (`logs/n7_part*.log`, `n8lp18.log`). So "cyclic order" is well defined in the abstract setting tested.

### Lemma 2: CONFIRMED
- For y ≥ 0 and η ∈ Q: c·η = (c − Σ y_r a_r)·η + Σ y_r a_r·η ≤ ‖c − Σ y_r a_r‖₁·‖η‖∞ + 2Σ y_r.
- The bound is exact whatever the solver did, provided y ≥ 0 is checked and the right-hand side is evaluated in exact arithmetic. My code (`lib18.certify`) does both.

### Lemma 3: CONFIRMED, with one missing citation
- **(i) Cells of the minor.**
  - Positivity of a 4-set, and the cell of a 6-set with its cyclic order (the adjacency cycle), depend only on the chirotope restricted to those labels.
  - The minor's chirotope is the restriction to the remaining labels.
  - So the minor's cells are exactly γ's cells whose 6-sets avoid v_l and v_{l+1}, with the same cyclic orders. Its rows are a subset of γ's rows, and η\*|minor ∈ Q(minor).
  - ι_S = −σ_S depends only on S (with sorted labels), so ι is the same in the minor. The relabelling keeps the order of the labels.
- **(ii) Crossing pairs of the minor and D2_l.**
  - The minor path is 0, …, l−1, l+2, …, n with the chord {l−1, l+2} when 1 ≤ l ≤ n−2, and no chord when l = 0 or l = n−1.
  - Its crossing pairs are the positive 4-sets made of two non-adjacent minor arcs. Every crossing pair of γ that avoids v_l and v_{l+1} stays crossing: arcs l−1 and l+3 become separated only by the chord, so they are still non-adjacent. The new pairs are exactly those using the chord.
  - D2_l is *defined* as X(γ, η) − X(minor, η), so Φ_LP(γ) = X(minor, η\*) + D2_l(η\*) is an identity.
  - My code builds minor crossing sets from that definition (`lib18.Struct.minor_cross`, `chi18.c build()`). It reproduces P417's D2_l vectors on the violators (§5) and all N = 7 histograms (§3).
- **(iii) Base cases and the step.**
  - B(n) − B(n−2) = ⌈(n−2)/2⌉ + ⌈(n−3)/2⌉ = n − 2, by the parity of n − 2. ✓
  - N = 4: U ≤ 1 (only (1,3)). ✓
  - N = 5: three candidate crossing sets {0123}, {0134}, {1234} lie in one 5-set. **U ≤ 2 needs the count part of (L-del)** (a 5-set has 0 or 2 positive 4-subsets; batch 17, proved). The record writes "X ≤ U ≤ 1, 2" without citing it (E5).
  - No 6-set exists at N ≤ 5, so Q is the box and Φ_LP = U.
  - Induction from N to N − 2 reaches 4 or 5. ✓
- **(iv) Parity.** For ±1 η, X is a sum of U terms ±1, so X ≡ U (mod 2). ✓ This is valid only for Φ_edge, not for the LP value, and the record uses it that way.
- **Is (E_LP) ⟹ R1\* now proved?** **Yes, as an implication.**
  - (E_LP) at N ⟹ (E) at N uses only the (⟹) direction of Lemma 1.
  - (E) at N = 2k+2 ⟹ R1\* at that k uses batch 16 (Φ_true ≤ Φ_edge) and B(2k+1) = k².
  - **(V2_LP) ⟹ (E_LP)** needs (V2_LP) at every N ≥ 6 (Lemma 3 with (L-del) for the base).
  - None of (V2_LP), (E_LP), (V2) or (E) is proved for general N.

## 2. Item 2 — CLAIMS 4 (P419 part A): CONFIRMED WITH FIXES

**(a) The reduction.**
- X ≤ U holds trivially on Q (|η| ≤ 1). So U ≤ 9 = B(7) needs no LP.
- U(γ) = U(prefix on 0…6) + #{1 ≤ i ≤ 5 : (i, 7) crosses}: the crossing pairs using label 7 are exactly those with second arc {6, 7}. My enumerator recomputes U on the full 8-label chirotope and compares it with the decomposition on every one of the 5,846,292 extensions: **0 failures**.
- **Global sign.**
  - Negating χ keeps every positive set (all Cramer signs flip together) and every cell, and negates ι.
  - Q is symmetric (Q = −Q), and X(η; −ι) = X(−η; ι), so the LP value is unchanged.
  - CLAIMS 4b's "maps Q to −Q" is true but beside the point: Q = −Q already, and the fact that matters is X(η; −ι) = X(−η; ι). This is a nit, folded into E1.

**(b) Own enumeration** (`code/chi18.c`, mode `n8`). My own one-element extension: depth-first over the new triples, with every 3-term GP relation through the new label checked as soon as its triples are set.
- Validation: 2, 16, 384, 23,808, 3,486,720 chirotopes at N = 3…7 (`logs/count.log`).
- At N = 8 with χ(012) = +1: **1,743,360** seven-label prefixes, 17,882 with U ≥ 5, 5,846,292 extensions, **28,985 with U ≥ 10**. U histogram 10: 27,997; 11: 823; 12: 164; 13: 1. **Identical to P419.**
- Set comparison with P419's dumps (colex bit order decoded, `code/cmp18.py`): **the same 28,985 chirotopes with the same U** (`logs/cmp18.log`).
- **Error E1:** the record and prereg NOTE 1 say "6,973,440 seven-vertex prefixes". That is 4 × 1,743,360: each of P419's four parts enumerates and prints the full prefix total (`ext419_n8_partR.log`), and the four were added up. The true number with χ(012) = +1 is 1,743,360. The 17,882 and 5,846,292 are correct, being sums over disjoint shares.

**(c) Own LP** (`code/lib18.py`, `code/n8lp18.py`). Own cells from the chirotope, own Lemma-1 rows, HiGHS, then an exact Lemma-2 bound in Fractions from my rounded dual.
- On **all 28,985**: max certified bound = **8**, so **max − 9 = −1**, reached on 7 chirotopes (as in P419).
- Distribution (U, bound): (10, 6) 27,986; (10, 7) 4; (10, 8) 7; (11, 6) 125; (11, 13/2) 112; (11, 7) 586; (12, 6) 164; (13, 7) 1.
- 0 non-cycle cells. On **all 28,985** an exact rational point of Q attains the certified bound, so these are the exact LP values ("each certificate equals the LP value": confirmed).
- Also N = 7 (P417's (E_LP) at N = 7): own LP on all **808** chirotopes with U ≥ 7. Max certified bound **5** = B(6) − 1 (`logs/n7lp18.log`).
- **Verdict:** "(E_LP), hence (E), holds for every chirotope on 8 labels" is **PROVED (computer-assisted, exact)**.
  - Two independent enumerations agree as sets.
  - Two independent LP codes give exact certificates.
  - Rank 3 on 8 elements is realisable, as stated, though that is not needed for (E).
- What it adds for R1\*: nothing new, since N = 8 is k = 3 and R1\* at V = 9 is already proved (Add. 29). Its value is as the first non-trivial exhaustive test of (E_LP) above N = 7.

## 3. Item 3 — CLAIMS 2a (N = 7 exhaustive): CONFIRMED (one wording fix)

**Own C, all 3,486,720 chirotopes** (`code/chi18.c` mode `n7`). Own cells; exact DFS over all edge-rule patterns, pruning by cyclic change count on partial cells. Φ_edge and M2 = max over patterns of min_l D2_l (`logs/n7_part0.log`, `n7_part1.log`):

| quantity | result | compared with P417 |
|---|---|---|
| chirotopes | 3,486,720 | equal |
| edge-rule patterns, total | 208,893,600 | equal |
| cells that are not single cycles | 0 | equal |
| max Φ_edge | **6** = B(6) | equal |
| max M2 | **4** = n − 2 | equal |
| Φ_edge − 6 histogram | −6: 1,440,436; −5: 597,432; −4: 906,428; −3: 380,032; −2: 152,144; −1: 9,736; 0: 512 | equal |
| M2 − 4 histogram | −4: 2,286,068; −3: 841,700; −2: 346,324; −1: 12,116; 0: 512 | equal |
| U histogram | equal to P419's validation log (×1) | equal |
| U ≥ 5 | 35,764 | equal |

**Second method** (`code/n7check18.py`):
- Python, different cell code, Lemma-1 rows instead of change counting, brute force over all 2^P patterns.
- Run on all 512 equality chirotopes and a random 3,000 of the 35,764 with U ≥ 5: **0 mismatches** in U, P, Φ_edge, M2 and number of patterns.
- The full C run covers every chirotope, so the "20,000 random others" are inside it.

**The equality set:**
- Φ_edge = 6 and M2 = 4 on the **same** 512 chirotopes, all with U = 6 and P = 10.
- **132 orbits** under reversal × global sign.
- **Error E2 (wording):** "η = ι is an edge-rule pattern" (P417 §2, prereg NOTE 1) is true only for η = ι **on the crossing pairs**, extended suitably: Φ_edge = U = 6. Taking η = ι on **all** positive 4-sets gives an edge-rule pattern on only **360 of the 512**.

**Error E3** (P417 §6.2 table, N = 7 row "max certified bound − B(n) = 0"): that 0 comes from the trivial bound U on chirotopes with U = 6. Where an LP is needed (U ≥ 7, 808 chirotopes), the maximum is 5, i.e. −1. This is the same convention P418 flagged at k = 4, 5; the table should say so. Like-for-like, (E_LP) has margin 1 at both N = 7 and N = 8.

## 4. Item 4 — CLAIMS 1 (P416): CONFIRMED

Own code on **all 5** stored candidates (`code/kill18.py`, `logs/kill18_path{0..4}.log`; the prompt asked for path 0). Exact integer determinants throughout.
- **U = 17**, 48 positive 4-sets, 120 cells with ≥ 4 members (all single cycles).
- **Φ_H = 17** by brute force over all 2^17 patterns on the crossing pairs.
  - **4 H-cells**: 012345, 012389, 234567, 345678.
  - **η = ι satisfies all four**, so Φ_H = U. This is the mechanism of 1c, confirmed.
- **Φ_edge = 13:**
  - an integer pattern with X = 13, rechecked by counting cyclic changes on every cell;
  - LP value 13, exact certificate 13, exact rational primal value 13.
- **Exact Φ_true = 13, decided directly** without using the batch-16 inequality:
  - The crossing pattern with X = 17, and all 17 with X = 15, are each refuted by an exact Gordan certificate (nonnegative rational weights, Σ λ η ℓ = 0 checked in Fractions).
  - Of the 136 with X = 13, one (two on path 4) is realised by exact rational heights. On path 0 the flips are at 0123 and 2389, with h logged.
- **P417's 4-row certificate, checked by hand against my own cells** (`kill18_path0.log`):
  - The four rows lie in cells 012389 (−), 013478 (+), 234589 (+) and 345678 (−). In each, the four members sit at positions that alternate in my cyclic order: [0,1,2,3] of 6, [0,1,2,4] of 6, [0,2,3,4] of 5, [0,1,4,5] of 6. So all four are valid Lemma-1 rows.
  - Adding them, n0138 and n3458 cancel and leave:
    −η0123 + η0134 + η0178 − η0189 + η1289 + η2345 − η2389 − η3456 − η3478 + η3489 + η4567 − η5678 ≤ 8.
  - Each coefficient equals ι of that crossing pair (ι listed in the log). So these 12 terms of X are ≤ 8, and the other 5 crossing pairs (0156, 1245, 1267, 2367, 5689) add ≤ 5. **X ≤ 13.** ✓
- **Note (not an error):** the 5 candidates are 5 distinct chirotopes, but only 1–5 triple signs apart out of 120, and the same four rows certify all five (`logs/kill_distinct.log`). The 473 "distinct paths" are one tight cluster from one climb segment, so the five checked paths are not independent witnesses. That does not weaken the kill: one path suffices.
- **NOT CHECKED:** 1a's count of 473 and their second-routine confirmation; 1d's k = 3 sweep.

## 5. Item 5 — CLAIMS 2g and 3c (end-rule violators): CONFIRMED

Own code (`code/viol18.py`, `logs/viol18.log`). Realisation vectors are converted from the logged hex floats to exact Fractions.

| | R-end N = 9 | R-end N = 10 | S-rule N = 10 |
|---|---|---|---|
| chirotope of the vectors = logged string | yes | yes | yes |
| crossing pairs and ι = log | yes | yes | (no list logged) |
| witness on every cell (my extension) | yes | yes | yes (logged smoke point) |
| A, Z | **7, 7** (budget 6) | **8, 8** (budget 7) | **7, 8**; A + Z = **15** > 14 |
| exact LP bound: max min(A, Z) / max A + Z | 7 / 14 | 8 / 16 | 7 / **15** (so ≥ 16 impossible ✓) |
| (V2): LP max-min, exact certificate | 11/2 ≤ 6 | 13/2 ≤ 7 | 6 ≤ 7 |
| M2 (integer, MILP pattern verified) | 5 | 6 | 5 (LP bound 6; the value 5 rests on MILP/bb417) |
| Φ_edge (MILP pattern + exact LP bound) | 10 | 12 | 12 |
| logged Gordan certificate rechecked exactly | yes, 7 weights | yes, 8 weights | yes, 8 weights |

- **(V2) holds exactly on all three.** My exact LP certificate for max over Q of min_l D2_l is below n − 1 in every case, so even (V2_LP) holds there.
- **The Gordan certificates.**
  - Only the crossing signs of the R-end witnesses are logged, and the S certificate belongs to bb417's witness rather than the logged smoke-test point. So I solved for the sign assignments that make Σ λ_S η_S ℓ_S = 0 exactly (2 each, ± a global flip).
  - For each certificate, one assignment agrees with the witness on the crossing sets. With those signs fixed, an edge-rule pattern exists with min(A, Z) = 7 (N = 9) or 8 (N = 10, where it equals my witness on all 8 sets), or with A + Z = 15 (S).
  - So each certificate refutes a genuine violating witness, as claimed.
- **Witnesses vs. true heights (beyond the claim).** On each realisation I enumerated **all** crossing patterns (2^12, 2^18 and 2^16) and kept those breaking the rule. There were 2, 64 and 16. Each was tested for height-realisability: **all are exactly non-realisable** (Gordan certificates; 0 undecided). So **R-end and the S-rule hold for true heights on these three realisations**: the failures are edge-rule-only.
- Note: the logged D2_l at interior l depend on bb417's extension to the chord sets; mine agree on the two R-end witnesses. For the S-rule the logged smoke point gives D2_l = 7, 7, 5, 5, 4, 3, **3**, 8, 8, against the record's 7, 7, 5, 5, 4, 3, **5**, 8, 8 (bb417's witness). Both have A = 7, Z = 8. The record's witness is not logged; reproducibility gap, E6.

## 6. Item 6 — CLAIMS 2e and 3b (game paths, Theorem C): CONFIRMED

Own LP + exact certificates (`code/games18.py`, `logs/games18.log`). Theorem C is built from Add. 28 §4. Each triple sign is computed twice: by a numeric 4×4 determinant and by the closed form 16∏sin. The two agree, with min |det| ≥ 0.014.

| path | U | exact certified bound | parity floor | k² | P417/P418 |
|---|---|---|---|---|---|
| Theorem C k = 3, 4, 5, 6 | 9, 16, 25, 36 | 9, 16, 25, 36 (U = k², no rows) | — | = | agree |
| K6 | 37 | **25** | 25 | 36 | agree |
| game-2 k7 | 53 | **33** | 33 | 49 | agree |
| game-2 k8 | 68 | **137/3** | 44 | 64 | agree |
| s911 | 103 | **71** | 71 | 100 | agree |
| s913 | 128 | **19604/215 ≈ 91.18** (849 s; P417's run did not finish in 600 s) | 90 | 121 | new |

- **s913 is now certified twice:** by the plain LP above (X ≤ 19604/215, so Φ_edge ≤ 90 with parity; `logs/games18_s913.log`), and by an exact 0/1 certificate from 17 disjoint gadgets (§7), X ≤ 94. Both are far below k² = 121.
- So (E_LP), hence (E), holds on s913 too. With P417's eight certificates (four of them rechecked here), **all 9 game paths now have an exact certificate**.

## 7. Item 7 (optional) — toward a general dual

**Data (`code/cert18.py`, `logs/cert18.log`).**
- On the 988 N = 8 chirotopes with U ≥ 11, HiGHS's certificates use 2–7 rows.
- On 627 of them: all multipliers are 1, every non-crossing variable cancels, and every crossing pair is used at most once, with the sign of ι.
- On the kill paths the certificate is exactly two "linked pairs".

**Candidate rule: packing of gadgets.** Two gadget types:
- **A:** one Lemma-1 row whose 4 members are all crossing pairs, with row coefficients = ι. Then η = ι violates it, and those 4 terms of X are ≤ 2.
- **B:** two rows in two cells, each with 3 crossing members (coefficients = ι) and the same non-crossing member with opposite coefficients. Those 6 terms are ≤ 4.

Gadgets with disjoint crossing sets add up: y = 1 on their rows in Lemma 2 gives **X ≤ U − 2·(number of gadgets)**, exactly. Statement:

> **(P_pack)** Every chirotope has ⌈(U − B(n))/2⌉ crossing-disjoint gadgets of types A/B.
> (P_pack) ⟹ (E_LP) ⟹ (E) ⟹ R1\*.

**Test** (`code/pack18.py`, `logs/pack18.log`; maximum packing by ILP, every chosen packing rechecked as an exact certificate). **No failure anywhere:**

| set | needed | max packing |
|---|---|---|
| N = 8, all 28,985 with U ≥ 10 | 1–2 | ≥ need on all; exactly = need (1) on 11 chirotopes with U = 10 |
| kill paths | 1 | 2, type B only (H-cells carry no gadget, consistent with P416's mechanism) |
| 600 sample paths, k = 4, 5, 6 | — | ≥ need on all 600; on paths with U > k², packing bound − k² ≤ −1 |
| K6 | 1 | 5 |
| game-2 k7 | 2 | 9 |
| game-2 k8 | 2 | 10 |
| s911 | 2 | 15 |
| s913 | 4 | 17 → **X ≤ 94** |

- This is evidence only, and the needed packings are small; N = 8 has 11 tight chirotopes.
- It turns (E_LP) into a **purely combinatorial packing statement about local configurations**: 4 alternating crossing pairs in one cell, or two half-alternating triples joined through one non-crossing set. That is what an explicit dual needs.
- **Obstruction to watch:** the LP optimum is sometimes fractional (13/2 on 112 N = 8 chirotopes; thirds and sixths on game-2 k8). So the packing is weaker than LP duality in general. The test that matters is whether it still reaches ⌈(U − B(n))/2⌉ when U − B(n) is large and the LP is tight.

## 8. Item 8 — process

| entry | assessment |
|---|---|
| **Stamp corrections** (batch-17 outcome 17:22 → 17:16; P416 RESULT 17:39 → 17:36) | Honestly logged, with the cause and a rule for the future. Content unchanged. Acceptable. |
| **P416** | Predictions reported as written: (2) FAILED, stated plainly. NOTE 2 (kill follow-up) and NOTE 4 (referee-code cross-check) were written before they ran, with predictions. Good. |
| **P417** | Every post-hoc step (PH1–PH9) is labelled in a NOTE before it runs, with predictions; failed predictions (P7, PH4(b)) are reported. Disclosed deviations: N = 7 run started before the 17:35 limit; walks killed by recompiling bb417 and rerun at half speed; PH1(ii) dropped. |
| **P417 unlabelled smoke test** (S-rule violator) | Disclosed in NOTE 7 and the record. Its finding was re-decided exactly by bb417 and is reproduced exactly here (§5), so the slip does not affect validity. It does bear on the hunt statistics: the S-rule kill did not come from a labelled run. |
| **P418** | Prereg before running; part (d) labelled before running; "max bound − k² = 0" reported as FAILED as worded, with the reason. Good. |
| **P419** | Part A preregistered with predictions, all met. The part-B score change came after a 20-s smoke test but before any part-B run, and is labelled (NOTE 1). Acceptable; part B is not under review. Part A used P417's lp417b.py as its LP tool, disclosed in the prereg; this review supplies the independent LP. |
| **P419 count error** | "6,973,440 prefixes" (E1). |

## 9. Verdicts and errors

| claim | verdict | basis |
|---|---|---|
| 1a (473 paths Φ_H = 17) | NOT CHECKED (count); kill itself CONFIRMED | own Φ_H = 17 on all 5 stored |
| 1b | **CONFIRMED** | own Φ_H 17, Φ_edge 13, exact Φ_true 13 (direct), all 5 |
| 1c | **CONFIRMED** | 4 H-cells, η = ι passes all |
| 1d | NOT CHECKED | — |
| 2a | **CONFIRMED WITH FIXES** (E2) | own exhaustive C + second method |
| 2b Lemma 1 | **CONFIRMED** (proof) | — |
| 2c Lemma 2 | **CONFIRMED** (proof) | — |
| 2d Lemma 3 | **CONFIRMED WITH FIXES** (E5) | — |
| 2e | **CONFIRMED** (items asked) | own certificates; s913 now certified via §7 |
| 2f (walks) | NOT CHECKED | — |
| 2g | **CONFIRMED** | own exact recheck, plus the true-heights result |
| 2h | **CONFIRMED WITH FIXES** (E4) | 4-row certificate checked by hand |
| 3a | CONFIRMED (follows from the Lemma 1 proof) | — |
| 3b | **CONFIRMED** | — |
| 3c | **CONFIRMED** | — |
| 3d | NOT CHECKED | — |
| 4a–4c | **CONFIRMED WITH FIXES** (E1) | own enumerator and LP |
| P419 side result (S_LP) at N = 8 | NOT CHECKED | — |

**Errors.**
- **E1** — P419 record §Part A "Counts" and prereg P419 NOTE 1: "6,973,440 seven-vertex prefixes" should read **1,743,360** (χ(012) = +1). Also CLAIMS 4b: "maps Q to −Q" (Q = −Q; the relevant fact is X(η; −ι) = X(−η; ι)). Nit.
- **E2** — P417 §2 ("η = ι is an edge-rule pattern") and prereg P417 NOTE 1: true for η = ι on the crossing pairs only. On all positive sets it holds for 360 of the 512.
- **E3** — P417 §6.2 first table, N = 7 row: "0" is the trivial-bound convention. The non-trivial maximum is 5 = B(6) − 1. State the convention, as P418 did.
- **E4** — P417 §0 item 3, §4 last bullet and CLAIMS 2h: "cells with exactly three crossing pairs".
  - Two of the four certificate cells, 012389 and 345678, are H-cells with **four** crossing pairs.
  - What the certificate uses are **rows** with 3 crossing members and 1 non-crossing member, joined through that member.
  - The deletion-filter system (012367, 012789, 234567, 234789) is a different 4-cell system, and its "three of the four hold exactly 3" is a statement about that system.
- **E5** — P417 §6.1 Lemma 3, base case: U ≤ 2 at N = 5 needs (L-del) (count part, batch 17). Cite it.
- **E6** — P417 §5.2 / `realise_Sviolator.log`: the logged Gordan certificate refers to bb417's S-witness, which is not logged. The logged smoke point is a different witness: D2 differs at l = 6. The R-end witnesses are logged only on crossing pairs. Reproducible (§5), but the witnesses should be logged in full.
- **E7** — P417 §5.2 "M2 ≤ 5" on the S-violator rests on bb417. The LP certificate gives only ≤ 6, still within budget. Fine as stated, but say which tool decided it.
- **E8** — CLAIMS 1b / P416 "spread over the 473": the 5 checked paths are 5 near-identical chirotopes (Hamming 1–5) and share one certificate. Not independent witnesses. Wording.

## 10. What is PROVED, what is evidence, and the best target

**PROVED.**
- Lemmas 1–3. The chain (V2_LP) ⟹ (E_LP) ⟹ (E) ⟹ R1\*, given batch 16 and (L-del).
- Computer-assisted, exact:
  - (V2) and (E) for every chirotope at N = 7;
  - (E_LP), hence (E), at N = 7 and N = 8, with margin 1 where non-trivial;
  - Φ_H = 17 > 16 on real paths, so (E_H) is false at k = 4;
  - Φ_edge = Φ_true = 13 on the kill paths;
  - R-end and the S-rule are false for edge-rule patterns on real paths at N = 9, 10, but true for heights on those realisations;
  - exact (E_LP) bounds on Theorem C k = 3–6 and on the five game paths recomputed here (K6, game-2 k7 and k8, s911, and s913 with X ≤ 19604/215 ≈ 91.18).

**Evidence only.**
- (V2), (E), (E_LP) and (V2_LP) for N ≥ 9; all walks; (P_pack).

**Best target: (E_LP).**
- It is a single LP per chirotope.
- It has margin ≥ 1 wherever it is non-trivial at N = 7 and 8, with exact certificates up to k = 11.
- P418(d) shows it loses nothing against Φ_edge after parity rounding on 130 stored optima.
- Its certificates look combinatorial: the gadget packing of §7.
- (V2_LP) and (V2) have **zero margin** (Theorem C, the 512-set) and force an η-dependent, sometimes interior, choice of l. That makes them harder to prove, though (V2_LP) would give an induction.
- (E) is weaker than (E_LP), but integer-valued, so duality is not directly available.

**Suggested next step.**
1. Kill-test (P_pack) on LP-scored walks at N = 9–12 (cheap: one ILP per state).
2. If it survives, try to prove it by an explicit gadget construction, e.g. along the rows of Theorem 29.2(c), where the excess over k² must come from.

---
Files: `REPORT-batch18-referee-2026-12-12.md` (this report); `referee-batch18-2026-12-12.zip` (code/, inputs/, logs/, run_all.sh, README.txt).
