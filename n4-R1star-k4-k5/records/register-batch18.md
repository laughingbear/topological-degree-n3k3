# Batch 18 cold review — outcome register (P416, P417, P418, P419 part A; 2026-12-12, 19:42 PT, Opus 5.5)

This register wins over the P416, P417, P418 and P419 records.
- Report: `claude/results/topdeg-batch18-coldreview-REPORT-2026-12-12.md` (= `math-lab/REPORT-batch18-referee-2026-12-12.md`, SHA256 75c58346…55a8). In this package: `context/batch18-referee-REPORT.md`.
- Referee code and logs: `math-lab/referee-batch18-2026-12-12.zip` (042b2590…7a59), unpacked in `math-lab/referee-batch18/`. In this package: `tree/referee-batch18/`.
- Package reviewed: `batch18-review-2026-12-12-pkg.zip` (af28d6fd…905d).

## 0. Headline
- **Nothing refuted.** Every number the referee rechecked reproduces exactly, with own code throughout.
- **Lemmas 1–3 are proved**, so **(V2_LP) ⟹ (E_LP) ⟹ (E) ⟹ R1\*** is a proved chain of implications. It rests on batch 16 (Φ_true ≤ Φ_edge) and the count part of (L-del) (batch 17, used for the base case N = 5).
- **(E_LP), hence (E), is PROVED for every chirotope on 7 and 8 labels.** This is computer-assisted and exact: two independent enumerations agree as sets, and two independent LP codes give exact certificates. The margin is ≥ 1 wherever the bound is non-trivial, at both N = 7 and N = 8.
- **New from the referee:**
  1. **A gadget-packing dual.** It certifies (E_LP)-strength bounds on everything tested.
  2. **s913 is now certified** (X ≤ 19604/215 ≈ 91.18 by the plain LP; ≤ 94 by packing), so all 9 game paths have exact certificates.
  3. **R-end and the S-rule hold for true heights** on all three violator realisations.

## 1. PROVED
- **Lemma 1:** ≤ 2 cyclic sign changes ⟺ all 4-term rows hold.
- **Lemma 2:** the exact certificate bound.
- **Lemma 3:** the minor's cells and rows are a subset of γ's; D2_l is an identity by definition; B(n) − B(n−2) = n − 2; the base cases N = 4, 5 (N = 5 via (L-del)).
- **Exhaustive, exact:**
  - (V2) and (E) for all 3,486,720 chirotopes on 7 labels (own C), with the 512-chirotope equality set (132 orbits) reproduced;
  - (E_LP) at N = 7 (non-trivial max 5 = B(6) − 1);
  - **(E_LP) at N = 8**: the same 28,985 chirotopes with U ≥ 10, and max certified bound 8 = B(7) − 1. On all of them an exact rational point attains the bound.
- **P416:** on all 5 kill paths, own Φ_H = 17 (4 H-cells; η = ι passes them), Φ_edge = 13, and **exact Φ_true = 13 decided directly** (Gordan certificates for X = 17 and 15; exact heights at X = 13). P417's 4-row certificate was checked by hand.
- **Violators:** R-end at N = 9, 10 and the S-rule at N = 10 are false for edge-rule patterns, all reproduced exactly. **(V2) and even (V2_LP) hold on them.** For true heights, every violating crossing pattern on those realisations is exactly non-realisable, so R-end and the S-rule hold for heights there.
- **Certificates:** Theorem C k = 3–6; K6 25; game-2 k7 33; game-2 k8 137/3; s911 71; **s913 19604/215** (new).

## 2. Evidence only
- (V2), (E), (E_LP) and (V2_LP) for N ≥ 9; all walks.
- **(P_pack)** (new, §3 below).
- Not checked by the referee: P416's 473 count, the k = 3 sweep, P417's walks, P418(d), and (S_LP) at N = 8.

## 3. The referee's candidate dual: gadget packing
- **Gadget A:** one Lemma-1 row whose 4 members are crossing pairs, with row coefficients equal to ι. Those 4 terms of X are ≤ 2.
- **Gadget B:** two rows in two cells, each with 3 crossing members (coefficients ι), sharing one non-crossing member with opposite coefficients. Those 6 terms are ≤ 4. The kill paths use two of these.
- Crossing-disjoint gadgets add up, so X ≤ U − 2·(number of gadgets).
- **(P_pack):** every chirotope has ⌈(U − B(n))/2⌉ crossing-disjoint gadgets. (P_pack) ⟹ (E_LP) ⟹ (E) ⟹ R1\*.
- **Tested with no failure:** all 28,985 N = 8 chirotopes (exactly tight on 11), the kill paths, all 600 samples, and the game paths (s913: 17 gadgets, X ≤ 94).
- **Caution:** the LP optimum is sometimes fractional (13/2, thirds, sixths), so packing is weaker than LP duality in general.

## 4. Errors (correction headers added)
- **E1** (P419 record, NOTE 1): "6,973,440 seven-vertex prefixes" should read **1,743,360**. Each of the four parts printed the full prefix total and the four were added. Also a nit in CLAIMS 4b: Q = −Q already; the relevant fact is X(η; −ι) = X(−η; ι).
- **E2** (P417 §2, NOTE 1): "η = ι is an edge-rule pattern" holds for η = ι on the crossing pairs (suitably extended). On all positive sets it holds for only 360 of the 512.
- **E3** (P417 §6.2, N = 7 row): the "0" is the trivial-bound convention. The non-trivial max is 5 = B(6) − 1.
- **E4** (P417 §0.3, §4; CLAIMS 2h): the certificate uses *rows* with 3 crossing members and 1 non-crossing member, joined through it. Two of its cells are H-cells with four crossing pairs.
- **E5** (P417 Lemma 3): the base case N = 5 needs (L-del)'s count part. Cite it.
- **E6** (P417 §5.2): the S-witness that the Gordan certificate refers to is not logged; the logged smoke point differs at l = 6. The R-end witnesses are logged only on crossing pairs.
- **E7** (P417 §5.2): "M2 ≤ 5" on the S-violator rests on bb417. The LP gives ≤ 6.
- **E8** (P416, CLAIMS 1b): the 5 checked paths are near-identical (Hamming distance 1–5, one shared certificate). They are not independent witnesses, though one suffices.

## 5. What this changes
- **Target: (E_LP)**, with (P_pack) as the concrete combinatorial form of its dual. (V2_LP) and (V2) have zero margin and need an η-dependent, sometimes interior, l.
- **Next (referee):**
  1. Kill-test (P_pack) on LP-scored walks at N = 9–12 (one ILP per state).
  2. If it survives, try to prove it by an explicit gadget construction, e.g. along the rows of Theorem 29.2(c).
- P419 part B (real-path LP climbs at k = 5, 6) is still running. It goes to batch 19.
