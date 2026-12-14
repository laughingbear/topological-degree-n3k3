# P433 — (FB) holds at N ≤ 10 and is FALSE at N = 11, 12, 13; the saturated chirotopes are a signed conic family (free for every k, complete to N = 14), no fractional gap at U = B(n), a closed slack hypothesis C_max, and 8 new table-only gadgets (2026-12-13, 12:17–13:50 PT, Fable 5.2) — UNREVIEWED

**Status: UNREVIEWED. Nothing here has been cold-reviewed.** It builds on Opus' P431/P432 (also unreviewed) only as data: the saturated lists were re-derived here with separate code.

- Brief: `claude/fable-brief-P433-FB-saturation-split-2026-12-13.md`.
- Prereg: `math-lab/g1arch/prereg11.txt`, P433 entry at 12:17, NOTES 1–7, RESULT.
- Archive: `math-lab/p433/p433_code_logs.tar.xz` (code, every log, `jobs433.cmd`, `logs/digest.txt`). Every number below is copied from `logs/digest.txt`, which a cell wrote from the drivers' JSON outputs.
- Where it ran: this session's cloud container (2 cores). Bear's laptop was used for file copies only.
- Code: own `p433lib.py` (new), drivers `fb433.py`, `gap433.py`, `ext433.py`, `lev433.py`, `cmax433.py`, `gad433.py`, `gadall433.py`. The batch-21 referee's `r21lib.py`, `enc21.py`, `gadgets21.py` were copied unchanged and used for the CNF and as a cross-check.
- **Post-hoc:** only T1–T4 were preregistered at 12:17. Everything in NOTES 1–7 was designed after seeing earlier results. NOTE 1 was written about one minute after its run was launched (before any output); cells S2–S6 ran before their note. Both are disclosed in the prereg.

## 0. Headline
1. **(FB) holds at N ≤ 10 (complete, exact) and is FALSE at N = 11, 12 and 13.** There are free chirotopes with a_L = a_R = n − 1 (exact, re-checked with the referee's library; §3.1). On all of them U is far below B(n), so **"free ⟹ U ≤ B(n)" survives**, but the (FB) route to it is dead.
2. **One-sided (FB) is false.** At N = 7 a free chirotope has a_L = n − 1. Two degree statements that would have given "free ⟹ U ≤ B(n)" by a double count are also false (§3.2).
3. **The saturated chirotopes are signed points on a conic.** At N = 2k + 2 the member C_t has its labels around a circle in the order 0, 1, …, 2t, n, n − 1, …, 2t + 1, and label i carries the sign (−1)^i. Explicit vectors: g_i = (−1)^i (1, x_i, x_i²), with x increasing along that order.
4. **Proved (computer-assisted): C_t is free with U = k² for every k ≥ 2 and every t.** The free point is an explicit ±1 rule (§2.2). So saturated chirotopes exist for every k.
5. **Exactly k saturated chirotopes at k = 2, …, 6, all in the family.** N = 6…12 re-derives P431/P432 with separate code (same masks). **N = 14 is new: exactly 6.**
6. **No fractional gap at U = B(n):** at N = 6, 8, 10, 12, 14 (complete), a chirotope with U = B(n) is either free or has Φ ≤ B(n) − 1. This settles the batch-21 E4 point at these sizes.
7. **Rigidity at N = 8, 10 (complete):** Φ(γ) = B(n) only on the family; every other chirotope has Φ ≤ B(n) − 1.
8. **A closed slack hypothesis, C_max:** Φ(γ) + ℓ_e(γ) ≤ B(n) + n − 2 at each end. No failure at N ≤ 8 (complete), on a partial N = 9 run, or on the referee's N = 8 and N = 12 data. Its induction step is proved outside an explicit core case (§2.3). **Not proved.**
9. **Eight new table-only gadgets** on 7 consecutive labels (4 up to mirror image): 6 pairs each, saving exactly 2. None on any other window with 6 or 7 labels (§2.4).
10. **A level driver with local certificates** re-proves (E_LP) at N = 10 with 4,866 solver models and no gadget list (§3.6).

## 1. Definitions
As in the brief: n = N − 1, B = B(n), pairs (i, j), end bands, a_e, ℓ_e, γ_e, free, saturated.

- **Signed conic configuration (C, ε):** a circular order C of the labels and signs ε. χ(a, b, c) = ε_a ε_b ε_c · (orientation of a, b, c on the circle). A 4-set is positive exactly when its signs alternate around the circle.
- **C_t** (N = 2k + 2, 0 ≤ t ≤ k − 1): circular order 0, 1, …, 2t, n, n − 1, …, 2t + 1; ε_i = (−1)^i. Block B = {0, …, 2t}.
- **Arc degree** c_i: the number of crossing pairs containing arc i (arc i joins i − 1 and i). a_L = c_1 + c_2.
- **Band excess** x_e = ℓ_e − (n − 2). **Corner pairs:** (1, n−1), (1, n), (2, n−1), (2, n).
- **Local certificate:** a set W of 6-sets such that the LP restricted to the cells of W saves s_W. Every chirotope that agrees on all triples inside W has Φ ≤ U − s_W, and so does every translate, mirror image and global negation of that pattern. All drivers here block whole classes this way.

## 2. What is proved

### 2.1 The table of C_t is T_t (by hand)
Take a pair (i, j).
- Both arcs in B, or both outside: the four labels are monotone around the circle, so the signs alternate iff j − i is even.
- i ≤ 2t and j ≥ 2t + 2: the circular order is i − 1, i, j, j − 1, so the signs alternate iff j − i is odd.
- The bridging arc (2t, 2t + 1) with an arc on either side: the signs alternate iff j − i is even.

So the table is the checkerboard with the parity flipped on rows i ≤ 2t × columns j ≥ 2t + 2. That block has 2t rows and 2k − 2t columns, so the flip does not change the count: U = k².

### 2.2 Theorem S: C_t is free for every k and t (computer-assisted)
> Let f(S) be the first label of S in the linear order 0, …, 2t, n, …, 2t + 1, and b(S) = |S ∩ B|. Put s = − if b(S) ∈ {1, 2} and s = + otherwise. Then η_S = −(−1)^{f(S)} · s(b(S)) lies in Q(C_t) and equals ι on every crossing set.

*Proof.* Call the type of a 6-set T the pair (|T ∩ B|, the parities of its labels in linear order). The type fixes the label order of T (B ascending, the rest descending, B first), hence the chirotope on T, its positive 4-sets, its cell, ι and η on its 4-subsets. There are at most 7 · 64 = 448 types. All 448 occur at N ≤ 16; the rule passes every row and every crossing set for all t at N = 6, …, 20, with the same global sign, and N = 18, 20 show no new type (`logs/s6_types.log`). ∎

- Checked independently by the exact free test at N = 6…16 (`logs/s3_family.log`).
- For t = 0 this is the lifting to the alternating moment curve in R⁴.
- **Heights:** on random configurations, η_S = sign(Σ_k |λ_k| h_k) for random heights h lies in Q (40 of 40). True heights realising η = ι were found for every C_t at N ≤ 10, but not for some middle t at N ≥ 12 with the integer positions used (`logs/s4_heights.log`). So "Φ_true = k² on C_t" is shown only for t = 0 and the small cases.
- A random signed conic configuration is usually free but not always (`logs/s2_conic_free.log`).

### 2.3 The step for C_max (by hand)
> **C_max(N):** Φ(γ) ≤ B(n) and, at each end e, Φ(γ) + ℓ_e(γ) ≤ B(n) + n − 2.

Let c be the number of crossing corner pairs and κ = c if c ≤ 3, κ = 2 if c = 4 (the four corner pairs are a Lemma-G block).

1. The left band of γ_R is the left band of γ minus the corner pairs, so ℓ_L(γ) ≤ ℓ_L(γ_R) + κ (restrict η to the 4-sets inside 0…n − 2, as in Lemma E).
2. C_max(N − 2) on γ_R gives Φ(γ_R) ≤ B(n − 2) − (x_L + 2 − κ)⁺.
3. Lemma E at R: **Φ(γ) ≤ B(n) + x_R − (x_L + 2 − κ)⁺**, and the mirror statement.

Consequences, given C_max(N − 2):
- **Φ(γ) ≤ B(n)** whenever κ ≤ 2. For κ = 3 it can fail only if x_L, x_R > 0 and |x_L − x_R| < 1.
- **The heavy-end inequality at L** (x_L > 0) holds if x_R ≤ 2 − κ (through R) or x_R ≥ 2x_L + κ − 2 (through L).

So C_max is closed under the step except the core case "both ends heavy": 2 − κ < x_R < 2x_L + κ − 2 for the end L. Unlike (SPLIT), the hypothesis used on the minor is the statement itself. It is a candidate, not a theorem.

### 2.4 Lemma R7: new table-only gadgets on seven consecutive labels
Write "ij" for the pair (a + i, a + j), 0 ≤ a ≤ n − 6.

> If the six pairs of one of
> H1 = {13, 14, 15, 16, 26, 36}, H2 = {13, 14, 16, 25, 26, 36}, H3 = {13, 14, 16, 26, 35, 36}, H4 = {13, 15, 16, 24, 26, 35}
> or of a mirror image (H1′ = {14, 15, 16, 26, 36, 46}, H2′ = {14, 15, 16, 25, 36, 46}, H3′ = {14, 15, 16, 24, 36, 46}, H4′ = {15, 16, 24, 26, 35, 46}) all cross, then Σ ι η ≤ 4 over the six, for every chirotope.

*Proof.* As for R6: the six sets lie in seven consecutive labels, and the restriction of η to that window lies in Q of the restricted chirotope. Every 7-label chirotope with the six pairs crossing was enumerated (20, 10, 24, 14 for H1–H4 and the same for the mirrors), and the exact LP is 4 on each, with two independent libraries (`logs/gad7/`, `logs/g1_gadget_crosscheck.log`). ∎

- These are not single rows: the certificate uses several cells.
- The search is complete for minimal gadgets of up to 7 pairs on every window type with 6 labels (10 types up to mirror) and 7 labels (23 types). It finds exactly the block, the four R6 gadgets and these eight. Control: on (6) and (3,3) it returns exactly the known five and the block, with counts 12, 12, 60, 12, 12.
- **Use:** added to block + R6 packing (each saves 2), they certify 2 of the 84 residual tables at N = 10, 348 of 2,561 at N = 12 and 16 of the 326 at N = 14 (levels 61…50) (`logs/p1_packing.log`). Almost all remaining tables are short by one gadget.

## 3. Exact computations

### 3.1 (FB)
Candidates: a_L, a_R ≥ n − 1, no block or R6 gadget. A class is blocked only with an exact not-free certificate.

| N | mode | solver models | free | undecided | complete |
|---|---|---|---|---|---|
| 7 | all three | 0 | 0 | 0 | yes |
| 8 | one at a time | 223 (U = 9: 218, U = 10: 5) | 0 | 0 | yes |
| 9 | one at a time | 3,000 (all U = 11) | 0 | 0 | yes |
| 10 | classes + symmetry | 3,861 | 0 | 0 | **yes** |
| 11 | classes + symmetry | 180,534 | **128,841** | 0 | no (60-minute cap) |
| 12 | classes + symmetry | 44,194 | **43,952** | 0 | no (15-minute cap; NOTE 7) |
| 13 | classes + symmetry | 16,734 | **16,043** | 0 | no (10-minute cap; NOTE 7) |

- Control: the N = 7, 8, 9 counts equal the referee's logs. Class modes give the same 0 free (13 and 421 models; 11 and 136 with symmetry).
- At N = 10 every class was refuted by propagation, none needed an LP. 3,371 of the 3,861 certificates use all 10 labels, and they involve up to 17 six-sets. So (FB) is not a window statement.
- **Counterexamples to (FB)** (each: 3-term GP holds, exact Φ = U with r21lib and with p433lib; `logs/f2_fb_counterexamples.log`):

  | N | mask | U | a_L, a_R | n − 1 | B(n) |
  |---|---|---|---|---|---|
  | 11 | `0x152ada56cb51aca6954ae556ab5149a572b512b0aa` | 15 | 9, 9 | 9 | 20 |
  | 11 | `0xad4aab554ae5355aab51aa556ae554a8aa3371118` | 18 | 9, 9 | 9 | 20 |
  | 12 | `0x5694ab4b5269a2aa45f42e966fa0bd1699f42e951b1b174951cb91c` | 18 | 10, 10 | 10 | 25 |
  | 13 | `0x34addb6a15d4529525292bd4575a95acdb19c537544e62aaaab2bcd58c1d55daa93ab6c6` | 21 | 11, 11 | 11 | 30 |

  - Every free candidate found has a_L = a_R = n − 1 exactly, with U between 15 and 18 at N = 11, U = 18 at N = 12 and U = 21 at N = 13.
  - On all of them U + a_e ≤ B(n) + n − 2 (27 against 28 at N = 11; 28 against 34; 32 against 40). So the free case of C_max (§2.3) survives where (FB) fails.
  - They are not signed conic configurations (the three tested at N = 11). They are abstract chirotopes; **realisability was not tested.**
  - The runs at N = 11, 12, 13 are searches, not complete enumerations.
- The "minimal counterexample" options (NOTE 3) removed almost nothing (3,861 → 3,123 models at N = 10), so the planned N = 12–14 runs were not made.

### 3.2 Refuted: one-sided (FB) and the degree statements (NOTE 4)
On the family, c_i + c_{i+1} = n − 2 for every i and c_1 + c_n = n − 1. If every free chirotope satisfied (DEG1) c_i + c_{i+1} ≤ n − 2 for all i and (DEG2) c_1 + c_n ≤ n − 1, then 4U ≤ (n − 1)², i.e. U ≤ B(n), with no induction. Both are false (each re-checked with r21lib: 3-term GP holds, exact Φ = U):

| statement | N | mask | U | degrees c_1…c_n |
|---|---|---|---|---|
| (DEG1), i = 1, i.e. (FB) at the left end | 7 | `0x34ae306e2` | 5 | 2, 3, 0, 2, 1, 2 (a_L = 5 = n − 1, a_R = 3) |
| (DEG2) | 7 | `0x2873e308a` | 6 = B(6) | 3, 1, 2, 2, 0, 4 |
| (DEG1), i = 2 | 8 | `0x6b3599d4caccda` | 7 | 2, 2, 4, 0, 2, 1, 3 |

(DEG1) for the middle arcs (i = 3 at N = 7, 8) has no candidate at all. The runs for larger N were cancelled once the statements were refuted.

### 3.3 Saturated chirotopes and the gap at U = B(n) (T2c, NOTE 1)
All gadget-free chirotopes with U = B(n). A class is blocked when its local certificate saves ≥ 1.

| N | k | solver models | free | saving in (0, 1) | undecided | time |
|---|---|---|---|---|---|---|
| 6 | 2 | 4 | 2 | 0 | 0 | 0.0 s |
| 8 | 3 | 63 | 3 | 0 | 0 | 0.2 s |
| 10 | 4 | 270 | 4 | 0 | 0 | 2.2 s |
| 12 | 5 | 1,571 | 5 | 0 | 0 | 58.8 s |
| 14 | 6 | 4,093 | **6** | 0 | 0 | 2,732 s |

- At N = 6…12 the free lists equal Opus' masks; at every N they equal {C_t}.
- At N = 14 the six masks have tables T_0, …, T_5. The referee's LP returns Φ = 36 exactly on four of them and no exact value on two (its rounding did not close); §2.2 certifies all six.
- So for k ≤ 6: **the saturated chirotopes are exactly C_0, …, C_{k−1}**, and a chirotope with U = B(n) that is not free saves at least 1.

### 3.4 The U = B(n) + 1 step (T2b)
Every chirotope whose left end minor is ±C_t on N − 2 labels and whose left band has exactly n − 1 pairs.

| N | t | chirotopes | free | max Φ | (SPLIT) fails at L | (SPLIT) fails at both ends | min margin |
|---|---|---|---|---|---|---|---|
| 8 | 0, 1, 2 | 2, 39, 2 | 0 | 8 | 0, 12, 0 | 0 | 1 |
| 10 | 0, 1, 2, 3 | 3, 599, 184, 3 | 0 | 15 | 0, 12, 79, 0 | 0 | 1 |
| 12 | 0, 1, 2, 3, 4 | 4, 5,337, 3,272, 596, 4 | 0 | 24 | 0, 12, 79, 272, 0 | 0 | 1 |
| 14 | 0 and 5 only | 5, 5 | 0 | 35 | 0, 0 | 0 | 1 |

- **No such extension is free, and Φ ≤ B(n) − 1 on all of them.** Where (SPLIT) fails at L (ℓ_L = n − 1 over a saturated minor) it holds at R.
- The right end is the mirror image: the mirror of C_t is C_{k−t} (C_0 is its own mirror).
- N = 14, t = 1…4 were not run (deviation; they have thousands of extensions).

**What the U = B(n) + 1 step is, exactly.** Let U = B(n) + 1 and a_e = n − 1, so U(γ_e) = B(n − 2).
- If γ_e is not saturated, §3.3 gives Φ(γ_e) ≤ B(n − 2) − 1, and (SPLIT) holds at e. This is the "saving of at least 1" that E4 asked for.
- If γ_e is saturated, it is ±C_t, and the table above gives Φ(γ) ≤ B(n) − 1 directly.

So this case of (E_LP) at N follows from the classification and the gap at N − 2 plus the extension check at N. That is complete for N ≤ 12 and for the two outer members at N = 14. The case a_L, a_R ≥ n is not covered by it.

### 3.5 C_max (NOTE 6) and other slack candidates (NOTES 2, 5)
- **C_max, complete:** N = 6, 7, 8: 0 violations (57, 267, 1,666 solver models). N = 9: stopped at the 30-minute cap after 130,190 models, 0 violations, **not complete**. N = 10 was cancelled.
- **Referee's data:** C_min, C_avg and C_max have no failure on all 28,985 N = 8 chirotopes with U ≥ 10 nor on the 6,911 + 1,058 N = 12 chirotopes; the smallest margin B − s − Φ is 1.
- **Tight cases exist:** the free N = 7 chirotope `0x34ae306e2` has Φ + ℓ_L = 5 + 5 = B(6) + 4.
- **Rigidity** (s = 1 off the family): at N = 8 the chirotopes with U ≥ 9 and Φ > 8 are exactly the 3 saturated ones; at N = 10 those with U ≥ 16 and Φ > 15 are exactly the 4. Since Φ ≤ U, this gives Φ ≤ B(n) − 1 off the family at N = 8, 10.
- Dead by algebra: no slack that depends on U alone, and no sum x_L⁺ + x_R⁺, can be closed under Lemma E.

### 3.6 A level driver with local certificates (NOTE 2)
`lev433.py`: levels u = max U, …, τ + 1; each model gets an exact LP; the model's class is blocked by the smallest prefix of its dual's cells whose restricted LP saves ≥ u − τ, with translates, mirrors and negations; clauses carry to lower levels.

| N | τ | solver models | clauses | violations | time (2 shared cores) |
|---|---|---|---|---|---|
| 8 | B = 9 | 130 | 692 | 0 | 2.1 s |
| 10 | B = 16 | 4,866 | 28,970 | 0 | 159 s |
| 8 | B − 1 | 306 | 1,656 | 3 (the saturated) | 4.5 s |
| 10 | B − 1 | 19,736 | 103,154 | 4 (the saturated) | 669 s |

This re-proves (E_LP) at N = 8, 10 with no gadget list and no table enumeration (every certificate is an exact local LP). N = 11, 12 were not run (no free core). The same class blocking did the N = 14 enumeration of §3.3.

## 4. Status against the brief
1. **(FB):** true at N ≤ 10 (exact), **false at N = 11, 12, 13** (exact counterexamples). "Free ⟹ U ≤ B(n)" survives on every counterexample; its free-case replacement is C_max: U + a_e ≤ B(n) + n − 2 at each end.
2. **Saturated chirotopes:** described (signed conic family), proved free for every k, shown to be all of them for k ≤ 6. "Exactly these for every k" is not proved. The U = B(n) + 1 step is reduced as in §3.4.
3. **Inductive form of (SPLIT):** candidate C_max, with its step proved outside a core case; no complete induction.
4. **Gadgets:** eight new ones on 7 labels; windows of 8 labels were not searched.
5. **Exact counterexamples reported:** (FB) at N = 11, 12, 13; one-sided (FB), (DEG1), (DEG2) at N = 7, 8.

## 5. Predictions
| | prediction | outcome |
|---|---|---|
| T1 | control passes (90 %) | met |
| T1 | (FB) at N = 10 (90 %), N = 11 (85 %) | met; **failed** ((FB) is false at N = 11) |
| T1 | N = 12 completes within the cap (30 %) | not run |
| T2a | T_0 is the alternating chirotope (95 %) | met |
| T2a | every saturated chirotope is signed-conic (55 %); formula valid at N = 14, 16 (50 %) | met; met |
| T2b | none free (90 %); Φ ≤ B(n) (90 %); (SPLIT) through the other end (70 %) | met; met; met (N = 14 only for t = 0, 5) |
| T2c | no value in (B − 1, B) at N = 8 (60 %), N = 10 (50 %) | met; met (complete, not a sample) |
| T3 | no candidate with a proved step (90 %); one survives all data (40 %) | met; met (C_max; N = 9 partial) |
| T4 | control (85 %); a new gadget on 7 labels (40 %) | met; met |
| NOTE 1 | N = 12: exactly the 5, no gap (75 %) | met |
| NOTE 1 | N = 14 completes (35 %); exactly 6, all C_t (70 %); no gap (60 %) | met; met; met |
| NOTE 2 | controls (85 %); N = 10 in < 5 min (70 %); H_rig at N = 10 (60 %) | met; met; met |
| NOTE 2 | N = 12 runs | not run |
| NOTE 3 | N = 11 and larger by minimal counterexample | not run (the options did not help) |
| NOTE 4 | one-sided (FB) fails at N ≤ 10 (60 %) | met (N = 7) |
| NOTE 4 | (DEG1) for all i (25 %); (DEG2) (50 %) | **failed**; **failed** |
| NOTE 5 | control (85 %); ≥ 10 % of the N = 12 residue (45 %); ≥ 1 table at N = 14 (60 %) | met; met (348 of 2,561); met |
| NOTE 5 | C_max fails (80 %); C_min holds (55 %); C_avg holds (35 %) | **failed** (it holds); met; met |
| NOTE 7 | a free candidate at N = 13 (70 %); at N = 12 (40 %) | met; met |
| NOTE 6 | C_max at N ≤ 8 (65 %); at N = 9, 10 (50 %); tight cases (90 %) | met; undecided (N = 9 partial, N = 10 not run); met |

## 6. Process notes and limits
- **Deviations:** T2b at N = 14 only for t = 0, 5. T2c was run complete at N = 10, 12, 14 instead of a sample. The N = 11, 12 level runs, the N = 12 (FB) run and the 8-label gadget search were not made. Two (DEG) launches and the C_max N = 10 run were cancelled (each said in a NOTE or here).
- **Disclosures:** NOTE 1 was written about a minute after its run started. Cells S2–S6 ran before NOTES 1 and 3 labelled them.
- **Not checked independently:** class blocking itself (its soundness is the argument in §1; the N ≤ 12 saturated lists, the N = 8, 9 (FB) counts and the (E_LP) re-proofs agree with earlier independent results). The N = 14 saturated count rests on it alone.
- The CNF uses the 3-term GP relations only (a superset of the chirotopes, the safe direction for "none exists"). The family C_t is realisable (explicit vectors); the (FB) and (DEG) counterexamples are abstract chirotopes whose realisability was not tested.
- No pushes, no emails, no addendum edits. Nothing was run on the laptop.

## 7. Plain summary and suggested next step
**Plain summary.**
- The referee's first target, (FB), is true for every sign pattern on up to 10 points but **false on 11, 12 and 13 points**: exact counterexamples were found. The statement it was meant to prove ("a pattern that loses nothing has at most k² crossings") is not harmed by them, but it needs another route.
- The handful of patterns that reach the limit k² exactly now have a simple description: points on a circle with alternating signs, the path running up one stretch and back down the other. That description works for every k, and for up to 14 points the computer shows there are no others.
- At the limit there is nothing "in between": a pattern with exactly k² crossings either loses nothing or loses at least 1. That removes one of the referee's worries about the hardest step.
- A new candidate for the induction, C_max, survived every test and its step is proved except when both ends are heavy at once.
- Eight new always-true saving patterns on seven neighbouring points were found; they settle about one in seven of the leftover hard tables at 12 points.

**Suggested next step.**
1. **Cold review of this round**, above all §3.1 (the (FB) counterexamples), §2.2 (the family is free for every k), §3.3 at N = 14 (class blocking is the only support), §2.3 (the C_max step) and §2.4 (Lemma R7).
2. **For the N = 14 computation (Opus P434):** put the eight R7 gadgets in the level clauses, and consider class blocking with local LP certificates plus translation and mirror symmetry; it did N = 10 in 4,866 models and the whole N = 14 saturated level in 46 minutes on two shared cores.
3. **Proof route:** attack the core case of C_max (both ends heavy, three corner pairs). First finish the exact C_max check at N = 9, 10 on free cores. The family's rigidity (Φ = B(n) only on C_t, next value B(n) − 1) suggests a stability statement: describe the chirotopes with Φ = B(n) − 1.
4. **Drop (FB).** Test whether its counterexamples are realisable (as P431 did for (D-end)); if only non-realisable chirotopes break it, (FB) could still hold for real paths. Replace it by the free case of C_max, U + a_e ≤ B(n) + n − 2, which holds on every counterexample found.
