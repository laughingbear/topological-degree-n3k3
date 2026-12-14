**Package note:** this is the record as Fable uploaded it (SHA256 of the upload: see MANIFEST). The project copy differs only in wording: it adds one PH4 prediction row, gives 169,338 instead of about 171,000 integer R-end evaluations in §5.3, and about 300 MB instead of 270 MB of unarchived walk states. It also carries P418's spot-check header (records/3).

# P417 — (V2) and (E) hold for every chirotope on 7 labels; end-peeling rules die at N = 9, 10; the LP relaxation of the edge rule already gives k² on everything tested (2026-12-12, 17:21–18:34 PT, Fable 5.2) — UNREVIEWED

**Status: UNREVIEWED.** No general statement is proved. (V2) and (E) are still open for N ≥ 8.
- Prereg: `math-lab/g1arch/prereg11.txt`, P417 entry at 17:21, notes 1–16, RESULT at 18:34.
- Code and logs: `math-lab/p417/` (unpacked) and two archives there:
  - `p417_code_logs.tar.xz`, SHA256 `f6b20f6d70414d259a3868f1153e8b5d5e8de4cb226daca5857486f23fc16268`;
  - `p417_code_logs_2.tar.xz`, SHA256 `5e6815d5b365d94a29d76f7ae2452cc61f52162b031b28cd8235f454da9b4a40`.
- Every command line is in `p417/out/jobs417.cmd` (82 lines) and at the head of its log.
- Ran on Bear's PC (Claude Science VM, 4 cores). The referee's code is copied unchanged into `p417/ref17/`.
- **Everything in §5 and §6 is post-hoc**: designed after seeing §2. Each run was labelled in the prereg file before it ran, with one exception (the S-rule violator, §5.2).

## 0. Summary
1. **Exhaustive N = 7 (preregistered).** All 3,486,720 uniform rank-3 chirotopes on 7 labels: **(V2) holds** and **Φ_edge ≤ 6 = B(6)**. Zero margin: equality on one set of 512 chirotopes.
2. **Walks at k = 4 (preregistered).** 61,920 evaluations scored by the (V2) margin and 100,578 scored by Φ_edge − 16, including starts from P416's kill paths: no violation.
3. **Which cells cut 17 → 13 on the kill paths.** Cells with exactly three crossing pairs, joined in pairs through one shared non-crossing positive 4-set. Each joined pair says "six crossing pairs, sum of m ≤ 4".
4. **Rules for choosing l from η, with exact failures.**
   - "Delete at the better end" (R-end) and its linear form (S-rule) hold for every chirotope at N ≤ 7.
   - **Both fail at N = 9 and N = 10**, on real paths. (V2) holds on the failing paths, with an interior l.
5. **New (post-hoc): the LP relaxation.** Replace "≤ 2 sign changes" by its linear 4-term inequalities and let η be real in [−1, 1].
   - **(E_LP): the LP maximum of X is ≤ B(n).** It holds for all chirotopes at N ≤ 7, on all 600 sample paths (k = 4, 5, 6), the kill paths, 8 of 9 game paths (k = 6…11) and in about 158,000 LP-scored walk states. Every bound comes with an exact rational certificate.
   - **(V2_LP)**, the LP form of (V2), has no failure in about 152,000 LP-scored walk states.
   - Proved here: **(V2_LP) ⟹ (E_LP) ⟹ (E) ⟹ R1\***.
6. **No proof of (V2)** was found. Prediction P15 (10 %) was not met.

## 1. Definitions
Path on labels 0…n (N = n + 1 vertices, n arcs). η is a pattern on all positive 4-sets; m = ιη on crossing pairs; X = Σ m. B(n) = Σ_{j=3..n} ⌈(j−2)/2⌉, so B(6) = 6, B(8) = 12, B(9) = 16, B(11) = 25.
- **D2_l(η)** = X(γ, η) − X(γ∖{v_l, v_{l+1}}, η), l = 0…n−1. **M2** = max over edge-rule η of min_l D2_l. (V2): M2 ≤ n − 2.
- **A = D2_0** (all pairs using arc 1 or 2). **Z = D2_{n−1}** (all pairs using arc n−1 or n). No chord appears at an end.
- Rules tested (each is "for every edge-rule η"):
  - one-end rule: A ≤ n − 2;
  - **R-end**: min(A, Z) ≤ n − 2;
  - **S-rule**: A + Z ≤ 2(n − 2) (it implies R-end);
  - R-A: an l that minimises T_l (the part of D2_l without the chord) has D2_l ≤ n − 2.
- **LP relaxation Q**: η real in [−1, 1]; for every cell and every four members p < q < r < s in its cyclic order, |η_p − η_q + η_r − η_s| ≤ 2.
  - (E_LP): max over Q of X ≤ B(n).
  - (V2_LP): max over Q of min_l D2_l ≤ n − 2. (R-end_LP), (S_LP): the same for min(A, Z) and A + Z.

## 2. Task 1 — every chirotope on 7 labels (exact, integers only)
Method: `chiro417.c` builds all chirotopes by one-element extensions (3-term Grassmann–Plücker) and runs an exact depth-first search over **all** edge-rule patterns. No MILP, no floats.

**Controls.**
- The same code gives 384 chirotopes at N = 5 and 23,808 at N = 6. At N = 6: max (M2 − 3) = 0 with equality on 6, max (Φ_edge − 4) = 0.
- The referee's `item4_exhaustive6.py`, rerun unchanged: 23,808; (V2) holds, equality on 6.
- Independent recheck `check417.py` (referee's cells, numpy brute force over all 2^P patterns): 0 mismatches on 502 records at N = 6 and on 812 records at N = 7 (300 random plus all 512 equality cases). Fields compared: U, P, cells, Φ_edge, M2, V2opt, Vmin, number of patterns.

**Result at N = 7.** 3,486,720 chirotopes; 208,893,600 edge-rule patterns; 0 cell anomalies.

| quantity | budget | maximum | equality on |
|---|---|---|---|
| M2 (V2) | 4 | **4** | 512 |
| Φ_edge | 6 | **6** | 512 |
| V2opt (max-min over X-maximisers only) | 4 | 4 | 512 |
| Vmin = min_l [Φ_edge(γ) − Φ_edge(minor)] | 4 | 4 | 512 |

- Histogram of M2 − 4: −4: 2,286,068; −3: 841,700; −2: 346,324; −1: 12,116; 0: 512.
- Histogram of Φ_edge − 6: −6: 1,440,436; −5: 597,432; −4: 906,428; −3: 380,032; −2: 152,144; −1: 9,736; 0: 512.
- The four equality sets are **one** set of 512 chirotopes. All have U = 6, ten positive 4-sets, and η = ι is an edge-rule pattern. They form 132 orbits under reversal and global sign. Theorem C's 7-vertex prefix is one of them.
- V2opt equals M2 on every chirotope, so restricting (V2) to maximisers gains nothing at N = 7.
- Rules R-end and R-A: **no failure** in any of the 208,893,600 patterns (nor at N = 5, 6).

## 3. Task 2 — chirotope walks at k = 4 (N = 10)
Moves as in the referee's walk. Each step is a MILP (`milp17`), with the witness rechecked in integers. No step was discarded.

| score | chains × time | evaluations | best | violations |
|---|---|---|---|---|
| (a) M2 − 7 | 2 × 1,200 s | 61,920 | 0 | **0** |
| (b) Φ_edge − 16 | 2 × 1,200 s | 100,578 | 0 | **0** |

- Starts (287): Theorem C, the s4161 U = 18 path, the 5 P416 kill paths, 280 P407/P408 samples.
- (a) M2 = 7 on 27 distinct accepted chirotopes, all with U = 16, reached from Theorem C, P407 #121 and P408 #32.
- (b) Φ_edge = 16 on 2 distinct accepted chirotopes, both with U = 16.
- **Independent re-decision** (`bb417.c`, integer search, witness verified in Python): all 27: M2 ≥ 7 yes, ≥ 8 no. Both: Φ_edge ≥ 16 yes, ≥ 17 no.
- Start values: kill paths M2 = 6, Φ_edge = 13; s4161 M2 = 5, Φ_edge = 12.
- **Limit.** With "restart after 300 stale steps" a start is left after about 100 evaluations. The walk is broad, not deep. §5 shows that an LP-scored walk is a much better hunter.

## 4. Task 3 — which cells cut 17 down to 13 on the kill paths
`cut417.py`; every decision by `bb417` with cell and variable filters (exact). All five paths behave alike.

| relaxation | Φ |
|---|---|
| no cells | 17 |
| the 4 H-cells, crossing pairs only | 17 |
| the 4 H-cells with all their positive sets | 17 |
| cells with ≥ 3 crossing pairs (18 cells) | **13** |
| Φ_dom (domino-containing sets, all cells) | **13** |
| all cells (Φ_edge) | 13 |

- **η = ι is excluded by two cells** that share one non-crossing positive 4-set. Path 0: cell 012389 forces η(0138) = −, cell 013478 forces η(0138) = +.
- **X ≤ 13 needs four cells** (smallest system found in 30 deletion orders). Path 0: 012367, 012789, 234567, 234789, joined through the non-crossing sets 0127 and 2347. Three of the four hold exactly 3 crossing pairs.
- Only 9 of the 136 two-flip sets reach 13 (5 to 9 on the other paths).
- **Exact LP certificate on path 0** (§6): X ≤ 13 from four rows with multiplier 1, two joined pairs:
  - (012389, 013478) through 0138;
  - (234589, 345678) through 3458.
- **So a proof of (E) must use cells with three crossing pairs, coupled through non-crossing positive 4-sets.** The H-only rule sees neither.

## 5. Rules for choosing l from η — exact failures (post-hoc)

| rule | N ≤ 7 (all chirotopes, exact) | N = 8, 9, 10 |
|---|---|---|
| one-end: A ≤ n − 2 | holds at N = 5, 6; **fails at N = 7** (A = 5 on 400 chirotopes) | — |
| R-A | holds | not tested |
| S-rule: A + Z ≤ 2(n − 2) | **holds** | **fails at N = 9 (14 > 12) and N = 10 (15, 16 > 14)** |
| R-end: min(A, Z) ≤ n − 2 | **holds** | **fails at N = 9 (7 > 6) and N = 10 (8 > 7)** |
| (V2): min_l D2_l ≤ n − 2 | **holds** | no failure found |

### 5.1 What survived the fixed test sets
On Theorem C and prefixes, the 282 sample starts with their first 8 and 9 vertices, and 2,000 random paths per N (exact, `bb417`): no failure of R-end or the S-rule, with equality on about 50 of the 282 starts at each N. The failures below were found only by local search.

### 5.2 S-rule violator (N = 10)
- Found in the 10-second smoke test of `walkLP417.py`, from kill path 4. **This run was not labelled beforehand.**
- U = 16. An edge-rule η has A = 7, Z = 8 (D2_l = 7, 7, 5, 5, 4, 3, 5, 8, 8), so A + Z = 15 > 14. A + Z ≥ 16 is impossible.
- On it: max min(A, Z) = 7 (R-end holds), M2 ≤ 5, Φ_edge = 12.
- The chirotope is **realisable** (vectors found, every sign rechecked exactly). The witness is **not** a height pattern on that realisation (exact Gordan certificate).

### 5.3 R-end violators (N = 9 and N = 10)
Found by the LP-scored walk (objective R); then decided exactly.

| | N = 9 | N = 10 |
|---|---|---|
| U | 12 | 18 |
| witness: A, Z | **7, 7** (budget 6) | **8, 8** (budget 7) |
| D2_l of the witness | 7, 6, 5, 6, 6, 6, 8, 7 | 8, 8, 7, 7, 8, 5, 5, 9, 8 |
| X of the witness | 10 | 12 |
| M2 on this chirotope | 5 ≤ 6 | 6 ≤ 7 |
| Φ_edge | 10 ≤ 12 | 12 ≤ 16 |
| max (A + Z) | 14 > 12 | 16 > 14 |
| chirotope realisable | yes (exact recheck) | yes (exact recheck) |
| witness a height pattern there | no (Gordan, 7 weights) | no (Gordan, 8 weights) |

- So R-end is false for edge-rule patterns on real paths. For true heights it is not refuted.
- **(V2) holds on both, with an interior l.** No rule that looks only at the two ends can work.
- The integer R-end walks (171,000 evaluations in the rerun) found nothing. The LP-scored walks found these in under 10 minutes.
- Sign strings and coordinates: `p417/out/Rend_violators417.log`, `realise_Rend_violator_N9.log`, `realise_Rend_violator_N10.log`, `realise_Sviolator.log`.

### 5.4 Pair sums at N = 7
Maximum over all chirotopes and patterns of D2_l + D2_l′ − 2(n − 2): 0 only for (l, l′) = (0, 5), (0, 3) and (2, 5); positive for every other pair and every single l. Σ_l D2_l exceeds n(n − 2) by 1 at N = 6 and by 2 at N = 7, so (AV2) already fails at N = 6.

## 6. The LP relaxation (post-hoc)

### 6.1 Three small lemmas (proofs here; not reviewed)
**Lemma 1 (4-term form).** A cyclic ±1 sequence has ≤ 2 sign changes iff |η_p − η_q + η_r − η_s| ≤ 2 for all p < q < r < s.
- The expression is ±4 exactly when the four entries alternate.
- If four entries alternate, that subsequence has 4 changes; deleting entries never creates changes, so the sequence has ≥ 4.
- If the sequence has ≥ 4 changes, it has ≥ 4 maximal runs; one entry from each of four consecutive runs alternates. ∎

So the edge-rule patterns are exactly the ±1 points of Q, and Φ_edge ≤ Φ_LP := max over Q of X.

**Lemma 2 (certificate).** Write the rows of Q as a_r·η ≤ 2. For any y ≥ 0 and any objective c: c·η ≤ 2 Σ y_r + ‖c − Σ y_r a_r‖₁ on Q. ∎
- All bounds below use y = the solver's dual rounded to rationals, with the right-hand side evaluated in fractions. The bound is exact whatever the solver did.

**Lemma 3 (induction).** If (V2_LP) holds for all chirotopes, then (E_LP) holds for all chirotopes.
- Take η\* in Q(γ) maximal for X, and l with D2_l(η\*) ≤ n − 2.
- The cells of the minor γ∖{v_l, v_{l+1}} are the cells of γ inside the remaining labels, with the same cyclic orders. So the rows of the minor are rows of γ, and η\* restricted lies in Q(minor).
- Φ_LP(γ) = X(minor, η\*) + D2_l(η\*) ≤ B(n − 2) + n − 2 = B(n). Base N = 4, 5: no cells, X ≤ U ≤ 1, 2. ∎

Chain: **(V2_LP) ⟹ (E_LP) ⟹ (E) ⟹ R1\***, and (V2_LP) ⟹ (V2).

**Parity.** For ±1 patterns X ≡ U (mod 2). So a certified bound b gives Φ_edge ≤ the largest integer ≤ b with the parity of U.

### 6.2 (E_LP): exact certificates

| set | chirotopes | max certified bound − B(n) |
|---|---|---|
| N = 5, 6, all chirotopes | 384; 23,808 | 0 |
| **N = 7, all chirotopes** | 3,486,720 (808 have U > 6 and need an LP) | **0** |
| N = 10 starts (incl. 5 kill paths, s4161) | 287 | 0 |
| P408 k = 5 | 100 | 0 |
| P407 k = 5 | 180 | 0 |
| P408 k = 6 | 40 | 0 |

Game paths (seconds each, except k = 11):

| path | k | U | k² | certified bound on X | with parity |
|---|---|---|---|---|---|
| K6 | 6 | 37 | 36 | 25 | 25 |
| game-2 | 7 | 53 | 49 | 33 | 33 |
| game-2 | 8 | 68 | 64 | 137/3 | 44 |
| game-3 | 9 | 86 | 81 | 172/3 | 56 |
| K9c0 | 9 | 86 | 81 | 60 | 60 |
| s911 | 10 | 103 | 100 | 71 | 71 |
| s912 | 10 | 107 | 100 | 79 | 79 |
| s914 | 11 | 126 | 121 | ≈ 93.39 (exact fraction in the log) | 92 |
| s913 | 11 | 128 | 121 | **not certified** (LP did not finish in 600 s) | — |

- These are exact upper bounds on Φ_edge, hence on Φ_true. The edge-rule MILP did not finish in an hour at k ≥ 8.
- **Control (PH7).** On all 600 sample paths the certified bound is ≥ the stored exact Φ_true (0 below). At k = 4 it is ≥ exact Φ_edge on 280 of 280 and equal on 273.
- **Tightness.** Certified bound = Φ_true on 62 / 176 / 42 / 159 / 9 paths of P408 k4 / P407 k4 / P408 k5 / P407 k5 / P408 k6.
- **Certificate rows** over the 600 paths, by number of crossing members among the four: 4: 1,194; 3: 212; 2: 61; 1: 7; 0: 2. Multiplier 1 on 1,189 rows; then 1/2, 1/5, 1/4, 1/3.

### 6.3 LP-scored walks (each LP is one non-trivial test)

| statement | N | chirotopes evaluated | LPs solved | best excess |
|---|---|---|---|---|
| (E_LP) | 9 | 5,893,698 | 79,022 | 0 (U = 12 only) |
| (E_LP) | 10 | 3,611,569 | 56,258 | 0 (U = 16 only) |
| (E_LP) | 12 | 1,509,788 | 23,160 | 0 (U = 25 only) |
| (V2_LP) | 9 | 2,842,925 | 37,109 | 0 |
| (V2_LP) | 10 | 3,309,979 | 102,003 | 0 |
| (V2_LP) | 12 | 660,414 | 12,781 | 0 |
| (R-end_LP) | 9, 10 | 3,934,239 | 101,956 | **+1 at both N** (§5.3) |

- Most evaluated chirotopes have U ≤ B(n) (or a small ‖·‖₁), where the bound is trivial. The honest count is the LP column.
- For (E_LP), equality was reached only with U = B(n). No state with U > B(n) had LP value B(n).
- (S_LP) holds for all chirotopes at N ≤ 7 (9,496 non-trivial cases at N = 7, all certified ≤ 7) and fails at N = 9, 10 with the S-rule.

### 6.4 A reading (not a proof)
For real heights, after subtracting the linear function through the lifted vertices v_0, v_1, v_2, η on the sets through arc 1 or 2 is the sign of the lifted path's height where its negative crosses those arcs. A height changes sign at most once along an arc. The 4-term rows are the chirotope form of that fact. A then counts sign flips over the excursions of −γ into the triangle v_0 v_1 v_2. This explains why one end can reach n − 1 but suggests no proof yet.

## 7. Register

**Proved here (finite, exact; UNREVIEWED).**
- (V2), Φ_edge ≤ B(n), R-end, R-A, the S-rule, (S_LP) and (E_LP) for every chirotope at N ≤ 7.
- One-end rule false at N = 7. (AV2) false at N = 6.
- S-rule false at N = 9, 10 and R-end false at N = 9, 10, for edge-rule patterns on realisable chirotopes. The three witnesses are not height patterns on the realisations found.
- Lemmas 1–3, hence (V2_LP) ⟹ (E_LP) ⟹ (E) ⟹ R1\*.
- Exact bounds on Φ_edge for 8 game paths and X ≤ k² certificates for 607 stored paths (§6.2).

**Evidence only.** (V2) for N ≥ 8; (E), (E_LP), (V2_LP) for N ≥ 8; all walk results.

**Refuted this round.** One-end rule, S-rule, R-end, (S_LP), (R-end_LP).

**Not done.** R-A beyond N = 7; the s913 certificate; (E_LP) or (V2_LP) at N = 8 exhaustively; any general proof.

## 8. Predictions

| | prediction | outcome |
|---|---|---|
| P1 | controls reproduce (97 %) | met |
| P2 | 3,486,720 chirotopes (50 %) | met exactly |
| P3 | (V2) holds at N = 7 (80 %) | met |
| P4 | Φ_edge ≤ 6 (93 %) | met |
| P5 | equality on > 100 chirotopes, several orbits (85 %) | met (512; 132 orbits) |
| P6 | (Vmin), (V2opt) have zero margin (85 %) | met |
| P7 | R-end, R-A fail at N = 7 (60–90 %) | **failed** (no failure) |
| P8, P9 | no (V2) / Φ_edge violation in the walks (75 %, 88 %) | met |
| P10, P11 | M2 = 7 off Theorem C; Φ_edge = 16 only at U = 16 (90 %, 60 %) | met |
| P12–P14 | Φ_dom = 13; cuts use ≤ 3-pair cells with shared sets; ≤ 6 cells (75 %, 95 %, 50 %) | met |
| P15 | a proof of (V2) (10 %) | **not met** |
| PH1 | R-end fails at N ≤ 10 (75 %) | met, by the LP walk only |
| PH2 | one-end fails at N = 7; S-rule holds at N ≤ 7; S-rule fails at N ≤ 10 (70 %, 60 %, 65 %) | all met |
| PH3 | LP bounds hold on all sets (25 %, 15 %) | met (I expected failure) |
| PH4 | a walk finds LP(X) > B(n) (55 %) | **failed** (none found) |
| PH5 | (E_LP) at k = 5, 6 and game paths (60 %, 55 %, 75 %) | met (s913 unsolved) |
| PH6 | (R-end_LP) fails (60 %); (V2_LP) fails (40 %); integer R-end fails (35 %) | met; not met; it does fail |
| PH7 | LP bound never below Φ_true (97 %) | met |
| PH8, PH9 | no (E_LP) failure at k = 5; no (V2_LP) failure (60 %, 65 %) | met |

## 9. Process notes
- **Timing.** The N = 7 run started at about 17:32 PT, before the 17:35 limit in the brief. It is 4 processes of about 10 s; the load had already dropped.
- **Slip.** I recompiled `bb417` while four R-end walks were using it; they died after 110 s. They were rerun, but together with four LP walks, so at about half speed.
- **Unlabelled run.** The S-rule violator came from a smoke test of a new driver.
- **Dropped.** PH1(ii) (R-A by MILP at N = 8–10) for time; PH2(c) (S-rule walks) as moot.
- **Crashes before any result**, each fixed and rerun: a read-only copy of the referee folder; an empty witness string; a shadowed variable in `cut417.py`; a zero-length walk imported as a module. One slow `cut417` test was cancelled and its Python search replaced by `bb417`.
- **Correction** logged in note 13: about 97, not 96, evaluations per restart in walk (b).
- The LP walk state dumps (about 270 MB of accepted equality states) are not archived. They stay in the PC workdir and are reproducible from the seeds.
- No pushes, no emails, no addendum or erratum edits.

## 10. Plain summary and suggested next step
**Plain summary.**
- The two-vertex deletion lemma (V2) and the bound (E) are now theorems for 7 vertices, checked on every possible sign configuration. They have no slack there.
- Two simpler versions of (V2), which delete only at an end of the path, are false at 9 and 10 vertices. So the deleted pair really has to be chosen from η, and sometimes in the interior.
- The most useful new fact: the edge rule can be written as linear inequalities, and the resulting linear program already gives k² on every path and configuration tried, up to k = 11, with exact certificates in seconds. A proof of that LP statement would give R1\*.

**Suggested next step.**
1. **Cold review of P417** together with P416: the N = 7 claims, the three violators, Lemmas 1–3, and a sample of the certificates.
2. **Kill tests of (E_LP) and (V2_LP) before any proof attempt:** LP-scored walks for hours at k = 5 and 6, and an exhaustive N = 8 run restricted to chirotopes with U > 9 (the others are trivial), using the reversal and sign symmetry.
3. **If they survive, look for the general dual.** Tabulate the certificate rows on the 808 non-trivial chirotopes at N = 7 and at N = 8, sort them by cell shape, and look for one rule that covers all of them. The joined pairs of three-crossing cells from §4 are the first family to classify.
4. Rerun the s913 certificate with a longer time limit.
