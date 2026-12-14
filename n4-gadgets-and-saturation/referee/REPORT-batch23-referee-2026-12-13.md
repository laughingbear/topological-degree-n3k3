# Batch-23 cold referee report: P437 "step back" record (2026-12-13)

Record under review: `p437/topdeg-P437-stepback-assessment-2026-12-13.md` (Fable, UNREVIEWED), with its code, data, logs, `jobs437.cmd` and `prereg-P437-excerpt.txt`.
Everything I ran was on copies in `/tmp/r23/` with `python3 -I`. My own code is in `out/code/`, my logs in `out/logs/`, and two CNF + DRAT pairs in `out/drat/`.
Libraries:
- My lifting encoder `own_om.py` imports nothing from the package.
- LP values come from the reviewed `rlib22.py`, using a copy of P437's copy.
- drat-trim was built from GitHub source (commit 2e3b2dc, 2024-11-25).

## Verdict table

| # | Claim | Verdict | Basis |
|---|---|---|---|
| 1 | T1 (§1.1): table, budget, (DEG2) `0x2873e308a` has every one-vertex deletion over budget; NOTE 1's KILL correction | **CONFIRMED (OWN)** on (DEG2) and 8 of the 69; rest **CONFIRMED (by reading)** of logs | `t1_check.py` |
| 2 | T2 (§1.2): 5 truly free (exact heights), 3 not (Gordan) | **CONFIRMED (OWN)**, all 8 | `t2_check.py` |
| 3 | PH1 (§1.3): encoding; 69 + 2 (FB) UNSAT; 19 controls SAT | **CONFIRMED (OWN)**, all 90; UNSAT **checked**: every UNSAT is a unit-propagation refutation, drat-trim VERIFIED on 4 (2 C_max, both (FB)), own pure-Python UP refutes all 71 | `ph1_own.py`, `up_proof.py`, drat-trim |
| 4 | PH2/PH3 (§1.4): Φ_OM = 9 on the 69; best minor 7; (D-end) table (64/3, 20, drops) | **CONFIRMED (OWN)**, all 69 and all 4, certified (see §4) | `ph2_own.py`, `ph3_own.py` |
| 5 | PH4 (§1.6): minimal UNSAT label sets, gadgets | **CONFIRMED (OWN)**, all 69, identical minimal sets; **one wording fix (E1)** | `ph4_own.py`, `ph4_core5.py` |
| 6 | §1.5 (hand): C_max holds at lifting level for N ≤ 9; (D-end)/(FB) false for real heights at N = 11, 12 | **CONFIRMED WITH FIXES** (logic right; dependencies to be stated, E4); the real-heights part **CONFIRMED (OWN pieces)** | reading + own checks |
| 7 | §2, §3 (hand) | **CONFIRMED WITH FIXES** (E2, E3); some items **NOT CHECKED** (listed) | reading + arithmetic |
| 8 | Process: post-hoc labels before runs; predictions vs logs | **CONFIRMED (by reading)**; timestamps are self-reported | prereg vs `jobs437.cmd` |

---

## 0. Convention check (needed before items 2–4)

In every instance, ι varies across the crossing sets (`iota_check.py`: 90 of 90 instances have both signs). So "all crossing 4×4 determinants positive" is the all-ι pattern only under one specific convention.

I tested both candidate conventions against Q's rows on 30 random real configurations with random heights (`validate_own.py` (c), 345 row evaluations):

| convention | row violations |
|---|---|
| η_S = sign(det4_S) | 45 |
| η_S = ι_S·sign(det4_S) | **0** |

- So the convention consistent with Q is η_S = ι_S·sign(det4_S) (det4 of the sorted lifted 4-set). Equivalently η_S = sign(|λ_S|·h), as in batch 17's `realise17.py`.
- Then Σ ιη = Σ sign(det4_S), and "free" means det4_S > 0 on every crossing S.
- T2 and PH1 use exactly this convention. **Correct.**
- (Note N1: the brief's paraphrase "Φ_true = max Σ ι·sign(det)" is the other convention. The record does not use it.)

## 1. T1: CONFIRMED (OWN, sample) and CONFIRMED (by reading)

**Budget.** B(n) − B(n−1) = ⌈(n−2)/2⌉ follows from the definition of B. It gives 2 at n = 6 and 3 at n = 8.

**(DEG2) `0x2873e308a`, N = 7** (`out/logs/t1_check.log`; exact LP, every LP exact; crossing sets cross-checked with my own code):
- U = 6, Φ_LP = 6, B(6) = 6, B(5) = 4.
- Minors m = 0…6: (U, Φ) = (3,3), (2,2), (3,3), (2,2), (5,3), (2,2), (2,2).
- So the drops are 3, 4, 3, 4, 3, 4, 4. All exceed the budget 2; min drop − budget = +1. **Matches the record.**
- For real heights: T2 gives Φ_true = 6 on the given vectors. Φ_true(minor) ≤ Φ_LP(minor) ≤ 3. So every drop is ≥ 3 > 2 at the true level too. The same holds at the lifting level, since Φ_OM ≤ Φ_LP (§3 below).

**8 random masks of the 69:**
- Φ_LP = 11 and budget 3 on every one.
- Minor Φ_LP values are {5, 6, 7}, never above 7. So the drops are ≥ 4, and min drop − budget = +1 on all 8. **Matches the record.**

**Rest of the table, read from `sum1_a.log`, `sum1_b.log` and `t1_S2.log`:**
- S1: 0 failures, ends only.
- S2: drop − budget minima {0, +1, −1} for (DEG) and {−1, 0, −1, −2} for (FB). On N = 13 only a middle vertex reaches the budget.
- S3: 69 failures, +1 on all.
- S4_10: −3 on 32, 0 on 7. S4_12: −4 on 50, 0 on 9.
- (V-loc) fails exactly on the (V-del) failures.
- T1c: 0 failures.

**All entries of §1.1 match the logs.**

**KILL-line correction (NOTE 1): right, and needed.**
- The prereg said the kill would mean "NO one-vertex-deletion induction on Φ exists". What the data exclude is a step "Φ(γ) ≤ Φ(γ∖m) + budget".
- On (DEG2) every minor has Φ ≤ 3 < B(5) = 4. On the 69 every minor has Φ_LP ≤ 7 < B(7) = 9. So the minors carry slack.
- A split step Φ(γ∖m) + δ_m ≤ B(n) is not refuted. For example, on the 69, 7 + 4 = 11 ≤ 12.
- The prereg's companion sentence "(V-del) is NECESSARY for any proof of (E_LP) by removing one vertex at a time" was too strong for the same reason. NOTE 1 covers it.

## 2. T2: CONFIRMED (OWN), all 8 (`out/logs/t2_check.log`)

For each instance:
- The vectors give exactly the logged mask: "same", 0 zero 3×3 determinants.
- U from my own crossing-set code equals the logged U.

| mask | N | U | own check |
|---|---|---|---|
| (DEG1) `0x34ae306e2` | 7 | 5 | all crossing det4 > 0 (own Laplace expansion), min 224005372129 |
| (DEG2) `0x2873e308a` | 7 | 6 | all > 0, min 2569267915 |
| (DEG1) `0x6b3599d4…` | 8 | 7 | all > 0, min 12035955120 |
| (FB) `0x152ada56…` | 11 | 15 | all > 0, min 3659852556 |
| (FB) `0x5694ab4b…` | 12 | 18 | all > 0, min 2694179268 |
| (FB) `0xad4aab55…` | 11 | 18 | Gordan, support 8: all weights > 0, Σ y_p·(h-coefficient row of det4_p) = 0 **exactly** |
| (FB) `0x34addb6a…` | 13 | 21 | Gordan, support 11: weights > 0, sum = 0 exactly |
| C_max `0x2b416ac5a4a9b4ac346ea` | 9 | 11 | Gordan, support 7: weights > 0, sum = 0 exactly |

- I rebuilt the coefficient rows myself as det4 with h = e_x. By Gordan, no h makes all the forms positive. So these three are not truly free on these vectors.
- Strict positivity is an open condition, so the five height vectors can be perturbed to generic heights.

## 3. PH1: CONFIRMED (OWN), with checked UNSAT proofs

**Is the encoding a correct NECESSARY condition? Yes.**
- Suppose heights h on any realisation g of χ give det4 > 0 on every crossing set.
- Perturb h generically. That keeps the strict inequalities and makes every 4×4 determinant nonzero.
- The rows (g_x, h_x) together with ∞ = (0,0,0,1) then form a uniform rank-4 vector configuration. Its chirotope satisfies all 3-term Grassmann–Plücker relations.
- These relations, with alternation, axiomatise uniform chirotopes (BLSWZ Thm 3.6.2). Imposing all of them is complete for liftings.
- det((g_a,h_a),(g_b,h_b),(g_c,h_c),∞) = det(g_a,g_b,g_c) = χ(abc), so the contraction at ∞ is χ.
- A realisation of −χ is turned into one of χ by g → −g. So UNSAT ⇒ no truly free heights on **any** realisation.
- SAT does not imply heights (batch 17 E1: heights give only the acyclic liftings). The record says this.

**My re-encoding** (`own_om.py`):
- Different construction: inf-sets fixed by unit clauses, and Tseitin XOR auxiliaries per term with two "not all equal" clauses, instead of P437's truth-table clauses.
- Validation (`out/logs/validate_own.log`):
  - (a) 72 real lifts of random integer configurations at N = 7, 8, 9 are accepted by my CNF and by a direct GP check (0 rejected).
  - (b) Number of liftings at N = 6, five random configurations: brute force over 2^15 / my CNF / P437's `t3.encode` = 144/144/144, 148/148/148, 148/148/148, 148/148/148, 144/144/144. This lies in batch 17's 144–160 range.

**Results on all 90 P437 instances** (`out/logs/ph1_own.log`; cadical153, glucose4 and minisat22 agree everywhere):
- 69 C_max: UNSAT.
- (FB) `0xad4a…` and (FB) N = 13: UNSAT.
- All 19 controls SAT: 14 saturated, 3 (DEG), (FB) `0x152a…`, (FB) N = 12. Each SAT model was verified independently of the CNF: direct GP check on every relation, all crossing sets +, ∞-sets = χ.

**Checked UNSAT proofs.** The "no DRAT check" caveat can be lifted.
- drat-trim on my CNFs (`out/logs/drat_trim_full.log`) reports "UNSAT via unit propagation on the input instance … s VERIFIED" for 4 instances:

| instance | core size |
|---|---|
| C_max `0x2b416ac5…346ea` | 45 clauses |
| C_max `0x2b536ac5…386e2` | 53 clauses |
| (FB) `0xad4a…` | 37 clauses |
| (FB) N = 13 | 43 clauses |

- My own pure-Python sign propagation over the GP relations (`up_proof.py`, no SAT solver) finds a contradiction on **all 69 + both (FB)** and none on the 5 truly free p435 masks.
- Proof sizes on the 69 are 5 (33 masks), 7 (9), 9 (1), 12 (3), 13 (6), 16 (18) and 24 (1) relations.
- The proof for the addendum mask (16 relations) is printed in full in `out/logs/up_print.log`. It is short enough to check by hand.
- So the obstruction is a short chain of 3-term GP forcings.

**P437's own validation** (`t3_validate.log`): "validate OK 40 lifts", 40 lines with "violated 0", 5 exact-height checks. All 40 lifts are on the 7 p435 configurations. That is a narrow check, but my (a) and (b) cover the gap.

**Φ_OM ≤ Φ_LP** is used throughout §1.4–1.5. It needs Q's rows to be valid for every OM lifting, which is batch-17 item 2c (proved modulo Las Vergnas + Folkman–Lawrence). The record does not cite this (E4). My check (`out/logs/rows_on_liftings.log`): 14,400 enumerated liftings of the 69 and the N ≤ 8 p435 masks, 2,720,400 row evaluations, **0 violations**.

## 4. PH2, PH3: CONFIRMED (OWN), certified

**PH2** (`out/logs/ph2_own.log`, all 69):
- U = 11, a_L = 8, a_R = 6.
- For each mask I found a lifting with **exactly one** negative crossing, verified by the direct GP check. With the UP-refuted all-+ pattern, this gives Φ_OM = 9 exactly, independent of MaxSAT optimality.
- Minor Φ_OM (RC2 on my CNF; optimum models verified) has maximum **7** on all 69.
- The upper bound 7 is also certified without RC2: Φ_OM(minor) ≤ Φ_LP(minor) ≤ 7. This is own-checked on 8 of the 69 (§1); on the rest it rests on P437's T1 log (min drop − budget = +1 on all 69).
- So the lifting-level drop is 2 ≤ 3 = budget.

**PH3** (`out/logs/ph3_own.log`, all four P428 masks):

| | Φ_LP(full) | Φ_LP(γ_L), Φ_LP(γ_R) | Φ_OM(full) | Φ_OM(γ_L), Φ_OM(γ_R) | U (full, L, R) | a_L, a_R |
|---|---|---|---|---|---|---|
| `0xaa954d35…` | 64/3 | 12, 12 | 20 | 12, 12 | 28, 16, 16 | 12, 12 |
| `0xaa95c535…` ×3 (distinct masks) | 64/3 | 11, 12 | 20 | 11, 12 | 26, 15, 16 | 11, 10 |

- LP drops are 28/3, 28/3 and 31/3, 28/3, all > 9. OM drops are 8, 8 and 9, 8, so lifting-level (D-end) holds. **Matches §1.4.**
- Certification without trusting RC2's optimum:
  - Φ_OM ≡ U (mod 2), U is even, and Φ_OM ≤ 64/3 give Φ_OM ≤ 20. A verified model attains 20.
  - The minors' OM values equal their exact LP values, and are attained by verified models.

## 5. PH4: CONFIRMED (OWN), with E1

I checked every T with 4 ≤ |T| ≤ 8 on all 69 (`out/logs/ph4_own.log`).
- My inclusion-minimal UNSAT sets are **identical** to `ph4.jsonl` on all 69.
- Smallest |T| is 7 on 36 masks and 8 on 33. No UNSAT set has |T| ≤ 6.
- **7-label gadgets:** all five pairs are individually necessary. Dropping any one makes it SAT.
- **8-label gadgets:** of the seven pairs inside T, only five are individually necessary:
  - T = {0..7}: (1,6), (1,7), (2,4), (2,6), (3,7);
  - T = {0,1,2,3,4,6,7,8}: (1,4), (1,7), (1,8), (2,4), (3,7).
- Forcing only those five is **SAT** (`ph4_core5.log`, 66 of 66). So minimal forced sets there have 6 pairs, e.g. (1,6), (1,7), (2,4), (2,5), (2,6), (3,7) from my UP core (E1).
- The §1.6 reading is literally right: the second 7-label gadget contains (1,7), (1,8), (2,8). The record correctly leaves "for every chirotope" as not established.

## 6. §1.5 (hand): CONFIRMED WITH FIXES

**C_max at lifting level, N ≤ 9.**
- The logic is valid: Φ_OM ≤ Φ_LP and ℓ_OM ≤ ℓ_LP, so a lifting-level violation is an LP-level one.
- On the 69: Φ_OM + ℓ_L ≤ 9 + a_L = 17 ≤ τ = B(8) + 6 = 18. At the right end: 9 + 6 = 15.
- It depends on:
  - (i) rows valid for liftings (batch 17 2c; not cited, E4);
  - (ii) batch-22's complete N = 6, 7 ("all") and N = 8 ("class") LP-level C_max runs;
  - (iii) batch-22's complete enumeration of **free** violators at N = 9 (69 + mirrors);
  - (iv) **P436 (unreviewed)** for completeness among **non-free** chirotopes at N = 9;
  - (v) mirror invariance, and global negation for the χ(012) = + normalisation.
- The record states (iv). (i)–(iii) should be stated too.
- So: **unconditional for N ≤ 8; conditional on P436 at N = 9.**

**(D-end) and (FB) false for real heights at N = 11, 12.**
- Restricting truly free heights to the end minor γ_e (labels 2..n or 0..n−2) realises the all-ι pattern on γ_e. Its crossing sets are exactly γ's sets minus the a_e band sets.
- So Φ_true(γ_e) = U − a_e and the true drop is exactly a_e.
- Own band sizes (`band_sizes_p435.log`): (FB) `0x152a…` N = 11 has a_L = a_R = 9 = n − 1; (FB) N = 12 has a_L = a_R = 10 = n − 1. So the drop is n − 1 > n − 2 at both ends.
- This depends only on T2 (confirmed exactly), not on P436. **Correct.**

## 7. §2 and §3 (hand)

**§2.1–2.2 are consistent with the evidence:**
- One-sided (FB) and (DEG) fail for real heights on the three truly free (DEG) masks. (DEG1) N = 7 has a_L = 5 = n − 1.
- "Every counterexample since P428 was realisable … false of the patterns": correct for the 69, the two (FB) masks and P428's four.
- P414's "closes about half the gap": NOT CHECKED.

**§2.3:**
- "Losses sum to 4U" is correct: each pair is lost exactly by deleting one of its four labels. Deletions also create new pairs ("new" in the T1 rows), so this is a heuristic about losses, not drops.
- **E2:** "at odd N a real saturated path has no cheap vertex at all (§1.1)" overgeneralises. §1.1 has one such instance, (DEG2) at N = 7. All 98 odd-N near-tight instances of S4 have a vertex within budget.

**§2.4:** "fifteen hypotheses died by one unit" is NOT CHECKED. "The 69 are really Φ_OM = B − 3" is correct: B(8) = 12 and Φ_OM = 9.

**§2.5 accounting: CONFIRMED (by reading).**
- `n4-R1star-k4-k5/README.md` proves R1\* at V = 11, 13 (k = 4, 5) and says "deg ≤ D(V) is already known for V ≤ 15".
- N = V − 1 (README: N = 12 ↔ V = 13), and B(13) = 36 = 6² = k² at V = 15. So (E_LP) at N = 14 would reach V = 15 and add no degree value.
- 1/6 is Addendum 27, `n4-pentagon-blocks` ("the constant stays 1/6").
- The phrase "synthesis of 12-02" was not checked.

**§3 B: the implication is CONFIRMED (arithmetic).**
- The halves argument is valid: crossing pairs split into within-γ₁, within-γ₂ and cross-block pairs, and restriction maps Q, or a lifting, into the halves.
- The recursion f(n) = 2f(n/2) + (n/2)²/2 + Cn = 2f(n/2) + n²/8 + Cn gives f(n) = n²/4 + O(n log n) ~ B(n).
- Passing from that to "constant 1/8" needs the vertex-to-degree reduction (Cor. 28.10(c), Lemma A) to tolerate an o(V²) error. The R1\* README says even k² + 1 suffices, so this is very plausible. I did not read Cor. 28.10.
- Addendum 25's values ⌊a/2⌋⌊b/2⌋ − [both even]: NOT CHECKED.

**§3 C: constants right, band formula wrong (E3).**
- (a+1)/(8a) gives 4/24 = 1/6 at a = 3, 6/40 = 3/20 at a = 5, and 8/56 = 1/7 at a = 7. Correct.
- But the stated band bound "(a+1)b/2 + c_a" does not produce them. Blocks of a rows with value c·b give deg ≈ c·V²/(2a), so 1/6 at a = 3 needs c = 1.
- That matches Addendum 27's pentagon block ("partial + full columns ≤ k_t + 3", i.e. one unit per column) and the heptagon data L_7 = 3, 5, 6, 8, 9, 11 (about 1.5 per column = (5+1)/4).
- So the bound should read **(a+1)b/4 + c_a**. As written, (a+1)b/2 would give (a+1)/(4a), which is 1/3 at a = 3.

## 8. Process: CONFIRMED (by reading)

Prereg times are PT (UTC−8); `jobs437.cmd` is in UTC.

| run | type | labelled | started |
|---|---|---|---|
| T1 | registered | prereg 15:44 = 23:44Z | 23:46:35Z |
| T2 | registered | prereg 15:44 = 23:44Z | 23:47:40Z |
| sum1_b, T1c | T1c registered follow-up | after NOTE 1 (23:48Z) | 23:50:05Z |
| PH1 (validate, ph1) | post-hoc | NOTE 1 at 23:48Z | 23:50:19Z, 23:51:01Z |
| PH2 | post-hoc | NOTE 1 at 23:48Z | 23:51:35Z |
| PH3 | post-hoc | NOTE 2, 15:52 = 23:52Z | 23:53:05Z |
| PH4 | post-hoc | NOTE 3, 15:54:30 = 23:54:30Z | 23:54:49Z |

- NOTE 2 quotes `sum3.log`, which ran at 23:52:22Z. That is consistent only if NOTE 2 was written in the last ~38 s of 15:52. It is plausible.
- All of these times are self-reported by the author. The package's file mtimes are all copy-time (15:57–15:58), so they cannot be checked independently.

**Predictions table:** every entry matches the logs:
- T1: (a) FAILED with 70 failures (69 + 1); (b) MET; (c) FAILED; (d) FAILED, 3 of 4.
- T2: FAILED, 5 of 8.
- PH1: MET ×3. PH2: MET ×2. PH3: MET ×2.
- PH4: MET 69/69; FAILED 36/69.

---

## Errors and notes

- **E1** (§1.6, wording). The 8-label gadgets list the seven crossing pairs inside T. Only five are individually necessary, and those five alone are SAT. The minimal forced sets have six pairs. The 7-label gadgets are exactly minimal (all five necessary).
- **E2** (§2.3, overclaim). "At odd N a real saturated path has no cheap vertex at all" rests on one instance ((DEG2), N = 7). The 98 odd-N S4 instances all have a cheap vertex.
- **E3** (§3 C, formula). The band bound "(a+1)b/2 + c_a" should be "(a+1)b/4 + c_a". The constants (a+1)/(8a) = 1/6, 3/20, 1/7 are right, and the corrected formula fits both Addendum 27's pentagon block and L_7.
- **E4** (§1.3–1.5, missing dependencies). "Φ_OM ≤ Φ, ℓ_OM ≤ ℓ" needs batch-17 item 2c (rows valid on all liftings). §1.5 also rests on batch-22's complete N ≤ 8 runs and N = 9 free enumeration. Only P436 is named.
- **E5** (presentation). `ph3.log` and `ph2.log` print masks cut to 14–16 hex digits. Three distinct P428 masks then show as the same `0xaa95c535a9f0e7`. Print full masks.
- **E6** (consequence for the prior reviewed state; batch-22's error, not P437's). Batch 22's "(FB) REFUTED, also for real planar paths … N = 11, 12, 13" and "C_max REFUTED (free, realisable)" equated *realisable chirotope + Q-free* with *real*. Corrected statement:
  - (FB) is false for real heights at N = 11 and 12 only.
  - (FB) N = 13 and N = 11 `0xad4a…` admit no all-ι lifting at all.
  - C_max has no known real-height counterexample.
  The batch-22 outcome register should carry this correction explicitly.
- **N1** (not an error of the record). The brief's paraphrase "Φ_true = max Σ ι·sign(det)" uses the convention that violates Q (45/345 rows). The record's "all crossing det4 > 0" is the consistent one.
- **N2** (upgrade). §1.3's "no DRAT check" is superseded. Every UNSAT is a unit-propagation refutation: drat-trim verified 4, and my solver-free propagation refutes all 71.

## What this changes

- PH1–PH4 stand. They are now backed by checked certificates, not just solver agreement.
- The C_max counterexamples are LP artefacts, refuted by **5–24 GP relations each**. C_max is open again at the lifting/real level: unconditionally through N = 8, at N = 9 subject to P436.
- (FB), one-sided (FB), (DEG), (D-end) and uniform-budget (V-del) remain false for real heights.
- The batch-22 register's real-path claims need the E6 correction.

## Suggested next step

1. Extract the GP-propagation proofs of the two 7-label gadgets (5–7 relations) as a human-readable lemma.
2. Then run the record's "Lemma OM7" exactly as proposed: enumerate all 7-label uniform chirotopes in which the five gadget pairs cross, and check whether unit propagation alone refutes the all-+ pattern on every one. A propagation-only refutation would make the gadget a table-level rule with a hand proof.
3. In parallel, finish or review P436, since the N = 9 lifting-level C_max claim depends on it.

## Could not check

- P436's completeness, which is unreviewed and outside this package.
- P414's gap measurement.
- The "fifteen hypotheses" count.
- Addendum 25's values.
- Corollary 28.10(c)'s tolerance of an O(n log n) error.
- The "synthesis 12-02" source.
- T1 on 61 of the 69 (read from `t1_S3.jsonl`/`sum1_a.log`; I reran 8 + (DEG2)). The S1, S4 and (FB) T1 rows and T1c were read, not rerun.
- The authenticity of the self-reported timestamps.
