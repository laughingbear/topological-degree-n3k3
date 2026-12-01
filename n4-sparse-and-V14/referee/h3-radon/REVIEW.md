# Referee report: the third rung (Part T) and the Radon relaxation (Part R)

Package reviewed: `review-h3-radon-2026-11-30.zip`. Date of review: 2026-11-30. Background (`background/`) was assumed as instructed; nothing in it looked wrong on the parts I used (A1, A2, Lemma W, the pattern lemma, Theorems 1, 2, 5, Proposition 3).

**Bottom line.** I could not break the encoder. `rad.py` is sound, every computer result I reran reproduces, and every claimed (V, h) of R5 now has machine-checked proofs (252 classes on my CNF, 148 on the authors' own CNF). The unclaimed case (14, 5) is also done: all 79 classes UNSAT with checked proofs. Proposition T1 is correct. The errors are in the interpretation: the table in section 3 of the Radon record is false beyond V = 10, the "(R) only" results do not use (R) at all, and R6 is not accurate as stated.

## 1. Verdicts

| Claim | Verdict | Short reason |
|---|---|---|
| T0 | **CONFIRMED** | Derivation correct; exact check on 576 triples, no failure. |
| T1 | **CONFIRMED** | Every step of sections 1 to 3 re-derived; no gap. Supporting evidence in the package is thinner than the record says (section 2.6). |
| T2 (count) | **CONFIRMED** | 19 tables, split 8 / 7 / 4. |
| R1 | **CONFIRMED** | Fan, clauses, sign of the sum, mirror and dihedral reductions all correct; 0 mismatches in 47,664 fan comparisons. |
| R2 | **REPRODUCED**, and now much stronger | 167 hard controls pass, including degree 15 at V = 13, 14 and real configurations exactly at f_b(h) for h = 2, 3, 4. |
| R3 | **REPRODUCED as worded in CLAIMS (V = 7..10); the record's table is REFUTED beyond V = 10** | At V = 12, 14, 16 pairs at distance 6 (and 8) stay SAT with the local GP relations. |
| R4 | **REPRODUCED, with a correction of wording** | "(R) alone" is wrong: the (R) clauses are idle. "T1 has a proof with no geometry" is shown only for finitely many V. |
| R5 | **REPRODUCED** | Authors' scripts rerun for 10 of 11 claimed (V, h); own encoder, second and third solver, checked RUP proofs. (14, 5): all 79 classes UNSAT with checked proofs (reported separately, section 2.4). |
| R6 | **NOT ACCURATE AS STATED** | The fold rule links two *different* five-point sets; and the Radon clause (R) plays no role in any pattern-level result. |

## 2. Detailed findings

### 2.1 R1: the encoder is sound

I read `rad.py` line by line against CLAIMS.md and found no discrepancy. I then wrote an independent exact-integer implementation (`myref.py`): facets, degree and link degree at a generic integer u, the fan evaluated geometrically on the twisted vectors, and the fan from chirotope signs. `rad.py`'s fan was evaluated *through its own clauses* (chirotope imposed, model read back).

The seven points you listed:

1. **The fan.** 22,848 cases (V = 7..12, every u, both sides, all twists N of {u±1, u±2, u+3, one random vertex}): rad.py's slot marks = my sign fan = my geometric fan, and the sum = exact link degree, in all cases. 11,424 of them have the test vertex in N and 11,424 have the apex in N. A further 16,176 fans on the high-degree controls and 8,640 on non-affine maps in R⁴: 0 mismatches.
2. **The identity.** Σ_i w_{u_i}(L^{(u_1..u_{i−1})}) = −deg L^{(U)} with exactly that sign, and deg L = 0, on 3,468 orderings (|U| ≤ 4, adjacent sets included). Mirror image: all χ flip and deg flips (40/40). Rotation k→k+1 and reflections k→−k, k→3−k leave deg L^{(U)} unchanged (40/40 each); reversing the cycle reverses both edges of a facet, an even permutation, so the sign rule is preserved.
   **Vectors on the hyperplane:** valid. At most three vectors have ℓ = 0 (four would be a zero minor) and they are independent, so some m is negative on all three; ℓ + εm is strict and has the same positive set.
3. **(R) and GP clauses.** Clause counts are 2·C(V,5) and 240·C(V,6). 100 real chirotopes (V = 7..11) and their mirrors satisfy every clause; 100 random sign vectors are rejected. At V = 7 I brute-forced all 2¹⁵ sign assignments on each of the seven 6-sets: rad.py's GP clauses are violated exactly when some three-term relation has three terms of one sign (0 disagreements).
4. **Controls:** section 2.2.
5. **Class reduction.** Counts by independent orbit enumeration: 6, 12, 29 (V = 12); 14, 35, 57 (V = 13); 7, 16, 47, 79 (V = 14); 8, 21 (V = 16). All match.
6. **Part T:** section 2.6.
7. **Certificates:** section 2.3.

### 2.2 R2: hard controls (none fails)

For each configuration the exact chirotope is imposed on rad.py and on my encoder; the test is SAT at K = −deg and UNSAT at K = −deg + 1, plus every fan against the exact link degree.

| Source | Controls | Notes |
|---|---|---|
| Odd cyclic maps (V = 7, 9, 11, 13) and cyclic + inserted vertex (V = 8..14), half-space sets of size up to b+1 | 48 | Degrees up to 15 (cyc13, ins14 at h = 5, 6) |
| The ten maps of `maps.json` | 66 | Includes V14_d15_86 / _84 (degree 15, h = 5, 6) and V12_d9_5cheap |
| Hill-climbed point sets (mostly below the bound) | 40 | |
| Configurations exactly at f_b(h): 10 annealed or grown by inserting points, 3 seeds | 13 | See below |
| **Total** | **167 passed, 0 failed** | 24 of them at degree 15; 16,176 fans, 0 mismatches |

Real configurations **exactly at the bound** now exist in `out/extremal.json` for (V, h, deg) = (10, 2, 5), (12, 2, 7), (14, 2, 9), (16, 2, 11), (12, 3, 9), (14, 3, 12), (14, 4, 14), besides the cyclic ones at h = b. For each, the encoding is SAT at K = f_b(h) and UNSAT at f_b(h) + 1. So the R5 bounds at (14, 3), (14, 4) and (16, 2) are sharp, which I did not find stated.

For h ≥ 5 the control uses 120 orderings with all sides equal (a subset of the constraints, so still a valid test of "not declared impossible").

### 2.3 R3, R4, R5: reruns and certificates

**Authors' scripts, unchanged.** `rad.py`, `rad3.py 8`, `rad3.py 10`, `radctl.py`, `radctl2.py`, `t3.py`, `t3b.py`: output identical to the supplied logs. `radH.py` in mode full: identical statuses for (12; 2, 3, 4), (13; 3, 4), (14; 2, 3, 4), (16; 2, 3), 195 classes.

**My own encoder** (`myenc.py`: own numbering, own clauses, own totalizer) agrees on every answer of R3 and R4, SAT and UNSAT.

**Proofs.** drat-trim could not be fetched in my sandbox, so I wrote a forward RUP checker (`rupcheck.cpp`, about 100 lines, pure RUP, no RAT). All proofs below were emitted by Glucose 4 and accepted by it.

| What | Classes | Result |
|---|---|---|
| R3 and R4, every UNSAT answer (my CNF) | 42 | all proofs verified |
| R5, my CNF: (12; 2, 3, 4), (13; 3, 4), (13; 5 lean), (14; 2, 3, 4), (16; 2, 3) | 252 | all UNSAT, all proofs verified |
| R5, **authors' CNF** from `rad.Enc`: (12; 2, 3, 4), (13; 3, 4), (14; 2, 3), (16; 2, 3) | 148 | all UNSAT, all proofs verified |
| R5, authors' CNF, (14; 4) | 35 of 47 | all UNSAT, proofs verified; my sandbox restarted before the last 12 |
| R5, my CNF with CaDiCaL 1.9.5, no proof: (12; 2, 3), (13; 3), (14; 2, 3), (16; 2, 3) | 84 | all UNSAT |

So every claimed (V, h) of R5 is confirmed by a second encoder and a second solver with a checked proof, and nine of the eleven also on the authors' own CNF.

### 2.4 V = 14, h = 5 (not claimed by the authors; reported separately)

- Authors' encoder, mode lean, CaDiCaL 1.5.3, no proofs: **all 60 classes the authors did not run are UNSAT** (`out/authors_enc_V14_h5_classes19-78.txt`).
- My encoder, mode lean, Glucose 4, proofs checked: **all 79 classes UNSAT, 79 proofs verified** (`out/V14_h5_certified_summary.txt`; the run was interrupted by a sandbox restart at class 59 and resumed, so the log is in three files).

With (14; 2, 3, 4) and Lemma W for h = 1 this gives (H) at V = 14 for every h ≤ b, hence max C(14,4) = 15, with a checked proof for every class on my CNF. Mode lean uses all 120 orderings with all sides equal, a subset of the constraints, so UNSAT there is sufficient.

### 2.5 What is stated more strongly than shown (R3, R4, R6 and the record)

**(a) The table in section 3 of the Radon record is false beyond V = 10.** It says: even V, even distance ≥ 4 is UNSAT with GP on the 6-sets within distance 2 of the pair. Counterexamples, K = 2b, confirmed with rad.py and with my encoder:

| V | Pair | K | (R) only | + GP on all 6-sets inside pair ± 2 | + all GP |
|---|---|---|---|---|---|
| 12 | (0, 6) | 8 | SAT | **SAT** (10 of 12 points, 210 six-sets) | UNSAT |
| 14 | (0, 6) | 10 | SAT | **SAT** (10 of 14 points) | UNSAT |
| 16 | (0, 6) | 12 | SAT | **SAT** | UNSAT |
| 16 | (0, 8) | 12 | SAT | **SAT** | UNSAT |

Distance 4 does behave as claimed at V = 8..16. So "Theorem 3 needs a local six-point lemma" is mirrored by the relaxation only at distance 4. At V ≤ 10 the claim could not have failed visibly: the "local" set is 8 of 8 or 9 of 10 points. The same weakness affects R4's "GP within distance 2 of U", which is 9 or 10 of the 10 points at V = 10. At V = 12, K = 3b − 2 = 10, the four triple types that need all GP are (0,1,3), (0,2,4), (0,2,5), (0,2,6), all containing a pair at distance 2, so the triple picture survives one more step; four of the other types have a "local" set of 11 or 12 of the 12 points and say nothing.

**(b) "(R) only" is a misnomer: the (R) clauses are never used at that level.** Deleting all 2·C(V,5) Radon clauses changes no answer:
- rad.py with (R) deleted, V = 8, 10: pairs at K = 2b give UNSAT, SAT, UNSAT, SAT(, UNSAT) by distance, as before; all triple types at K = 3b − 1 stay UNSAT.
- My encoder with no (R) and no GP, triples at K = 3b − 1: UNSAT for all 5, 8, 12, 16, 21 classes at V = 8, 10, 12, 14, 16, each with a verified proof. The two R4 types excluded at 3b − 2 by "(R) alone", (1,1,8) and (1,4,5), are also UNSAT without (R).

What these runs use is only that the sign of each 4-subset is single-valued. Since the fan identities hold for arbitrary maps (checked on 8,640 fans in R⁴), the correct reading is stronger than R4: **for every map on C(V,4), V = 8..16 even, and every triple U, |deg C − deg C^{(U)}| ≤ 3b − 2, with no half-space hypothesis.**

(R) matters only together with GP, where it *is* the half-space hypothesis. With all GP and no (R), pairs at K = 2b are SAT exactly at even V and even distance (V = 8: distances 2, 4; V = 10: distances 2, 4) and UNSAT otherwise; with (R) added all are UNSAT. That matches the background precisely: Theorems 1, 2, 5 hold for every map, Theorems 3, 4 need the half-space, and maps with S = 2b exist at even V and even distance.

**(c) R6.** Three separate problems.
- The sentence "two assertions about the same five points must agree" does not cover the fold rule of Lemma W. Neighbouring slots j and j+1 live on the five-sets {u−1, u, u+1, j, j+1} and {u−1, u, u+1, j+1, j+2}; the rule compares them through the shared 4-subset {u−1, u, u+1, j+1}. Test: give every 5-set its own signs, with (R) on each. Then Lemma W itself fails (K = b + 1 is SAT at V = 7, 8, 9, 10), 10 of the 12 UNSAT pair cases of R3 become SAT, and 11 of the 13 triple types at 3b − 1 become SAT.
- So "the pattern arguments do NOT use any relation between different five-point sets" is false. They use the gluing of 5-sets along common 4-subsets; what they do not use is the three-term relations on 6-sets.
- "Uniqueness of the Radon partition" is not a clause of the encoder. The only Radon clause is existence of a proper partition, and by (b) it is idle. Uniqueness is just single-valuedness of χ.

The reading of the tetrahedron contradiction of T1 as two Radon partitions of the same five points is correct. A defensible R6 would be: *pattern arguments use only that the orientation of every 4-subset is well defined; the half-space hypothesis and the Grassmann–Plücker relations enter together, and only at even V with a pair at even distance.* Even that is supported for pairs at V ≤ 16 and triples at V ≤ 12, not proved.

**(d) Smaller overstatements.**
- Radon record, section 4: "Proposition T1 has a proof with no geometry at all". Shown for V = 8, 10 only, where 3b − 3 = D(V) was already known; my runs extend it to V ≤ 16. A solver refutation per V is not a proof for all even V.
- Section 3 heading "reproduces the published h = 2 theorems exactly": the relaxation with (R) covers half-space pairs only; Theorems 1, 2, 5 are statements about every map. See (b) for the version that does match.
- Section 5 lists V = 13 beside the new cases. By the published reduction (odd V from even V − 1) V = 13 follows from V = 12, which the earlier referee had. New at fixed (V, h): (14, 3), (16, 3), and (14, 4) by a second method.
- Section 6, "V-independent if the picture of section 4 persists": for pairs it does not persist, see (a).
- `radH.py` prints "over 79 types ... {'UNSAT': 19, 'SAT': 0}" after a time-out; print the number not run.

### 2.6 Part T

**T0: CONFIRMED.** The sum over an ordering telescopes by A1 to 3b − deg C + deg C^{(U)}, and deg C^{(U)} = 0 by A2 because all of C^{(U)} lies in ℓ ≤ 0. The formulas for a_v({u}), w_uv and w_xyz follow as written (I re-derived each; w_xyz uses A2 once more). Exact check on 576 triples of random point sets, V = 7..12, all gap types: six orderings (3,456), a_v({u}) (3,456), w_uv computed from the definition (1,728), w_xyz (576), |w_xyz| ≤ 1, f_u ≤ d − 1, p_u ≤ d: no failure. The "iff" in (ii) was only exercised with both sides false (no random sample has p_u = d); it is a two-line consequence of a ≥ 0 and I accept it.

**T1: CONFIRMED.** Step by step:
- Section 0 and (i): correct; U∖u is a half-space pair of C^{(u)}.
- Σp = 0 and Σp = 3: correct.
- Σp = 2: correct. Both x and y are at even distance from z, hence not z ± 1, so negating them moves neither apex nor test vector; the pattern of C at z would have gap vertex x and gap vertex y. The gap vertices z + 2 + 2k are distinct for k = 0..b, so x = y.
- Σp = 1: the table is right. The fan "with apex on the other side" is the standard fan when y = x + 1, and the comparison with the test vector in U is legitimate: Theorem 5's argument is for arbitrary maps and only needs that the fan facets avoid y. z = x ± 2 follows because a vertex in two slots forces 1 ≤ k ≤ b − 1.
- Section 3: which map has which lifts is right (C^{(yz)} = L^{(x)}, C^{(xy)} = L^{(z)}); slot 1 = (Z, A) and last slot = (R, Z) are right; in Case B at z the pattern of C^{(xy)} is k = 1 (slots ≥ 3 agree with k = 0, slot 2 cannot stay '+'), so slot 1 is '+'. Each cone condition gives the stated open tetrahedron, and the two containments contradict each other.

Numerical tests of the intermediate steps (float search, every example re-verified exactly):

| Step | Examples | Outcome |
|---|---|---|
| Two extremal patterns differing by negating a vertex at even distance: same k, that vertex is the gap vertex | 50 at V = 8, 8 at V = 10 | all as stated |
| Negating the neighbour: patterns are k = 0 and k = b | 7 at V = 8, 1 at V = 10 | all as stated |
| Σp = 1: w_x = ±b in M, M^{(z)}, M^{(yz)} | z = x+2: 4 (V = 8), patterns (0, 0, b); z = x−2: 1 (V = 8), 2 (V = 10), patterns (b, b, 0) | as stated; for z = x+4, x+6, x+8 no example was ever found (V = 8, 10, 12), as predicted |
| Four tetrahedron conditions, V = 8 | 11, 8, 11, 23 | corner inside in every one |
| Same, V = 10 | 6 for "B at z"; none found for the other three | inside in all 6 |

**Evidence in the package is weaker than the record says.** `t3.txt`: 9 of the 18 maps have no half-space triple, so the assertion is vacuous for them (135 triples on 9 maps is the real count). `onesided.txt` has 8 examples and **none** for "A at z"; the "43 examples" run was not kept.

**Consistency with R4.** No conflict. T1's proof uses the half-space twice (Theorem H2 for f_u ≤ d − 1, and the affine picture); by 2.5(b) the conclusion at V = 8..16 needs neither. This suggests a shorter, hypothesis-free proof exists, but T1 as proved stands for all even V and the solver result only for V ≤ 16.

## 3. Corrections and counterexamples, with numbers

1. **Radon record, section 3 table, row "even V, even distance ≥ 4".** False at V = 12, pair (0, 6), K = 8: (R) plus GP on all 210 six-sets of {10, 11, 0, 1, 2, 4, 5, 6, 7, 8} is SAT; UNSAT only with all GP. Likewise V = 14 (0, 6) K = 10; V = 16 (0, 6) and (0, 8) K = 12. True for distance 4, V = 8..16.
2. **"(R) alone" (R3, R4, record sections 3, 4).** Replace by "with no relation at all". Deleting the (R) clauses changes none of these answers (rad.py at V = 8, 10; my encoder for pairs at V = 7..10 and triples at V = 8..16).
3. **R6.** Unglued five-sets: "w_u ≥ b + 1" is SAT at V = 7, 8, 9, 10. The fold rule is a relation between different five-point sets.
4. **Radon record, section 4, "T1 has a proof with no geometry at all".** Finite verification only (V = 8, 10 by the authors; V ≤ 16 by me).
5. **h3 record, section 4.** "18 maps" → 9 maps with at least one half-space triple. "5/5, 10/10, 10/10, 18/18" is not supported by the supplied log (1, 0, 1, 6).

No error found in T0, T1, R1, or in any SAT/UNSAT answer of R2 to R5.

## 4. What I could not check

- **(13, 5) with the authors' script.** Done with my encoder instead (57 classes, verified proofs).
- **Authors' CNF certificates** for 12 of the 47 classes of (14, 4), for (13, 5) and for (14, 5): not produced (those have proofs on my CNF only).
- **drat-trim.** Not available; my checker is small and passed negative tests, but it is itself unreviewed.
- **CNF generation** is Python on both sides. It is validated by the controls, not formally.
- **(15, ·), (16, ≥ 4):** not attempted.
- **Controls at the bound** were found for h = 2, 3, 4 at the (V, h) listed in 2.2; none for (16, 3), (13, 3), (13, 4), and hill climbing alone rarely reached the bound.
- **T1 as a whole** has no example to run on, by its own content; three of the four tetrahedron conditions have no example at V = 10.
- **The background** was assumed, not reviewed.
- Whether the SAT answers in 3.1 come from a non-realizable local chirotope or show that Theorem 3's proof is less local than it looks: not determined.

## 5. Files (`referee-h3-radon-2026-11-30.zip`)

| File | Purpose |
|---|---|
| `myref.py` | Exact reference implementation |
| `test_r1.py`, `test_nonaffine.py` | R1 tests |
| `controls.py`, `climb2.py`, `grow.py`, `controls_extremal.py` | Hard controls; `out/extremal.json` holds the configurations at the bound |
| `myenc.py`, `my_results.py`, `myctl.py` | Own encoder and reruns of R3 to R5 |
| `rupcheck.cpp` | RUP proof checker (`g++ -O2 -o rupcheck rupcheck.cpp`) |
| `authors_cnf_proofs.py`, `authors_14_5_rest.py`, `authors_enc_extra.py`, `run_authors.sh` | Runs on the authors' encoder |
| `extra.py`, `r6_tests.py`, `noR_proofs.py` | Section 2.5 |
| `t_checks.py`, `t_checks_sec3.py`, `small_checks.py` | Part T |
| `out/` | Every output quoted above; `out/authors/` holds the reruns of the authors' scripts |

Paths to the authors' code are passed as arguments or sit at the top of the shell scripts. Proof files were deleted after checking (several MB each); `PROOF=1 python3 my_results.py H V h` regenerates and rechecks them. Machine: 2 cores, python-sat 1.9.dev25.
