# Referee report — batch 19 (P419 part B, P420, P421, P422, P423), 2026-12-12

Package: `batch19-review-2026-12-12-pkg.zip`, SHA256 `e5336cde92b26fab70ebcb417e1e2330ecaec606946e2c11f52abd3b28bb5065`. All 217 files listed in `MANIFEST.sha256` pass.
Referee code and logs: `referee-batch19-2026-12-12.zip`. `sh run_all.sh` reruns everything from the unpacked zip in any folder (about 40 minutes on 2 cores). Set `PKG=<unpacked package>` to also run the comparisons with package data and the patched P423 rerun.
Ran in the Anthropic cloud container (2 cores; python 3, numpy, scipy, python-sat 1.9.dev27, gcc).

Everything marked OWN was computed with my own code: `core19.py` (chirotope, crossing pairs, cells, rows, exact LP certificate, blocks), `enc19.py` (CNF), and a DRAT checker `drat19.c`. No package code was imported. The package was used only as data: table lists, chirotope strings, P420's dumps, P423's hard-table files and the counterexample's vectors. The one exception is the deliberately patched rerun of P423's own driver in item 5.

## 0. Headline

- **Nothing in the batch is refuted.** Every number I rechecked reproduces exactly, by my own code, at N = 8, 9, 10 and 11.
- **The final UNSAT answers now have proofs.** The table enumeration at N = 8, 9, 10, every level of my level-stratified run at N = 9, 10, 11, and the per-table chirotope enumerations on all 793 hard N = 10 tables and 22 hard N = 11 tables each have a DRAT proof. CaDiCaL 1.5.3 produced the proofs, and my own checker verified every one. The checker rejects a deliberately broken formula (negative test).
- **(E_LP), hence (E), holds for every uniform rank-3 chirotope on 9, 10 and 11 labels. PROVED (computer-assisted, exact).**
  - The maximum exact LP value is 11 at N = 9 for U ≥ 15 (bound 12), 15 at N = 10 (bound 16) and 15 at N = 11 (bound 20).
  - Every certificate equals an exact rational primal value.
- **R1\* at k = 4 (Φ_true ≤ 16 for every generic planar path with N = 10) is PROVED, computer-assisted.**
  - It needs only the N = 10 computation. N = 9 and N = 11 are not used.
  - The reviewed chain it rests on is (E_LP) ⟹ (E) by Lemma 1 (⟹), then Φ_true ≤ Φ_edge (batch 16), with B(9) = 16 = k². §1(iv) lists exactly what it rests on.
- **(P_pack) is false at N = 10: CONFIRMED.** The counterexample is realisable, its LP value is exactly 15, and it is the only hard N = 10 chirotope where packing falls short.
- **Errors are wording, counting, process or robustness only (§9).** None of them changes a result.

## 1. Item 1 (OWN, on paper) — the table reduction

**Notation.**
- T is a crossing table: a set of pairs (i, j) with 1 ≤ i, i + 2 ≤ j ≤ n. U = |T|.
- χ is any uniform rank-3 chirotope on {0,…,n} whose crossing pairs are exactly T.
- For a pair p = (i, j), S_p = {i−1, i, j−1, j}. Since j − 1 ≥ i + 1, these are 4 distinct labels and p ↦ S_p is injective (i and j are the 2nd and 4th elements of S_p). So distinct crossing pairs are distinct variables of Q.

**(i) X ≤ U − 2m on Q.**
- Let b_1, …, b_m be full 2×2 blocks of T: b = {(i,j), (i+1,j), (i,j+1), (i+1,j+1)} ⊆ T with j ≥ i + 3. Assume they are pairwise crossing-disjoint, i.e. disjoint as sets of pairs.
- **Lemma G** (batch 17, assumed) applies to every χ with table T. The four sets S_p, p ∈ b, lie in the 6-set {i−1, i, i+1, j−1, j, j+1}. These are 6 distinct labels because j − 1 ≥ i + 2. Lemma G says they form one cell row with coefficient vector a_b, where a_b(S_p) = ι_p for p ∈ b and a_b = 0 elsewhere.
- By the definition of Q (the row inequalities |η_p − η_q + η_r − η_s| ≤ 2 for alternating positions in a cell, which is where Lemma 1 enters), a_b·η ≤ 2 for every η ∈ Q.
- Split X(η) = Σ_b a_b·η + Σ_{p ∈ T∖∪b} ι_p η_{S_p}.
  - The first sum is ≤ 2m.
  - The rest has U − 4m terms, each ≤ |η| ≤ 1, using disjointness and injectivity.
  - So X ≤ U − 2m on Q, for every χ with table T. Equivalently, this is Lemma 2 with y = 1 on the m rows: the residual is ι on the other U − 4m pairs.
- This uses only T and Lemma G. ι may differ between chirotopes with table T, but Lemma G gives a_b = ι for each one.

**(ii) The sufficient condition.** If m ≥ need = ⌈(U − B(n))/2⌉, then 2m ≥ U − B(n), so max_Q X ≤ U − 2m ≤ B(n). A table with U ≤ B(n) needs nothing, because X ≤ U trivially.

**(iii) Global sign flip.**
- Replace χ by −χ. Every Cramer vector changes sign, so the positive 4-sets are unchanged. Hence T, the cells and their cyclic orders (which depend on labels only), the rows and Q are unchanged, and ι ↦ −ι.
- Q = −Q, because the box is symmetric and rows come in ± pairs. So max_Q X(η; −ι) = max_Q X(−η; ι) = max_Q X(η; ι).
- Each 3-term GP condition is a statement about products of two signs, so it is invariant under χ ↦ −χ. So is each crossing indicator.
- Hence fixing χ(012) = + in the CNF loses no table and no LP value.

**(iv) What "(E_LP) for every chirotope on N labels" rests on.**
1. **Necessity of the 3-term GP sign conditions.** Every uniform rank-3 chirotope, in particular every sign map of a generic planar vector configuration, satisfies them. For realisable χ this is the determinant identity [xab][xcd] − [xac][xbd] + [xad][xbc] = 0. Only this direction is needed. If the clauses admitted extra non-chirotopes, they would only add cases to certify. So the converse (that 3-term GP characterises chirotopes) is **not** used, contrary to records/3 §5.3(1) and records/4.
2. **Correctness of the CNF.** It covers the GP clauses, the crossing indicators y_p ↔ "S_p positive", and the cardinality counter. Mine was validated by counts at N = 5, 6, 7 and N = 8. Every model was rechecked by an independent code path that recomputes the crossing set from the chirotope.
3. **Completeness.** The final formula (CNF + counter "U ≥ B + 1" + one exact blocking clause per listed table) is UNSAT. This now has a checked DRAT proof (§2).
4. **The exact block check** (a pure function of T) and **Lemma G**.
5. **For the hard tables:** completeness of each per-table chirotope list (UNSAT with the table fixed; now DRAT-checked), and an exact Lemma-2 certificate for each chirotope. The certificate's cells and rows are built from the chirotope. My code asserts that every 6-set's positive 4-subsets form a single cycle (sizes 0, 3, 4, 5, 6). This never failed on any chirotope I processed.
6. **The definitions of Q and X**, and (iii).

For **R1\* at k = 4**, add Lemma 1 (⟹), so edge-rule patterns are ±1 points of Q, and batch 16 (Φ_true ≤ Φ_edge). Nothing else is assumed: in particular, neither the Lemma 3 induction nor N = 9 or N = 11.

## 2. Item 2 (OWN) — re-enumeration of the tables

**Encoding** (`enc19.py`, own, written for this review):
- one variable per triple in lex order (true = +);
- for every x and every 4-set {a<b<c<d} ∌ x, the 16 assignments of the six signs that make [xab][xcd], −[xac][xbd] and [xad][xbc] all equal are forbidden by 6-literal clauses (alternation signs computed from the permutation parity);
- y_p is defined by 16 clauses as "the Cramer vector (χ(bcd), −χ(acd), χ(abd), −χ(abc)) has one sign";
- the counter is my own sequential counter with full equivalence;
- solver: CaDiCaL 1.5.3 (pysat).

**Validation** (`logs/validate19.log`), every model rechecked by `core19.crossing`:

| check | result | expected |
|---|---|---|
| N = 5 chirotopes | 192 | 192 |
| N = 6 chirotopes | 11,904 | 11,904 |
| N = 7 with U ≥ 5 | 17,882 | 35,764/2 |
| N = 8 with U ≥ 10 (`logs/ctl8_lp.log`) | 28,985 | 28,985 |

**Tables** (`tables19.py`; blocking clause = the exact clause y ≠ T over all pairs):

| N | B | tables with U > B | U histogram | vs P421 `sat_tables.json` |
|---|---|---|---|---|
| 8 | 9 | 139 | 10:116, 11:17, 12:5, 13:1 | (P421's 139) |
| 9 | 12 | **2,639** | 13:1884, 14:575, 15:136, 16:36, 17:6, 18:2 | **equal as sets** |
| 10 | 16 | **49,147** | 17:33386, 18:11065, 19:3233, 20:1074, 21:274, 22:89, 23:20, 24:5, 25:1 | **equal as sets** |

**Proof logs.**
- The final formula was re-solved from scratch with proof output: N = 10 has 488 variables and 71,072 clauses, and gives a 601,279-line DRAT proof.
- It was checked by `drat19.c`, my own forward checker. It checks every lemma by RUP, falls back to RAT on the first literal, and ignores deletions (sound: it checks against a superset).
- Result: **VERIFIED at N = 8, 9, 10** (`logs/proof_N*.log`; 276,065 lemmas at N = 10, all RUP).
- **Negative test:** dropping one blocking clause from the N = 9 formula makes the checker reject the same proof (`logs/drat19_negative_test.log`).
- `drat-trim` could not be used: auto mode blocked fetching it from GitHub. The checker is therefore my own code, not a third-party one. Its SHA-256 sums are in `logs/proof_files.sha256`.

**Second own route** (`levels19.py`, level-stratified with block clauses, see item 5):
- N = 9: 0 hard tables. N = 10: the same 793 hard tables as the plain route (equal as sets). N = 11: 22.
- Every level formula and every stopping formula at N = 9, 10, 11 is UNSAT with a verified DRAT proof (`logs/proof_levels_N*.log`).

**Non-SAT comparison at N = 9:**
- My SAT count of all N = 9 chirotopes with U ≥ 15 is 53,012 (15:41,050, 16:11,566, 17:368, 18:28).
- This equals P420's DFS-extender dumps **as a set**, with the same U on every chirotope (`logs/count9_U15_vs_P420.log`).
- The full N = 9 set was not enumerated by a non-SAT route here. The prompt said a direct extender is feasible, but P420's estimate of about 17 core-hours for U ≥ 13 rules it out on 2 cores. The SAT route with a checked proof replaces it.

## 3. Item 3 (OWN) — hard tables, chirotopes, exact LP

**Block check:** exact maximum crossing-disjoint full blocks (j ≥ i + 3) by branch and bound.

**Hard tables:**
- N = 8: 28 hard tables, holding 152 chirotopes, as P421.
- N = 9: **0** hard tables.
- N = 10: **793** hard tables, with U histogram 17:411, 18:15, 19:241, 20:30, 21:63, 22:11, 23:17, 24:4, 25:1. **Exactly as claimed.**

**Chirotopes on the N = 10 hard tables:** **28,649**.
- Equal as a set to P421's `n10_hard.txt` after normalising χ(012) = + (`logs/cmp_hard_N10.log`).
- Each per-table list is proved complete (793 DRAT proofs, all verified; `logs/proof_hard_N10.log`).

**Own exact LP** (`core19.lp_bound`):
- cells are built from the chirotope with the single-cycle assertion; Lemma-1 rows come from each cell's cyclic order;
- HiGHS supplies the duals, which are rounded to rationals, and the bound 2Σy + ‖c − Σ y a‖₁ is evaluated in Fractions;
- an exact rational primal point is also found and checked against every row.

| N | chirotopes | max certificate | > B | certificate = exact primal value |
|---|---|---|---|---|
| 8 | 28,985 (control) | 8 | 0 | all; (U, value) counts equal the batch-18 referee's exactly |
| 10 | 28,649 | **15** (B = 16) | **0** | **all 28,649** |
| 11 | 16,612 | **15** (B = 20) | **0** | all 16,612 (every one has value exactly 15) |

- The value 15 at N = 10 is reached on 5 chirotopes, all with U = 17. One of them is the (P_pack) counterexample.
- **N = 11:** 22 hard tables, all U = 21, equal as a set to P423's, and with P421's count. They hold 16,612 chirotopes, as P421; every per-table list was DRAT-verified. Max 15 ≤ 20.
- **Also P420's 4b (OWN LP on the 53,012 N = 9 chirotopes with U ≥ 15):** max **11** ≤ 12, all exact.

**(P_pack) on the hard sets** (`pack19.py`; own gadget finder and own exact maximum packing):
- N = 10: packing ≥ need on 28,648. It is short on **exactly one**: the §4 chirotope, with 0 gadgets.
- N = 11: packing ≥ need (need = 1) on all 16,612.
- So 1d, and P421's "(P_pack) holds for every chirotope on 11 labels", are CONFIRMED.

## 4. Item 4 (OWN) — the (P_pack) counterexample (`logs/ppack19.log`)

- **Realisable.** Exact integer 3×3 determinants of the ten given vectors are all nonzero. Their signs, in lex order, equal the logged string exactly (not its negation).
- **Crossing table:** U = 17 = B(9) + 1, so need = 1. It consists of 15 of the 16 pairs with j − i even ((2,8) is missing) plus (1,8) and (2,9).
  - This is P422's corrected wording. P421's prose "all 16 plus (1,8)" is wrong.
  - The table is invariant under reversal (i, j) ↦ (10 − j, 10 − i).
- **Gadgets:** 0 of type A. There are 35 half-rows (3 crossing members with coefficient ι), carried by 21 distinct non-crossing sets, and none of those sets carries both signs. So there are 0 gadgets of type B, even without requiring disjointness.
- **Exact LP = 15.** The certificate uses three rows with multiplier 1, in cells 012789, 234789 and 456789. They are chained through the non-crossing sets 2789 and 4789 and cover 8 crossing pairs, so those 8 terms are ≤ 6. A rational primal point attains 15.

## 5. Item 5 — P423's method (read, and rerun with one added assertion)

**(a) Block clause within a level: sound.**
- The level solver forces Σy = u exactly.
- The clause ¬(all y in the chosen `need` blocks) removes only tables with exactly u pairs that contain those blocks. Each such table has need(u) disjoint full blocks, so it is certified by Lemma G.
- *Robustness nit:* the MILP's chosen blocks are not asserted to be disjoint (`r.x > 0.5`). The MILP constraints imply disjointness, but an assertion costs nothing. A MILP failure would crash, not mislead.

**(b) Level termination: correct.**
- Levels run u = B+1, B+2, … with no gap.
- Exit happens only when a level is UNSAT at once **and** "at least u" is UNSAT, i.e. no table with U ≥ u is left.
- An empty level with larger tables remaining just moves on.

**(c) Class blocking in phase 2: sound, given one unchecked identity.**
- Let χ′ have the same table as χ and agree with χ on every triple inside the 6-sets of the rows with y > 0.
- Then χ′ has the same positive sets inside those 6-sets, hence the same cells, cyclic orders and rows. It also has the same ι on every crossing pair inside them.
- A crossing pair outside them contributes |ι| = 1 to the residual either way.
- So 2Σy + ‖c − Σya‖₁ is identical, and the clause is conditioned on the table.
- **The unchecked identity is that lib420's crossing set H equals the SAT table.** Both the objective and the `len(H) <= B` branch depend on it. If H ≠ table and len(H) ≤ B, that branch would set bnd = len(H) with no rows used and block the **whole table**.
- On hard tables (U > B) that branch is harmless exactly when H = table. **No assertion checks it.**
- **Rerun with the assertion added** (`code/p423_patch.py`, `logs/p423_patch.diff`):
  - N = 10: H = SAT table on all **9,564** chirotopes; 793 hard tables equal as a set to mine; max 15; 0 failures.
  - N = 11: H = SAT table on all **754** chirotopes; 22 tables equal; max 15; 0 failures.
  - In this cloud run the class counts equal P423's shipped cloud logs (9,564 and 754). SELFTEST's PC run gave 9,611 and 749; these counts are machine-dependent, as SELFTEST says.
- **No rows:** bnd = U > B on a hard table, which is logged as a failure and blocks only that chirotope. Correct.
- **Rounding of y:** limit_denominator(2000), clipped at 0, then evaluated exactly. That is valid for any y ≥ 0. Rounding can only loosen the bound, and a loosened bound above B is reported as a failure, never hidden.

**Is P423's N = 11 a valid independent confirmation of P421's?** **Yes, as a second route.**
- It shares no code with P421 (sat421 and lib18), and it reproduces the 22 tables and LP max 15.
- It is not independent of P422: it shares b422 and lib420. Its UNSATs were not proof-logged, and the H = table identity was unasserted. My patched rerun closes the latter.
- My own route (levels19 + DRAT + own LP) is a third, fully independent confirmation.

## 6. Item 6 — P420

**The 128-bit fix:** CONFIRMED by reading.
- In `ext420b.c` the mask type is `unsigned __int128`. Every bit operation uses it (`chi>>idx`, `((u64)1)<<idx`), and the printer splits it into hi and lo. No 64-bit shift or cast is left.
- My SAT count independently reproduces P420's U ≥ 15 set as a set (§2).

**The void dumps fed no result:** CONFIRMED.
- They were read only by `run420.py`, whose two runs stopped on lib420's "not 2-regular" assertion (`run420_part*.stdout_void64`). Both flags files are empty.
- The result logs come from `ana420.py` on the `n9T15_*` and `n9share50_*` dumps (`jobs420.cmd`).
- The only number derived from the 64-bit run is the planning estimate "about 38,000" (NOTE 1). It fed P420's scope decision and P421's prediction, not any result.

**ctl420 rerun:** not done (the P419 N = 8 dumps it reads are not shipped). My own N = 8 control reproduces the same (U, value) distribution.

**lib420 robustness nit:** the cell walk asserts 2-regularity and that the last member is adjacent to the first. It does not assert that the walk visited every member. A cell made of two disjoint triangles would pass with a repeated order. This never occurs (my code checks it and found no such cell). No effect.

## 7. Item 7 (optional) — surviving candidates

**(D-end), OWN exact LP** on γ and on both two-vertex end minors, for all 28,649 hard N = 10 chirotopes (`logs/dend_N10.log`):
- **0 violations**, and none even at zero margin. The minimum over ends of Φ(γ) − Φ(minor) − (n − 2) is at most −2/3.
- The both-ends form also holds on all of them.
- All values are exact.

**(P_gen)** was not tested (it needs an ILP over row families).

**Which is the better target?**
- (D-end) needs no structural dual, and it goes straight through Lemma 3's induction.
- On the hardest N = 10 set it has slack (≥ 2/3), whereas P421 saw zero margin at N = 8.
- (P_gen) is a combinatorial certificate family that already needs chains and trees at N = 10, with no bound on their shape. I would aim at (D-end) first, as an LP-value statement about one end.

## 8. Item 8 — process

**P421.**
- Only T0–T5 were preregistered. PH1–PH9 are post-hoc, each labelled before running, apart from three disclosed exceptions:
  1. the N = 7 set (NOTE 1);
  2. the switch to table-level enumeration, cell 16, run before NOTE 6;
  3. cells 19 and 20 (second-solver check, counterexample examination), run before NOTE 7.
- For an exhaustive, exactly certified computation these deviations carry no selection risk. The headline is a deterministic enumeration that has now been reproduced by independent code with proofs. Disclosure was adequate.
- **Misreported or inconsistent predictions** (§9 E2, E3):
  - §8 marks T5's "(E_LP) at k = 4 by a finite argument (5 %)" as **done**. The prereg separated a finite argument from an exhaustive N = 10 run, which it said was "to be sized here, not run". The result came from post-hoc PH4, so T5 should read "not met; achieved via PH4".
  - The T3 prediction "(P_pack) holds on P420's N = 9 set" is reported "met … by my own enumeration". The tested set was substituted (stronger statement, but not the preregistered test).
  - The count "U − 2ν\* > Φ_LP" appears as 24 of 568 in prereg NOTE 2, but as 19 in records/3 §4 and NOTE 4. The record should say which is right. I did not recompute it.

**P422.** Prereg 21:13, NOTE 1 21:19, RESULT 21:25. All predictions are reported correctly. Its "own LP (lib420)" is P420's code, and its GP generation follows ext419. It is independent of P421, not of P420 or P423. Wording only.

**P423.** The N = 9 and N = 10 controls and the N = 11 run started before the 21:38 entry. This is stated first, and the N = 11 result was unseen when the entry was written. Acceptable. P1 (22 tables, no LP > 20) is MET, as reported.

**P420.** The scope amendment (NOTE 3, 20:19) came after the bug (NOTE 2, 20:16) and before any N = 9 result (NOTE 4, 20:57): correct. Part B was cancelled for a stated reason before starting. The stale log labels are disclosed.

**P419 part B:** evidence only, not rerun. B4 died from a full disk and was not relaunched; this is disclosed.

## 9. Verdicts and errors

| claim | verdict | basis |
|---|---|---|
| 1a encoding | CONFIRMED | own encoding: same counts; N = 8 set |
| 1b 2,639 / 49,147 tables | CONFIRMED | own enumeration, equal as sets, DRAT-verified |
| 1c 0 / 793 / 22 hard tables | CONFIRMED | two own routes; equal as sets to P423's |
| 1d 28,649 / 16,612, certified | CONFIRMED | own LP: max 15 / 15, all exact; per-table completeness proved |
| 1e (E_LP), (E) on 9, 10, 11; R1\* k = 4 | CONFIRMED | §1(iv) |
| 1f (P_pack) false at N = 10 | CONFIRMED WITH FIXES | table wording (P422's fix is right) |
| 1g refuted rules other than (P_pack); (P_gen) | NOT CHECKED | (D-end) tested: holds on the N = 10 hard set |
| 1h statistics | NOT CHECKED | |
| 2a–2d (P422) | CONFIRMED (2c LP max 15, packing short on exactly 1) | |
| 3a method | CONFIRMED WITH FIXES | add the H = table and block-disjointness assertions |
| 3b N = 9, 10, 11 | CONFIRMED | class counts are machine-dependent |
| 3c N = 12 phase 1 (36,114) | NOT CHECKED | outside scope |
| 4a lib420 / control | CONFIRMED by own equivalent control | ctl420 not rerun |
| 4b 53,012, max LP 11, (P_pack) | CONFIRMED for the count and the LP (own) | packing on N = 9 not rechecked beyond 0 hard tables (which implies it) |
| 4c 64-bit bug | CONFIRMED | |
| 5a, 5b (P419 B) | NOT CHECKED | evidence only |

**Errors (location → fix):**
- **E1** records/3 §6 (and §0, §7, prereg NOTE 7): the table is "15 of the 16 even pairs ((2,8) missing) plus (1,8), (2,9)", as P422 already says.
- **E2** records/3 §4 vs prereg NOTE 2: "19" vs "24" structures with U − 2ν\* > Φ_LP. One of them is wrong.
- **E3** records/3 §8 rows T5 and T3: misreported as met (see §8).
- **E4** records/3 §5.3(1) and records/4 "what it still rests on": the 3-term GP *characterisation* is not needed. Only the trivial necessity is (§1(iv)1).
- **E5** records/3 §5.3(2) and records/4, 5: "no proof log". Superseded: the referee's DRAT proofs now cover every UNSAT the claims use at N = 8–11.
- **E6** records/3 §0 and §7: R1\* at k = 4 needs only N = 10. N = 9 and N = 11 are separate results and are not ingredients.
- **E7** t423.py: no assertion that lib420's H equals the SAT table, though soundness of the `len(H) <= B` branch and of class blocking depends on it. No assertion that the MILP blocks are disjoint. Empirically fine (§5).
- **E8** lib420 `structure`: the cell walk does not check that every member was visited. No effect.
- **E9** records/4 "own LP (lib420)": it is P420's code. P422 and P423 share it.

## 10. Is "R1\* at k = 4" proved?

**Yes, computer-assisted.** For every generic planar path with N = 10, Φ_true ≤ 16 = k².

It rests on:
1. batch 15 (the planar model and R1\* ⟺ Φ ≤ k²) and batch 16 (Φ_true ≤ Φ_edge);
2. Lemma 1 (⟹), batch 18;
3. Lemma G, batch 17;
4. the necessity of the 3-term GP conditions;
5. the referee's CNF, validated;
6. one DRAT-verified UNSAT for the table list, plus 793 DRAT-verified UNSATs for the hard-table chirotope lists;
7. 28,649 exact Lemma-2 certificates (max 15), each equal to an exact primal value.

Independent confirmations: P421 and P422 (two further encodings and LP codes), and P423 (third route, level-stratified). The DRAT checker is my own code; running drat-trim or cake_lpr on `out/final_N10.{cnf,drat}` (regenerated by `run_all.sh`; SHA-256 in `logs/proof_files.sha256`) would remove the last single-author link.
