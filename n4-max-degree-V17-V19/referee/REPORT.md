# Cold review, batch 46: record P504 (Fable), "lk ≤ m(m − 1) for every V-gon, V ≤ 15 and V = 17, 19"

Referee: fresh agent, 2026-12-17. Inputs read only (`docs/`, checksums verified OK at the start and the end; no .pyc written there).
All work is in `/home/claude/review46/work/` (`scripts/`, `logs/`, `cnf/`). Own code only: the encoder, the rigidity enumerator
and the L1–L3 checks were written from the definitions before I opened P504's scripts. The two independent lk methods are
batch 43 `rlib.lk_cone` (M1) and batch 45 `r45.lk_apex` (M2), imported read-only; M3 = my own vertex-test-vector count from the chirotope.
Solvers: CaDiCaL 2.1.3 (binary, proofs) and drat-trim 2e3b2dc from `/home/claude/review42/work/tools/`; python-sat 1.9.dev27 (already installed)
for the validation runs only.

## Verdict table

| item | verdict | errors |
|---|---|---|
| **T1** (\|lk\| ≤ m(m − 1) for every vertex map in general position, V = 5..15, 17, 19; sharp) | **CONFIRMED**. Independent encoding, DRAT proofs checked by drat-trim for **every** V in T1 | novelty wording E1 |
| C1 soundness of the reduction (L1, L2, L3) | **CONFIRMED** (hand check + 1120 exact polygons, 0 failures) | E2 (moderate, attribution: L1–L3 and the parity reduction are already published in the repo) |
| C2 independent re-implementation + DRAT | **CONFIRMED**: UNSAT of "J ≥ C(m,2) + 1" with VERIFIED DRAT proof at V = 5, 6, …, 15, 17, 19; SAT at C(m,2) for V = 5..13; two-sided validation on real maps | — |
| C3 rigidity (odd V = 5..13) and sharpness examples | **CONFIRMED WITH FIXES** (exactly 1 extremal chirotope at V = 5, 7, 9, 11, 13, with DRAT-checked exhaustiveness; 216 at V = 6, ≥ 2000 at V = 8; moment polygons lk = m(m − 1) for V = 5..22 by M1 = M2 = M3) | E5, E6 (minor) |
| C4 novelty / consistency with the published repository | **CONFIRMED WITH FIXES**: only **V = 17 and V = 19** are new (V = 17 was "computed but not reviewed"); V = 6, 8, 10, 12, 14, 15 are already published | E1 (moderate), E2 (moderate), E7 (minor) |
| C5 overclaims, wording; A′ | **CONFIRMED WITH FIXES**. A′ (Proof 1 and Proof 2) correct; I re-derived Proof 1's count by hand for every V | E1, E3, E4, E6, E8, E9 (minor except E1) |

No critical error. **No counterexample. T1 stands as stated, for every listed V, with independently checked proofs.**

**V with independently DRAT-verified proofs (own encoder, CaDiCaL 2.1.3 + drat-trim "s VERIFIED"): V = 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19.**
(V = 5 is trivial: one cell, the CNF contains the empty clause.) V = 16, 18 were not attempted (not claimed in T1).

## Errors

**E1 (moderate) — novelty of the values.** The record (T1 row, §2, plain-language summary) says the values at V = 6, 8, 10, 12, 14, 15 are
"new here". They are not. The published repository already states (n4-sparse-and-V14, Theorem M14 and the line after it): "D(V) is the
exact maximum on C(V,4) for every V ≤ 15", and the front page repeats "deg ≤ D(V) was already known for V ≤ 15". The repo's D(V) =
⌊(V−3)/2⌋(⌊(V−3)/2⌋+1)/2 equals C(m, 2), m = ⌊(V − 1)/2⌋, for every V (odd V = 2m + 1: b = m − 1; even V = 2m + 2: b = m − 1), so
T1's bound is exactly |deg| ≤ D(V). The repo also lists "the maxima on C(V,4) for V ≥ 16 (computed but not reviewed: 21 at V = 16, 28 at V = 17)".
**What is new if T1 is published:** max |deg| = 28 (|lk| = 56) at V = 17, now with a reviewed, DRAT-checked proof, and max |deg| = 36 (|lk| = 72) at
V = 19, not previously computed in the repo. By insertion monotonicity this gives only D(16) ≤ 28 and D(18) ≤ 36 (conjectured 21, 28).
Lower bounds are not new (the cyclic/same-sign constructions of n4-same-sign reach D(V) at every V). **Fix:** "V = 5..15: known (n4-sparse-and-V14
Theorem M14, n4-neighbourly); reproved here by a different method. New: V = 17 (previously computed, unreviewed) and V = 19."

**E2 (moderate) — attribution of L1, L2, L3 and the parity reduction.** These are in the published repo (front README):
twentieth addendum (n4-same-sign): the upper bound "counts, from one vertex, the facets whose cone contains the antipode of its vector: two of
them cannot share a triangle (a fold lemma)" = L1 + L2; fifth addendum / n4-two-removal Lemma A (used in Theorem M14): "removing one vertex
changes the degree by at most ⌊(V − 3)/2⌋" = L3's bound (⌈(V − 4)/2⌉ = ⌊(V − 3)/2⌋); twenty-first addendum (n4-prefix-law): "|deg| ≤ D(V) for
every map follows, by induction, from one inequality … needed only at even V" = the parity reduction; n4-sparse §7: insertion monotonicity.
The record calls L2 "standard" but presents L3 and "the conjecture is equivalent to its even-V half" as findings, and §8 proposes "odd case reduces
to even case" as a write-up headline. **Fix:** cite these addenda; present L1–L3 as known inputs. The mathematics is correct (C1).

**E3 (minor).** "No machine-checked proof log" (status line, §2, summary): now superseded — this review supplies DRAT proofs from an independent
encoding. The write-up should cite the referee proofs (and say Fable's own runs had none).

**E4 (minor) — internal inconsistency.** §7 "Survived: the Path Lemma (SAT-proved n ≤ 13)" vs §0 "n ≤ 14 and n = 16, 18". The latter is right
(V = n + 1 ≤ 15, 17, 19).

**E5 (minor) — wording of R.** "Exactly one uniform chirotope has lk = m(m − 1)": lk is not defined for an abstract chirotope. Precise form (what
was enumerated, and what I re-checked): exactly one uniform rank-4 chirotope on V labels satisfying the 3-term GP relations has J_a ≥ C(m, 2) at
the vertex test vector −C_a for every vertex a; it is the alternating one. Consequence for real maps (valid, since for real maps J_a = deg for all
a): lk = +m(m − 1) ⇔ all 4×4 minors of y_k = (−1)^k C_k positive; lk = −m(m − 1) ⇔ all negative. Novelty of R not checked beyond the READMEs given
(n4-gale-dual has a related equality statement at V = 9 for the vertex quantity x_v).

**E6 (minor) — §5, last paragraph.** "At V = 5..13 odd that implication [all s_ij = + ⇒ all minors positive, on the class] also follows from R
without the class hypothesis." R takes lk = m(m − 1) as input; getting lk = m(m − 1) from "all s_ij = +" on the class is Theorem A's value part,
which uses Steps 1–4 (Gantmacher–Krein). As written the sentence is unsupported (circular). Remove it or give the missing step.

**E7 (minor) — kills.** §1/§6/§7 pattern statements ("143 patterns occur", "2531 occur", the 2×2 block kill, the two-row induction kill, "N₊ ≤ C(m,2)"
kill) are over abstract chirotopes. The record says so for the N₊ kill but not for the others. I realised two of them with exact integer
configurations in general position (`t_C4_realise.py`, log): (a) n = 7 path, cells (2,5) and (3,6) positive containing w, (2,6) and (3,5) not
containing w — the 2×2 block rule is false for real configurations; (b) closed heptagon + generic w with 4 positive facets containing w (> C(3,2) = 3) —
"N₊ ≤ C(m,2)" is false for real maps. The two-row induction kill and the "occur" counts remain abstract-only; say so. Nothing killed is
used in T1.

**E8 (minor).** §2 quotes `sat_lk.py` V = 15 "lk ≥ 44 UNSAT in 22 s (terminal output before the restart; not re-run)" and `sat_exp.py` results
without logs. Harmless (superseded), but unlogged results should be marked or dropped.

**E9 (minor) — notation.** The record defines D(V) := max deg, while the repo defines D(V) := ⌊(V−3)/2⌋(⌊(V−3)/2⌋+1)/2 (the conjectured value).
Use the repo's symbol or rename, to avoid "D(V) ≤ D(V)"-type confusion in a write-up.

## Details

### C1. The reduction, by hand

*Theorem L* (Addendum 4 README): lk = 2n₀(u), n₀(u) = Σ over the V(V − 3)/2 facets (pairs of non-adjacent edges) of s_ij·[u ∈ int cone_ij],
s_ij = sign det(C_i, C_{i+1}, C_j, C_{j+1}), for every u with det(u, X, Y, Z) ≠ 0 for all vertex triples.

*L1.* u = −(C₀ + εC₁ + ε²C₂ + ε³C₃). (a) Genericity: det(u, X, Y, Z) = −Σ_f ε^f det(C_f, X, Y, Z); the lowest f ∈ {0..3} with C_f ∉ {X, Y, Z} gives a
nonzero coefficient by general position. Correct. (b) In a basis containing C₀ the C₀-coordinate of u is −1 + O(ε), so cones with generator C₀
never contain u. Correct. Remaining facets = pairs of non-adjacent edges among (1,2), …, (V−2, V−1) = the cells (i, j), 1 ≤ i, i + 2 ≤ j ≤ V − 2. Correct.
Additional remark (mine): for cells all of whose generators are path vertices, the first f is always 0, so membership is exactly that of −C₀;
the ε-terms only matter for genericity. Membership is decided by Cramer: u ∈ int cone(A, B, C, D) iff det(u, B, C, D), det(A, u, C, D),
det(A, B, u, D), det(A, B, C, u) all have the sign of det(A, B, C, D); hence a function of the chirotope of (u, C₁, …, C_n). Correct.
*Relaxation contains every real map:* for real vectors the 3-term Plücker identity [ab x₁x₂][ab x₃x₄] − [ab x₁x₃][ab x₂x₄] + [ab x₁x₄][ab x₂x₃] = 0
holds (checked on 200 random integer 6-tuples, exact); with all minors nonzero the three terms cannot share one sign. A real map with deg ≥ K gives
the uniform real chirotope of (u, C₁, …, C_n) with J(u) = deg ≥ K, a model. Using only the relations that contain label 0 is a further relaxation
(fewer clauses), so UNSAT there is stronger. Mirror (reflect a coordinate): all signs flip, memberships unchanged, J ↦ −J, so |deg| ≤ K − 1. Correct.

*L2.* If w ∈ int cone(A ∪ {p}) and int cone(A ∪ {q}), |A| = 3, then sign det(A, p) = sign det(A, w) = sign det(A, q); with the facet generator orders
this gives s′ = −s for (i, j)/(i+1, j), (i, j)/(i, j+1), (i, i+2)/(i+1, i+3), and for B_i/B_{i+1}. Checked by hand for each pair. Correct.

*L3.* Facets of Γ′ = Γ ∖ C₀ (re-indexed C₁ … C_{V−1}) are the cells plus B_i = (C_i, C_{i+1}, C_{V−1}, C₁), i = 2..V − 3, with sign
det(C_i, C_{i+1}, C_{V−1}, C₁) — this is exactly Theorem L's facet order for the closing edge of Γ′. u is generic for Γ′. So deg Γ = deg Γ′ − row.
A sequence of V − 4 values in {−1, 0, 1} whose consecutive nonzero entries alternate has |sum| ≤ ⌈(V − 4)/2⌉. Hence D(2m + 1) ≤ D(2m) + (m − 1),
and C(m − 1, 2) + (m − 1) = C(m, 2). Correct (and published, E2).

*Numerical check* (`scripts/t_C1.py`, logs `t_C1_seed7.log`, `t_C1_seed8.log`; 6 s + 62 s): 1120 + 112 exact integer polygons in general
position, V = 6..12, four families (random, alternating chart, moment curve perturbed by ±1 and ±3). For each: M1 = M2; J at the vertex test vector
of **every** vertex a (symbolic chirotope rule) = lk/2; an explicit integer u = −(N³C₀ + N²C₁ + NC₂ + C₃), N = 2³⁰, has the same chirotope and the
full facet sum with it equals lk/2 with zero contribution from cones through C₀; L2 on all adjacent cell pairs and consecutive B_i; L3 identity
with lk(Γ′) by M1 = M2 and the row bound. **0 failures.** Observed lk from −8 to 12, rows from −3 to 3.

### C2. Independent encoder and proofs

`scripts/enc.py` (mine): variables x_Q for sorted 4-subsets Q of {0 = w, 1..n}; 3-term GP clauses generated by brute force over the 64 sign
assignments of the six minors of each relation (forbid the 16 where the three terms are equal), with permutation signs for unsorted tuples;
P_c → (cell positive ∧ w inside), (cell negative ∧ w inside) → N_c; Σ P + Σ ¬N ≥ K + #cells (pysat CardEnc, sequential counter). Same structure as
P504's `pathlemma_sat.py` (read only after mine was written and run; no discrepancy found), different cardinality encoding (P504: totalizer).

Two-sided validation:
- `t_C2_validate.py` (35 s, log): 152 real maps V = 5..12 (random, perturbed moment, exact moment). The real chirotope of (u, path) satisfies every
  clause of the **all-relations** formula; with that chirotope as unit clauses the formula is SAT at K = J, SAT at K = J − 1, UNSAT at K = J + 1
  (0 failures), J = lk/2 by M2; J from −3 to 10.
- `t_C2_poscontrol.py` (log): SAT at K = C(m, 2) for V = 5..13, both gp = w and gp = all; the model's J recomputed by M3 (independent of the
  clauses) equals C(m, 2) exactly.
- `t_C2_cross.py` (log): UNSAT at C(m, 2) + 1 for V = 6..12 with (all relations, totalizer, Glucose 4), (w-relations, sorting network, MiniSat),
  (all relations, sequential counter, CaDiCaL 1.5.3). Negative control: without GP clauses SAT for V ≥ 8 (GP relations essential).

DRAT runs (`scripts/run_drat.sh`, logs `drat_V*_w_seqcounter.log`; CNF hashes in `logs/cnf.SHA256SUMS`, CNFs kept in `cnf/`):

| V | n | K | vars | clauses | CaDiCaL 2.1.3 | proof | drat-trim |
|---|---|---|---|---|---|---|---|
| 5 | 4 | 2 | 7 | 7 | UNSAT (empty clause) | — | VERIFIED (trivial) |
| 6 | 5 | 2 | 26 | 272 | UNSAT 0.01 s | 44 B | VERIFIED |
| 7 | 6 | 4 | 67 | 1,524 | UNSAT 0.01 s | 71 B | VERIFIED |
| 8 | 7 | 4 | 174 | 5,276 | UNSAT 0.01 s | 622 B | VERIFIED |
| 9 | 8 | 7 | 332 | 13,896 | UNSAT 0.01 s | 939 B | VERIFIED |
| 10 | 9 | 7 | 644 | 31,164 | UNSAT 0.05 s | 14 KB | VERIFIED |
| 11 | 10 | 11 | 1,049 | 61,996 | UNSAT 0.05 s | 17 KB | VERIFIED |
| 12 | 11 | 11 | 1,742 | 113,468 | UNSAT 2.4 s | 2.2 MB | VERIFIED 1.2 s |
| 13 | 12 | 16 | 2,574 | 193,920 | UNSAT 0.6 s | 0.2 MB | VERIFIED 0.4 s |
| 14 | 13 | 16 | 3,880 | 314,780 | UNSAT 77 s | 36 MB | VERIFIED 49 s |
| 15 | 14 | 22 | 5,369 | 488,664 | UNSAT 6.6 s | 4.6 MB | VERIFIED 2.5 s |
| 17 | 16 | 29 | 10,002 | 1,063,804 | UNSAT 88 s | 28 MB | VERIFIED 35 s |
| 19 | 18 | 37 | 17,147 | 2,083,176 | UNSAT 900 s | 185 MB | VERIFIED 283 s |

Each solve and each check is one job under `nice -n 19 timeout 1150`; all under 20 min. (A 16-cube split of V = 19 was prepared as a fallback with
an exhaustiveness checker, `make_cubes.py`/`check_cubes.py`; one cube ran, UNSAT 622 s + VERIFIED 301 s, log `cubes_A_V19.log`; the split was not
needed because the whole formula finished, and the cube files were deleted. Not part of the verdict.)

### C3. Rigidity and sharpness

`scripts/rigid.py` (mine): chirotopes on V labels, all 3-term GP relations, J_a ≥ C(m,2) at −C_a for every vertex a; enumeration with blocking
clauses; then the formula plus the blocking clause of the one solution, CaDiCaL + drat-trim (`logs/rigid_small.log`, `rigid_11_13.log`,
`rigid_drat.log`, `rigid_V8.log`):
- V = 5, 7, 9, 11, 13: exactly one solution, equal to the chirotope of the moment polygon (alternating), no negative facet; exhaustiveness
  UNSAT with DRAT **VERIFIED** at all five (V = 13: 8 s solve, 1 s check).
- V = 6: 216 solutions (0–4 negative facets) — matches the record. V = 8: capped at 2000 (0–7 negative facets seen); record says > 20,000.
Sharpness (`t_C3_moment.py`): C_k = (−1)^k(1, k, k², k³), V = 5..22: general position; lk by M1 = M2 = 2J(M3) = m(m − 1) at every V; no negative
facet at odd V; exactly the V − 3 closing-row facets negative at even V. Matches the record.

### C4. Novelty and consistency

See E1, E2. Method: the published proofs of V ≤ 15 use n4-neighbourly (V = 9, 11, 13), the depth law with the Radon-relaxation SAT (V = 12–14),
and two-removal Lemma A (V = 15). P504 encodes the twentieth addendum's one-vertex count with **both** facet signs directly as one chirotope SAT
question with one test vector. That is a different and much simpler certificate (V = 15 in seconds), close in spirit to the same-sign chirotope
relaxation of n4-same-sign and the chirotope SATs of the R1* addenda. Path Lemma: correctly labelled a conjecture; equivalent to D(n + 1) bound
(both directions hold: given any generic w and path, take C₀ = −w); SAT range n ≤ 14, 16, 18 confirmed by my proofs (E4 for the §7 slip).
Killed lemmas: see E7 (two kills now hold for real maps; none is presented as killed for real maps except with the abstract caveat missing).

### C5. A′ and wording

A′ Proof 1: with C_k = (−1)^k y_k and y totally positive, det(C_a, C_b, C_c, C_d) = (−1)^{a+b+c+d}·(+). For cell (i, j) I computed the four
Cramer numerators with −C₀: signs −(−1)^i, −(−1)^i, −(−1)^j, −(−1)^j against det = +, so −C₀ ∈ cone_ij ⇔ i and j odd, all such cells positive;
count C(m, 2) for both parities of V. With L1 this proves lk = m(m − 1) for every totally positive y, every V, with no reference map and no
connectivity. Correct. Proof 2 (Gr_{>0} is a cell, the matrices form a GL₄⁺-bundle over it, independence along a path keeps Γ, −Γ disjoint): correct;
wrap/closing edge handled correctly. The last paragraph of §5: E6. Other wording: E1, E3, E4, E8, E9.

## Compute log
Cloud container only, `nice -n 19`, each job under `timeout` ≤ 1150 s. Wall times: C1 checks ≈ 70 s; validation, positive controls, cross-checks
≈ 1 min; DRAT V = 5..15, 17 ≈ 5 min in total; V = 19 solve 900 s + check 283 s; cube trial 622 s + 301 s (fallback, discarded); rigidity
enumerations and DRAT < 30 s; moment polygons 2 s; realisation search 4 s. No network, no email, no git. `docs/` unchanged (sha256 check OK at the end).

## Plain-language summary
- The headline holds. I wrote my own version of Fable's computer test from scratch and had the solver write out a full proof for each case. An
  independent proof checker accepted every one, for 5 to 15 vertices and for 17 and 19. So the linking number of a polygon with its antipodal
  copy is at most m(m − 1) in all these cases, and the alternating moment polygons reach it.
- The by-hand steps (one vertex's view, adjacent cones cancel, deleting a vertex) are correct. I also checked them exactly on about 1,200 polygons.
  But they are not new: earlier published addenda of the project already contain them.
- The record overstates what is new. The exact maximum for every polygon with up to 15 vertices is already published. What is genuinely new is
  17 vertices (computed before, never reviewed) and 19 vertices (never computed). The method, one short SAT question per V, is new and much simpler.
- The uniqueness result also checks out, with checked proofs. For 5, 7, 9, 11 and 13 vertices, only the "convex curve" type reaches the maximum.
- Small fixes: cite the earlier addenda, correct one internal inconsistency, drop one unsupported side remark (§5) and add "for abstract chirotopes"
  to some kills. I showed with real examples that two of those kills also hold for real polygons.
