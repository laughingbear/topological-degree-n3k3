# REPORT — cold review HP3: cross-lemma structure, third unit for two far pairs, rule E (topological degree, n = 4)

Referee: Claude Fable 5.2, independent session, 2026-12-03 12:25–13:00 PT. Bundle reviewed: `review-HP3-2026-12-03.zip`
(CLAIMS-HP3-2026-12-03.md) and the two project records `topdeg-cross-lemma-handproof-2026-12-03.md` (record A) and
`topdeg-third-unit-V13-2026-12-03.md` (record B).

Every number below was produced in this session with my own encoder (`code/refenc.py`, written from §0 of the Theorem L claims;
it shares no code with `rad.py`). Each line names its log; the scripts are in `code/`, the proof files in `proofs/` of
`HP3-coldreview-2026-12-03.zip`. I read the bundle's code to learn what each instance is; I did not run it.

Environment: Python 3.13.18, PySAT 1.9.dev25. Solvers through PySAT: CaDiCaL 1.9.5 (`cadical195`), Glucose 4 (`glucose4`),
MiniSat 2.2 (`minisat22`), Lingeling (`lingeling`). Proof checker: drat-trim, github.com/marijnheule/drat-trim, commit 2e3b2dc
(2024-11-25), compiled here with gcc -O2. Machine: cloud container, 2 cores, 7 GB.

## 0. Verdict in short

- **Nothing computational in the bundle is wrong.** Every solver answer I re-ran came out the same (Parts A, B, C).
- **The per-ordering cross lemma (A3) now has proof files.** For each of the 8 pair-block orderings, "28 cross terms ≥ 11" is
  unsatisfiable already with (R) and GP **inside ten points** {y−2, y−1, y, x, x+1, z−1, z, w, w+1, w+2}; 16 DRUP proofs
  (two hypothesis sets × 8 orderings) all pass drat-trim. This is ready for an addendum.
- **A5 is true but mis-stated.** Slot y:8 plays no part. The real statement is a four-slot lemma on seven points, and I give a
  complete hand proof (§2.5). It is the first hand-checked piece.
- **A6's "36 deletion-minimal sets" is wrong as worded:** 32 of the 36 are not minimal. The one-pass deletion used is not valid
  for a loss that is not monotone. The smallest-set claim itself is right, and an exhaustive search sharpens it.
- **The negative conclusion of record A ("no hand proof by this route") is supported, but worded too strongly** for what was
  tested. I tested two further routes the author did not; both are negative as well (§2.8).
- **Record B is sound as exploration.** Its "Reading" paragraph states as fact what is only "no small family was found".
- **Rule E: 39 of 39 classes, and 72 of 72 positions including mirror images, agree** (my encoder, V = 11–21).

## 1. Item 1 — own encoder, validated on real configurations: CONFIRMED

`code/refenc.py`: bracket variables on 4-subsets; (R) as two clauses per five-set; GP as 16 clauses per (six-set, pair); slots
with half definitions (p ⇒ value +1; value −1 ⇒ m) or full equivalences; sums by sequential counters (the bundle uses totalizers).
A separate solver-free evaluator re-computes every slot value from a model with a different sign routine.

Validation (`logs/01_validate.log`): 40 random real configurations in an open half-space, V = 9–13, h = 2–4.
- (R) violations 0, GP violations 0 (a flipped bracket gives 69 GP violations; vectors not in a half-space give 18 (R) violations).
- w_u(χ^N) = deg(L^N) − deg(L^(N∪u)) for 1,588 terms, 0 mismatches (degree computed directly from the facets).
- 428 orderings: every ordering sum equals −deg(L^U), 0 mismatches.
- Encoder against evaluator with brackets fixed: "≥ S" SAT and "≥ S+1" UNSAT in 48 of 48 calls (two solvers).
- Lemma M form (value = p if p = q = τ_{j+1} = −τ_j) against the §0 slot definition: 12,000 random cases with twists and
  wrap-around, 0 mismatches (`logs/Z_final_checks.log`).

## 2. Item 2 — Part A

Instance: V = 21, (y,x,z,w) = (0,1,9,10), windows A = {18,…,4}, B = {6,…,13}; (R) on 4,368 five-sets and GP on 8,008 six-sets
(1,930,656 clauses). "Patterns" = no (R), no GP. Each maximum below: SAT at the value with the model re-evaluated without the
solver, UNSAT at value + 1 with **three** solvers (CaDiCaL 1.9.5, Glucose 4, MiniSat 2.2). Log `logs/A1_A3_A4_maxima.log`: 78 lines
CONFIRMED, 0 REFUTED.

| Claim | Result | Status |
|---|---|---|
| A1 CROSS: (R)+GP 40, patterns 44 | 40 (model: 0 (R), 0 GP violations) / 44 | CONFIRMED |
| A1 one fan 11, two fans 22, three fans 33 (all 14 subsets), = patterns | same | CONFIRMED |
| A1 12 touching groups: 12; 16 other groups: 32 | same | CONFIRMED |
| A3 each of 8 orderings: (R)+GP 10, patterns 12 | same, all 8 | CONFIRMED |
| A4 ordering (y,x,z,w): one fan 4, two fans 7, (y,x,z) 9, (y,x,w) 10, (x,z,w) 9, (y,z,w) 9 vs 10 | same | CONFIRMED |

**2.1 A2 (not asked; partly covered).** At the CROSS level loss is monotone, so deletion is valid there. My enumeration of
minimal lossy group sets (§2.8) found 279 of them, sizes 11 (70), 12 (52), 13 (98), 14 (55), 15 (4), none smaller. This agrees
with "one unit needs 11 groups". The enumeration did not finish, so "11 is the minimum" is not proved. "Loss 4 needs 20": not checked.

**2.2 Doubt 1 (CROSS = ½ Σ over orderings): CONFIRMED by hand and by count.** Fan u has state ∅ exactly when its pair comes
first and u is first in it; the other pair's internal order is free: 2 orderings. The same count holds for each of the four
states. So every one of the 112 (fan, state, slot) terms occurs in exactly 2 of the 8 orderings (counted: `{2}` in the log).

**2.3 A5: CONFIRMED, with a correction to the statement.** (`logs/A5_eightpoint.log`, `logs/A5b_A6_A7.log`, `logs/A11_small_cores.log`)
- Five slots on eight points: patterns ≤ 4 (5 UNSAT), (R)+GP on the eight points ≤ 3 (4 UNSAT); with **only** the GP relation
  {0,1,9,10,11,20}, pair (0,10): 4 UNSAT, 3 SAT. Three solvers each. No (R) is needed.
- Doubt 2: the brackets of the five slots use exactly the points {0,1,8,9,10,11,19,20}; y in state ∅ and w in state {y,x,z}
  are the prefixes of the ordering (y,x,z,w).
- **Correction.** The only pattern value vector with sum 4 is (1,1,1,0,1). Slot **y:8 is filler**: it shares no bracket with
  the relation. Without it: slots y:10, w:19, w:20, w:0 (seven points {19,20,0,1,9,10,11}) have pattern maximum 3 and maximum 2
  with the one relation. The five-slot set contains a smaller lossy set ({w:0, w:20, y:10}: patterns 2, (R)+GP 1), so it is
  not deletion-minimal.

**2.4 Hand proof (the requested derivation).** Write a = y−1, e = w+1, b = y−2; brackets are alternating ordered tuples.
Lemma M form: slot j of the fan of u in χ^N has value p if p = q = τ_{j+1} = −τ_j, else 0, with p = [u−1,u,j,j+1]^N,
q = [u,u+1,j,j+1]^N, τ_k = [u−1,u,k,u+1]^N.

**Lemma U (one-relation unit).** Let χ be a sign function satisfying the GP relation on {a, y, x, z, w, e} with pair (y, w).
Let v₁ = value of slot (w,e) of the fan of y in χ, and v₂, v₃, v₄ = values of slots (b,a), (a,y), (y,x) of the fan of w in
χ^{y,x,z}. Then v₁ + v₂ + v₃ + v₄ ≤ 2. (Free sign functions reach 3.)

*Proof.* With N = {y,x,z} the twisted signs of the fan of w are:
- slot (b,a): p = −[z,w,b,a], q = [w,e,b,a], τ_a = −[z,w,a,e], τ_b = −[z,w,b,e];
- slot (a,y): p = [z,w,a,y], q = −[w,e,a,y], τ_y = [z,w,y,e], τ_a = −[z,w,a,e];
- slot (y,x): p = −[z,w,y,x], q = [w,e,y,x], τ_x = [z,w,x,e], τ_y = [z,w,y,e].

Two neighbouring slots j, j+1 of one fan in one state cannot both have value +1 (the first needs τ_{j+1} = +, the second
τ_{j+1} = −). So v₂ + v₃ + v₄ ≤ 2, and a sum ≥ 3 forces v₁ = v₂ = v₄ = +1 and v₃ = 0. These give:
- v₁ = +1: [a,y,w,e] = +, [y,x,w,e] = +, [a,y,w,x] = −;
- v₂ = +1: [z,w,a,e] = −;
- v₄ = +1: [z,w,y,x] = −, [z,w,y,e] = −.

In slot (a,y): q = −[w,e,a,y] = −[a,y,w,e] = −, τ_y = [z,w,y,e] = −, τ_a = −[z,w,a,e] = +. So q = τ_{j+1} = −τ_j = −, and the
slot has value −1 unless p = [z,w,a,y] = +. Hence v₃ = 0 forces **[z,w,a,y] = +**.
The three GP terms for the pair (y,w) and the other points in the order x, z, e, a:
- T₁ = [y,w,x,z]·[y,w,e,a] = [z,w,y,x]·(−[a,y,w,e]) = (−)(−) = +;
- T₂ = −[y,w,x,e]·[y,w,z,a] = −(−[y,x,w,e])·[z,w,a,y] = (+)(+) = +;
- T₃ = [y,w,x,a]·[y,w,z,e] = (−[a,y,w,x])·(−[z,w,y,e]) = (+)(+) = +.

All three are equal: the relation fails. ∎

Checks of this proof: the seven bracket identities hold on 2,000 random sign functions (`logs/Z_final_checks.log`); the solver
confirms "v₁ = v₂ = v₄ = +1 and the relation ⇒ v₃ = −1" and that the relation alone is a verified minimal core
(`logs/A5b_A6_A7.log`, `logs/A11_small_cores.log`). A5's five-slot bound is Lemma U plus the trivial bound y:8 ≤ 1.

**2.5 A6: smallest set CONFIRMED; "36 deletion-minimal sets" REFUTED as worded.** (`logs/A5b_A6_A7.log`, `logs/A6_A7_checks.log`)
- {y:9, z:0, z:20}: patterns 2 (3 UNSAT), (R)+GP 1 (2 UNSAT), three solvers.
- Exhaustive search in the ordering (y,x,z,w): no lossy set of size 1 or 2 (406 sets); **exactly three of size 3**
  (of 3,276): {y:8, z:0, z:20}, {y:9, z:0, z:20}, {w:0, w:20, y:10}.
- All 36 sets of `cross_oneorder_decomp.json` are lossy, but **32 of the 36 are not minimal**: removing one group leaves a lossy
  set (8 of them contain one of the three 3-sets). Cause: loss = pattern maximum − (R)+GP maximum is not monotone in the slot
  set at the per-ordering level, so a single deletion pass does not end in a minimal set.
- Relation cores (minimality verified by trying every single deletion): the four-slot set of Lemma U needs 1 relation;
  {y:8, z:0, z:20} needs 3 (2 GP + 1 (R)); {y:9, z:0, z:20} needs 6; {w:0, w:20, y:10} needs 7. So "each individual unit has a
  short, hand-checkable reason" (record A §3) is shown for one set, plausible for a second, and not shown in general.

**2.6 A7: numbers CONFIRMED.** (`logs/A3_drup.log`, `logs/A6_A7_checks.log`)
- (i) Relation-level cores of "ordering (y,x,z,w) ≥ 11": 114 relations (21 (R), 93 GP) and 107 (19 (R), 88 GP), both verified
  minimal. Author: 96, 103, 103. Same order of magnitude. Note: all core relations lie in the ten points of §3.
- (ii) Among the 36 sets there are 64 disjoint pairs; the smallest max(a) + max(b) + max(rest) is 14 (totals 14–21). Same as claimed.
- (iii) Patterns with sum ≥ 12, and with sum ≥ 11, exist with all 36 sets below their pattern maxima (two solvers); no set is
  forced at either level. The three 3-sets are not forced either.

**2.7 Is the negative conclusion supported or overstated?** Supported in substance, overstated in wording.
- "The whole per-ordering statement needs about 100 relations": deletion-minimal, not minimum; a fair size estimate.
- "No decomposition into small lemmas" rests on 64 disjoint pairs of sets that are mostly not minimal, split into three
  integer parts. That is a narrow test. It does not exclude overlapping lemmas with weights.
- "The route is closed" should read "not found".

**2.8 Routes the author did not test (both negative).**
1. *Weighted small lemmas per ordering* (`code/a9_lp_route.py`, `logs/A9_lp_route.log`). Variables v_t ∈ [−1,1] for the 28 terms;
   inequalities Σ_{t∈S} v_t ≤ exact maximum of S for all |S| ≤ 3 (3,682, including the three lossy 3-sets). LP maximum 12.33 —
   above even the pattern maximum 12. A heuristic search for violated cuts with |S| = 4–6 found none. Inconclusive beyond size 3,
   but slot-sum lemmas of this size are far from enough.
2. *Packing at the CROSS level* (`code/a10_cross_packing.py`, `logs/A10_cross_packing.log`). There the pattern bound 44 is additive
   over the 28 slot groups (12 × 1 + 16 × 2) and loss is monotone, so a fractional packing of lossy sets of total weight > 3
   would prove CROSS ≤ 40. Enumeration (MARCO, 600 s, not complete): 279 minimal lossy sets, sizes 11–15; 168 maximal lossless sets,
   sizes 22–26. Packing LP value 1.71 (integer 2). If no lossy set has fewer than 11 groups the value cannot exceed 28/11 < 3.
   So "groups at their maxima" lemmas cannot give the four units.

I see no hand route. The useful change is different: the statement is small enough that its machine proof is short (§3).

## 3. Item 3 — DRUP proofs for the per-ordering form: DONE, all pass drat-trim

Statement proved for each ordering o of the 8: *no sign function on the 4-subsets satisfies the listed (R) and GP relations and
has the 28 cross terms of o summing to ≥ 11* (V = 21, (y,x,z,w) = (0,1,9,10)).

**Form 1, uniform hypothesis** (`code/a8b_tenpoint.py`, `logs/A3_tenpoint.log`, `proofs/ten_ord_*.cnf/.drup`): (R) on all 252
five-sets and GP on all 210 six-sets (15 pairs each) of T10 = {19,20,0,1,2,8,9,10,11,12} = {y−2,…,x+1} ∪ {z−1,…,w+2}.
CNF: 6,704 variables, 52,392 clauses.

| Ordering | DRUP lemmas (Glucose 4) | drat-trim | CaDiCaL 1.9.5 / MiniSat 2.2 / Lingeling | "≥ 10" |
|---|---|---|---|---|
| (0,1,9,10) | 252 | VERIFIED | UNSAT ×3 | SAT, evaluated 10 |
| (0,1,10,9) | 304 | VERIFIED | UNSAT ×3 | SAT, 10 |
| (1,0,9,10) | 218 | VERIFIED | UNSAT ×3 | SAT, 10 |
| (1,0,10,9) | 196 | VERIFIED | UNSAT ×3 | SAT, 10 |
| (9,10,0,1) | 231 | VERIFIED | UNSAT ×3 | SAT, 10 |
| (9,10,1,0) | 283 | VERIFIED | UNSAT ×3 | SAT, 10 |
| (10,9,0,1) | 282 | VERIFIED | UNSAT ×3 | SAT, 10 |
| (10,9,1,0) | 292 | VERIFIED | UNSAT ×3 | SAT, 10 |

The "≥ 10" models have 0 (R) and 0 GP violations on the ten points (evaluator).

**Form 2, small families** (`code/a8_drup.py`, `logs/A3_drup.log`, `proofs/ord_*.cnf/.drup/_family.json`): solver cores of the
16-point instance, 19–38 five-sets and 88–237 GP relations per ordering; CNFs of 2,934–5,356 clauses; DRUP 203–350 lemmas; all 8
VERIFIED by drat-trim; three other solvers UNSAT; "≥ 10" SAT with evaluated sum 10.

**Label invariance** (`logs/A3_tenpoint.log`): the ten-point statement (max exactly 10 for all 8 orderings) holds at all 20
rotations of the labels at V = 21 and at V = 17, 19 (two shapes), 22, 23, 24, 25 (two shapes): 224 instances, 0 deviations,
two solvers. This is evidence for weak point 1 of Theorem L, not a proof; the proof is the Lemma M form, which is written in
alternating brackets and does not see labels (checked above on 12,000 cases).

**Use in Theorem L.** The per-ordering form bounds the cross part of every single pair-block ordering by 10 per pair of pairs.
The averaging step of L4 ("the restricted state is uniform on four values") is then not needed for the cross slots.

What these files do not certify: that the CNF says what the lemma says. That rests on `refenc.py` (about 100 lines) and its
validation in §1. L1's own proof file (`cross_seed3.drup`) is not in this bundle and was not checked.

## 4. Item 4 — Part B

`code/b_thirdunit.py`; demand: (R) on every five-set, all 8 pair-block orderings ≥ K.

| Claim | What I ran | Status |
|---|---|---|
| B1 V = 13, both shapes, all GP: 11 SAT, 12 UNSAT | three solvers; the SAT models have all 24 orderings = 11, 0 violations (`logs/B1.log`) | CONFIRMED |
| B2 dropping GP through one free vertex: 12 SAT except v = 3 ((0,1,5,6)) and v = 3, 4 ((0,1,6,7)) | all 18 rows, two solvers; SAT models: block sums ≥ 12, 0 GP violations inside the family, 0 (R) violations (`logs/B2.log`) | CONFIRMED |
| B4 "≥ 3 of U" and "contains a whole pair": UNSAT (V = 13 K = 12, V = 15 K = 16, four shapes); "contains U": SAT | two solvers (`logs/B4.log`) | CONFIRMED |
| B5 minimal six-set families: 44 (V = 13 (0,1,6,7)), 64 (V = 15) | 42 and 60; also 53 for V = 13 (0,1,5,6); minimality verified; on all points; 3 or 4 points of U (`logs/B5.log`) | CONFIRMED (order of magnitude) |
| B6 (R) + contraction relations: f − 1 reachable, V = 11–17 | six shapes, two solvers; models: 8 block sums = law − 1, 0 violated contraction relations (`logs/B6.log`) | CONFIRMED |
| B7 relation cores: 80 ((0,1,6,7)), 115–118 ((0,1,5,6)) | 115 and 119, minimality verified; pairs s of all six kinds, 2–4 free–free (`logs/B7.log`) | CONFIRMED (order of magnitude) |

**B6, the loop.** The loop tests K = law − 1 first; that row is SAT in every case, which is all the claim "f − 1 still reachable"
needs. The later rows (law − 2, …) are implied and harmless. For "no unit beyond (R)" one also needs that (R) alone stops at
law − 1: I checked K = law UNSAT with (R) only (two solvers), and already for free sign patterns (Theorem C1).

**B2, wording.** "Drop GP through v" keeps (R) through v, as the claim says. 924 of the 1,716 six-sets remain.

**B4, one addition.** Six-sets with *exactly* three points of U: UNSAT for V = 13 (0,1,6,7) and both V = 15 shapes, but **SAT for
V = 13 (0,1,5,6)**. So at d = 4 the six-sets containing all of U are needed together with the three-point ones.

**B3: classification and budget CONFIRMED; the frequencies are sampler-dependent.** (`logs/B3.log`)
- Shapes: (0,1,5,6) has d = z − x = 4, d′ = 7; (0,1,6,7) has d = 5, d′ = 6. Theorem C1 needs d, d′ ≥ 4: valid for both (doubt 3).
  (The pair d = 4, d′ = 5 named in the task text is V = 11.)
- Against C1's proof: cross slots are j = z−1, z, w for the fans of P (j = y−1, y, x for P′); end triples are slots y+2, y+3
  of y with y+3 of x, and y−3 of y with y−3, y−2 of x. Code E uses exactly these. I also asserted that a slot is "cross" iff
  its edge meets the other pair (true for both shapes; no overlap between kinds at d = 4).
- Budget per pair: 6 cross × 1 + 6 middle × 2 + (6 end × 2 − 2 per triple × 2) = 6 + 12 + 8 = 26 = 4V − 26. Solver: free
  patterns reach N_P = 26 and N_P′ = 26, 27 UNSAT (two solvers, both shapes).
- My 80 extremal models (40 per shape, own sampler): all S = 11 in all 24 orderings, all N = 44. Splits (cross, middle, end):
  (4,4,0) 33, (8,0,0) 20, (2,6,0) 14, (6,2,0) 7, (6,0,2) 4, **(4,2,2) 2** — the last is not in the author's list.
  Qualitative claims hold: models with no middle deficit exist (P14(b) refuted), and all parts are even.

## 5. Item 5 — Part C

**C1 rule E: CONFIRMED.** (`code/c1_ruleE.py`, `logs/C1_ruleE_V*.jsonl`, `logs/Z_final_checks.log`)
Model: (R) on every five-set, GP on every six-set, ordering (0,1,t), K downwards from law + 1; first SAT = maximum.
I ran **every** t = 3 … V−2, so mirror images are tested separately.

| V | positions | classes | deficit 2 at t = (class representatives) | agree with rule E |
|---|---|---|---|---|
| 11 | 7 | 4 | 6 | 7 / 7 |
| 13 | 9 | 5 | 6 | 9 / 9 |
| 15 | 11 | 6 | 6, 8 | 11 / 11 |
| 17 | 13 | 7 | 6, 8 | 13 / 13 |
| 19 | 15 | 8 | 6, 8, 10 | 15 / 15 |
| 21 | 17 | 9 | 6, 8, 10 | 17 / 17 |

Total 72 of 72 positions, 39 of 39 classes, no class whose mirror images differ. In every SAT model all 6 orderings of U have
the same value (evaluator). Two solvers at V ≤ 19 (6.5 M clauses at V = 19); CaDiCaL 1.9.5 alone at V = 21 (13.1 M clauses).
The bundle's rows for V = 15, 17, 19, 21 (30 rows) equal mine. The V = 11, 13 rows of `topdeg-additivity-data-2026-12-03.md`
I did not compare line by line (COULD NOT CHECK that table); my own V = 11, 13 values fit the rule.
Small remark: `ps19_job020.jsonl` has one row with "sec": −1.3 (a clock artefact, no effect on the result).

**C2 job 020: partly checked.** (`code/c2_job020_spot.py`, `logs/C2_job020_spot.log`) I rebuilt the families from the definitions
(sizes 547, 1,410, 1,428, 1,365 as in the summary) and re-ran four SAT rows: minus_mids, arcplus_t220, arcplus_t000 (K = 17) and
ctl_arc_K18. All SAT; all 48 ordering sums evaluated equal K; 0 violations inside the family. The UNSAT rows (25–48 minutes each
on the PC) I did not re-run: COULD NOT CHECK. Two rows of the summary (minus_t210, minus_t220) are empty.

## 6. Item 6 — what is solid, what is overstated, wording, addendum

**Solid (independently re-derived, at least two solvers or a proof file):** A1, A3 (with proof files), A4, A5 in the form of
Lemma U (hand proof), the three lossy 3-sets, B1, B2, B4, B6, the C1 slot budget, rule E on 39 classes.

**Solid as size estimates only:** A7(i), B5, B7 (deletion-minimal, not minimum; different runs give 42–64 six-sets and 80–119 relations).

**Overstated or mis-worded — proposed changes.**

Record A (`topdeg-cross-lemma-handproof`):
1. §3, first bullet: replace the five slots on eight points by Lemma U: four slots y:10, w:19, w:20, w:0 on seven points
   {y−2, y−1, y, x, z, w, w+1}; patterns 3, with the one relation 2. Say that y:8 is not involved.
2. §3, second bullet: "36 distinct deletion-minimal one-unit slot sets" → "36 lossy sets from single deletion passes; 32 are
   not minimal. Exhaustive: no lossy set of size ≤ 2, exactly three of size 3."
3. §3, last line: "each individual unit has a short, hand-checkable reason" → "one unit (Lemma U) follows from a single GP
   relation, with a hand proof; the three 3-slot sets need 3, 6 and 7 relations."
4. §4 title and second bullet: "the route is closed", "No decomposition into small lemmas" → "no decomposition was found:
   64 disjoint pairs of the 36 sets give at least 14; slot-sum lemmas on ≤ 3 slots give an LP bound of 12.33; lossy group sets at
   the CROSS level have at least 11 groups in every case found, which caps a packing argument below 3."
5. §2 and §5: the proof file exists now; the hypothesis can be stated on ten points.

Record B (`topdeg-third-unit-V13`):
1. Item 3: say the frequencies depend on the sampler; add the split (4,2,2).
2. Item 4: "Deletion-minimal families: 44 and 64" → "deletion-minimal (not minimum); other runs give 42, 53, 60". Add the
   exception for exactly three points of U at V = 13 (0,1,5,6).
3. Reading: "it is not carried by any small set of relations" → "no small set was found (minimal cores of 80–119 relations;
   the minimum is unknown)". "A proof will need an idea that sums over the whole gap" is a guess; mark it as one.
4. Rule E paragraph: say "39 classes up to rotation and reflection; one ordering, all GP".

CLAIMS header: "single solver, no proof files" no longer holds for A1, A3, A4, A5, B1, B2, B4, B6.

**Addendum candidates.**
1. **Per-ordering cross lemma, ten-point form — ready.** Statement of §3 (Form 1), the 8 CNF + DRUP files, the drat-trim logs.
   Still needed in the text: the relabelling argument through the Lemma M form (the same argument as in Theorem C5), and one
   sentence that the windows only decide which 28 slots are counted while the relations live on the ten points. It can replace L1
   in Theorem L and removes the uniform-state step for cross slots.
2. **Lemma U with its hand proof — ready** as a remark ("one unit has a one-relation reason; the sum of four does not").
3. **Rule E — as a data table and conjecture only** (CHECKED, 39 classes, V = 11–21). No proof exists.
4. **Part B — not yet.** B4 and B6 could be recorded as CHECKED facts; the "global effect" reading is not a result.

**Not done in this review.** L1's own proof file; the UNSAT rows of job 020; "loss 4 needs 20 groups" (A2); a complete
enumeration of minimal lossy group sets; the V = 11, 13 table rows of the additivity record; even V for rule E.

## 7. Files (`HP3-coldreview-2026-12-03.zip`)

- `code/refenc.py` encoder and evaluator; `a0`–`a11` Part A (run in one kernel in this order: a0, a1, a5, a5b, a7, a9, a10,
  z_final_checks, a11); `a8_drup.py`, `a8b_tenpoint.py` proofs; `b_thirdunit.py` Part B; `c1_ruleE.py`, `c2_job020_spot.py` Part C.
- `logs/` every log quoted above; `logs/drat_*.txt` the 16 drat-trim outputs.
- `proofs/` 16 CNF + DRUP pairs and the 8 family lists. To re-check one: `drat-trim proofs/ten_ord_0_1_9_10.cnf proofs/ten_ord_0_1_9_10.drup`.
- `log.md` the session's cell record written by the compute service.
