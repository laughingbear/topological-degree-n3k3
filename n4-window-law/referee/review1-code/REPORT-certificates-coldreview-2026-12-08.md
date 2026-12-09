# Cold review: certificates-review-2026-12-08 (rung-3 window law, gap lemma for all rungs, 222 hand proof, glued windows)

Referee: Claude (Fable 5.1), fresh session, 2026-12-08 evening. Nothing from the package's own checkers or generators is relied on;
every verdict below rests on scripts written in this session from section 0 of `README_REVIEW.md` (zip `referee-certificates-2026-12-08.zip`,
file list at the end) or on hand computation written out here.

## Verdict table

| Item | Verdict | One line |
|---|---|---|
| A0 (H1, H2, H3) | **CONFIRMED** | Hand derivation with the permutation signs written out (section 1). Pattern list for a full column is complete. |
| A1 (two full ⇒ third ≤ 1, R = 6) | **CONFIRMED** | 28/28 certificates accepted by my checker (553 relation uses), wrapper exhaustive: 0 non-excluded patterns; 150/150 mutations rejected; independent SAT: gain ≥ 8 on 3 columns UNSAT. |
| A2 (L₃(5) ≤ 11) | **CONFIRMED** | Word reduction re-derived by brute force; 80/80 files complete on my checker (1812 statements, 2854 propagation steps incl. 43 nested lemma nodes), cover exhaustive; 6674/6674 mutations rejected; independent SAT: gain ≥ 12 on 5 columns UNSAT. **"At rung 3, five consecutive columns gain at most 11" stands on my own checker** (and separately on my own SAT encoding). |
| B1 (pairs away from the end) | **CONFIRMED WITH FIXES** | Steps (a), (b) and the five planar relations re-derived; the planar argument as written needs i′ ≥ i + 4 (b < p); distance 2 follows from step (a) alone — one sentence to add. |
| B2 (end pairs by blocks) | **CONFIRMED** | TOP / WALK / BOTTOM / PLUS re-encoded independently; all hold at R = 6, 8, …, 16 in both orders (42 end pairs, 150 block instances). |
| B3 (R ≤ 12 ⇒ all rungs) | **CONFIRMED WITH FIXES** | As written it is a sketch. My fingerprint computation shows the active propagation problem of each block is literally the same structure (one isomorphism class per block and order type) at every position for R = 6…20; with an explicit invariance lemma and the two missing pairs below it is a proof, not a plausibility argument. |
| C1 (222 hand proof) | **CONFIRMED** | All 18 steps (A1–A9, B1–B9) and both lemmas checked by hand with the permutation signs (section 4). No error. |
| C2 (glued windows) | **CONFIRMED** | Soundness argument of "violation ⇒ no potential on S" is correct (section 5). Re-run on my own implementation: all 13 one-sign tests reproduce (12 violate at k = 3, 456J only at k = 5), A37 = 8 > 7 at k = 3, core13 = 9/14, S23a = law at k = 3, 5, 7, full state = law. |
| D (corrections) | **CONFIRMED** | No claim in A–C leans on an uncorrected statement (section 6). |

Summary: no refutation. The mathematics of Parts A and C is solid and now rests on referee-written code; Part B is a correct proof once two
small gaps in the *write-up* are closed (the distance-2 pairs and an explicit statement of the transfer lemma). Residual risks are listed
per item; none is a known hole.

---

## 0. What "the system" is, and what the conclusions mean

All results are about the relation system "F_R + two sets": the three-term relations of every 6-subset of {0..R} ∪ {c, c+1} and of the
two sets {0,1,R,R+1,c,c+1}, {0,R−1,R,R+1,c,c+1}, for each column pair of the window. Every chirotope satisfies all three-term relations,
so every upper bound below holds for all GP (uniform) chirotopes; lower witnesses found by SAT are only witnesses *for the relaxed system*
and say nothing about realizability — the README does not claim otherwise.

Finite checks used as proofs for all sizes — the complete list:
1. Part A: none. Everything is at rung 3 and windows k ≤ 6; the README explicitly claims nothing for k ≥ 7 or rung 4.
2. Part B2/B3: the blocks are checked at R ≤ 12 (by me at R ≤ 16) and transferred to all j by an order-type argument. This is the only
   place where a finite computation carries an "all sizes" claim. See B3 below for why the transfer is valid and what must be written down.
3. Part C2: "S23a keeps the glued maximum at the law for k = 3, …, 13" is finite and is presented as such ("Not claimed: a potential for all k").

---

## 1. A0 — the hand facts (CONFIRMED)

Conventions (§0): + sink at cell (r, k) = (r, r+1, c, c′), c = c_k, c′ = c_{k+1}: χ(r, r+1, c, c′) = +1 and the four ordered 0-replacements
are −1. Sorting them: (0, r+1, c, c′) is sorted ⇒ **χ(0, r+1, c, c′) = −1**; (r, 0, c, c′) → one transposition ⇒ **χ(0, r, c, c′) = +1**;
(r, r+1, 0, c′) → 0 moves two places (sign +) ⇒ **χ(0, r, r+1, c′) = −1**; (r, r+1, c, 0) → 0 moves three places (sign −) ⇒
**χ(0, r, r+1, c) = +1**. These five signs agree with the README's chains and with the 222-handproof conventions.

**H1.** Rows r and r+1 both + sinks of column k: the first gives χ(0, r+1, c, c′) = −1, the second (with r+1 in the role of r) gives
χ(0, r+1, c, c′) = +1. Contradiction. ✓ Hence + sinks are pairwise non-adjacent, at most j of them in 2j rows, gain ≤ #+ ≤ j, and gain = j
forces #+ = j, #− = 0. The non-adjacent j-subsets of {1..2j}: write the rows r₁ < … < r_j and d_t = r_t − (2t − 1); then d_t ≥ 0,
d_{t+1} ≥ d_t (from r_{t+1} ≥ r_t + 2) and d_j ≤ 1, so d is a non-decreasing 0/1 sequence: exactly j + 1 patterns, g = number of zeros,
rows 1, 3, …, 2g−1, 2g+2, …, 2j. ✓ Complete case list.

**H2.** Row r a + sink in columns k and k+1: column k gives χ(0, r, r+1, c_{k+1}) = −1 (the c′ replacement), column k+1 gives
χ(0, r, r+1, c_{k+1}) = +1 (the c replacement). Contradiction. ✓ Two consecutive full columns therefore have disjoint sink sets; among
the j+1 patterns, pattern g ≥ 1 contains row 1, so its partner must be g′ = 0 (all even rows), which forces g = j. Only {A, B}. ✓

**H3.** gain = j with #+ = j and #− = 0: every non-pattern row is neither a + nor a − sink. ✓ (trivial)

Residual risk: none.

## 2. A1 — two full columns ⇒ the third gains ≤ 1 at R = 6 (CONFIRMED)

My checker `check_A1.py` (engine `myprop.py`) re-implements from §0: alternating extension, cells and 0-replacements, the three-term
relation as a constraint "not all three terms equal" with the only sound propagation (two terms known and equal + one sign of the third
term known ⇒ the other is forced; three equal ⇒ contradiction), unit clauses, and fixpoint. A statement is accepted only if every used
relation's 6-set is in the system for a 3-column window, every used fact is a hypothesis of that statement (full-column sinks /
non-sinks at the right rows, the pair's sinks, the form's "not − sink" rows), and each step reaches a contradiction from the hypotheses
+ earlier lemmas + the negated lemma. All uses are validated before propagation runs.

Result (`logs_A1.txt`): 28 certificates, 553 relation uses, all accepted; wrapper over the 20 configurations × all 3⁶ sink patterns of the
free column with gain ≥ 2 respecting H1/H2: 0 non-excluded. The two form-W statements (cols [1,·,2] and [2,·,1], pair (2,5), 41 relations)
are the "3 2 3" unit; accepted.

Mutation test (`mutate.py`, `logs_mutations.txt`): flipping a lemma sign, dropping a relation, dropping a fact, adding a non-hypothesis
fact, changing the pair, adding a relation outside the system — 150/150 rejected.

Independent cross-check, my own SAT encoding (`sat_cross.py`, `logs_sat_cross.txt`): R = 6, K = 3: gain ≥ 8 UNSAT, gain ≥ 7 SAT
(witness 1 3 3). So "L₃(3) ≤ 7" holds in F_R + two sets on a second, solver-based route as well.

Residual risk: the wrapper uses H1 and H2 (hand facts) to prune free-column patterns; the SAT cross-check does not use them and agrees.

## 3. A2 — five columns gain at most 11 at R = 6 (CONFIRMED)

**Word reduction, re-derived.** Brute force over integer 5-words with letters in −6..3, every 3-window ≤ 7, sum ≥ 12 (`check_A2.py` (1)):
exactly the 9 words 23133, 23223, 32133, 32223, 32232, 33033, 33123, 33132, 33133. Their full-column sets: {1,2,4}, {1,2,4,5}, {1,2,5},
{1,4}, {1,4,5}, {1,5}, {2,4,5}, {2,5}. **Finding:** the inclusion-minimal sets are only {1,4}, {1,5}, {2,5} with T = 6; the four
T = 3 families of the README are subsumed (a word in family {2,4,5}, T = 3 has free sum ≥ 3 + 3 = 6 for S = {2,5}). So 48 of the 80
configurations already carry the proof; the other 32 are redundant but harmless. Not an error — the 7 families and the 80 configurations
are exactly the admissible pattern choices for the README's families (adjacent full columns must be {A, B}; non-adjacent arbitrary g):
my enumeration gives 80 and every file is present.

**Statements.** 1812 statements, 2854 propagation steps, 9 tree statements with 43 nested lemma nodes — all accepted with the same
engine and the same hypothesis discipline as A1 (`.` cells may use both non-sink clauses; `+`/`−` cells only their sink units).
**Cover.** My own DFS over all 3^(6·#free) joint patterns with gain ≥ T, pruned only by "contains an already refuted partial pattern"
and by the trivial gain bound: every file covers. Nodes visited are logged (`logs_A2.txt`, `logs_A2_authors80.txt`).
Mutations: 6674/6674 rejected (`logs_mutations.txt`).

Independent cross-check by SAT (`logs_sat_cross.txt`): R = 6, K = 5: gain ≥ 12 UNSAT (0.8 s), gain ≥ 11 SAT (witness 1 3 1 3 3).
Also K = 4: ≥ 11 UNSAT / 10 SAT; K = 6: ≥ 15 UNSAT / 14 SAT; K = 1, 2: 3 and 6 are exact. So in F_R + two sets the window law
L₃(k) = 3, 6, 7, 10, 11, 14 is **exact** for k = 1..6 (upper bounds by certificates for k ≤ 5 and by arithmetic for 4, 6; lower witnesses by SAT).
Rung-2 sanity: R = 4, K = 3: ≥ 6 UNSAT / 5 SAT (consistent with C1's lock word 222); K = 5: ≥ 9 UNSAT / 8 SAT.

**Explicit statement requested:** "At rung 3, five consecutive columns gain at most 11" (in the system F_R + two sets) stands on my own
checker of the shipped certificates, and independently on my own SAT encoding.

Residual risk: both routes assume the §0 conventions are the intended ones; the two shipped checkers (run once for comparison only) agree.
The T = 3 files are redundant; if a future generator drops them nothing is lost.

## 4. Part B — the gap lemma for every rung

Setting (README numbering): columns 1, 2 = c₀c₁, c₁c₂ full (A B or B A), column 3 = c₂c₃ with + sinks at i < i′. In order A B the
column-3 sinks are at even rows (H2), in B A at odd rows.

### B1 (CONFIRMED WITH FIXES)

**Steps (a), (b)** (`partB.py steps`, `logs_B_steps_summary.txt`, chains in `logs_B_steps_chains_R8.txt`). My propagation, restricted
to the six relations with σ ∋ middle vertex of the triple over the three column pairs, with all sink facts of columns 1–2 and the non-sink
clauses on the triple's rows, derives the goal sign in 9 lines. Where they hold, R = 6..16, both orders:
A B: (a) at every even i ≤ 2j−2; (b) at every even i ≥ 4; (b) FAILS at i = 2 and at i = 2j (the triple {2j−1, 2j, 2j+1} exists as a
special set but there is no column-2 sink at row 2j+1). B A: (a) at every odd i with 3 ≤ i ≤ 2j−3; (a) FAILS at i = 1 and i = 2j−1;
(b) at every odd i ≥ 3. This reproduces the package's `p303_verify` tables exactly. Two lines of the R = 8 chain at i = 2 checked by hand
(each term's permutation sign written out) — see `logs_B_steps_chains_R8.txt` and section 1 for the sign rules.

**The five planar relations, by hand** (A B; [x,y] = χ(0,c₂,x,y)). From the column-2 (odd-row) sinks: [r,c₁] = χ(0,r,c₁,c₂) = + (c₂ moves
two places), [r+1,c₁] = −, [r,r+1] = χ(0,r,r+1,c₂) = −. From a column-3 sink at i: [i,c₃] = −χ(0,i,c₂,c₃) = −, [i+1,c₃] = +, [i,i+1] = +.
With a = i, b = i+2, p = i′−1, q = i′ (a, b, q even; p odd): [a,c₁] = − (sink at a−1 ≥ 1), [b,c₁] = −, [a+1,b] = −, [p,c₁] = +, [q,c₁] = −,
[p,q] = −, [a,a+1] = +, [a,c₃] = −, [a+1,c₃] = +, [q,c₃] = −; steps (a), (b): [b,c₃] = +, [p,c₃] = −.
1. σ=(0,c₂) on (a,a+1,b,c₃): (+)(+), −[a,b](+), (−)(−) = +, −[a,b], + ⇒ [a,b] = +. ✓
2. case [b,q] = +: (a,b,q,c₁): (+)(−), −[a,q](−), (−)(+) = −, +[a,q], − ⇒ [a,q] = +; (a,b,q,c₃): (+)(−), −(+)(+), (−)(+) = −, −, − ⊥. ✓
3. case [b,q] = −: (b,p,q,c₁): [b,p](−), −(−)(+), (−)(−) = −[b,p], +, + ⇒ [b,p] = +; (b,p,q,c₃): (+)(−), −(−)(−), (+)(−) = −, −, − ⊥. ✓
All five 6-sets are in F_R. In order B A the same table holds verbatim (column 2 = A has even sinks; a, b, q odd, p even; [a,c₁] = −
needs the sink at a−1 ≥ 2, i.e. i ≥ 3 — the README's condition).

**Fix 1 (write-up).** The three planar steps need b < p, i.e. i′ ≥ i + 4. "Any distance" is still true, but distance 2 needs its own
line: for i′ = i + 2, step (a) at i gives [i+2, c₃] = + while the sink at i′ = i+2 gives [i′, c₃] = −: contradiction (A B). In B A use
step (b) at i′: [i′−1, c₃] = − against [i+1, c₃] = + from the sink at i (same row). This also covers the pairs (2j−2, 2j) in A B and
(1, 3) in B A, which are excluded from B1 (i′ = 2j / i = 1) *and* from B2 (the blocks run only for i ≤ 2j−4) — as the package stands
these two pairs are covered by `p303_verify` (SAT, R ≤ 10) but not by the written all-rung argument. With Fix 1 they are.

**Coverage after Fix 1** (A B; B A is the mirror with the roles of (a)/(b)): i′ ≤ 2j−2 and i′ ≥ i+4 → B1 planar; i′ = i+2 → one step;
i′ = 2j, i ≤ 2j−4 → B2. Complete. The counting "consecutive + sinks have a − sink strictly between them, so #+ ≤ #− + 1, gain ≤ 1" is
correct: the − sink at row i+1 or i′−1 lies in the open interval (i, i′), and distinct consecutive pairs have disjoint intervals.

**Skeleton check** `p303_skeleton.py` is supplementary; my SAT check of the full gap lemma (`partB.py sat`, `logs_B_sat_gap.txt`):
every pair, both orders, R = 6, 8, 10, 12 — 68 pairs, all UNSAT.

### B2 (CONFIRMED)

My encoder `partB.py blocks` builds each block from its specification (label sets, fact rows, column-3 sinks / non-negative-sink rows,
input units, goals) with: only relations whose row labels lie in one of the label sets; the sink facts of columns 1–2 at all rows (as in
the package — see B3 for why this is the right reading); non-sink clauses only on the fact rows. The B A versions are obtained by
mirroring the *specification* (x ↦ R+2−x on rows, χ ↦ −χ on ordered tuples, A ↔ B) and checked against the real, unmirrored system
(the system is not mirror-symmetric: the mirror of {0..R} ∪ {c,c+1} contains R+1; the package does the same, so no issue).
Result (`logs_B_blocks.txt`): R = 6, 8, 10, 12, 14, 16, both orders, every end pair i ≤ 2j−4: TOP, every WALK step, BOTTOM, PLUS all hold
(150 block instances). Relation counts are constant per order type (TOP 285; WALK 285 if b = x, 375 if b < x; BOTTOM 135 if b = p−1,
180 if b < p−1; PLUS 45), a first sign of template invariance. The composition is sound: TOP's five outputs feed BOTTOM/PLUS, the WALK
chains from x = b to x = 2j−4 and its last outputs are exactly the (p−1, p) and (b, p) inputs of BOTTOM (when b = p−1 TOP's
χ(b,b+1,c₁,c₂) = + plays both roles), and the split on χ(0,b,q,c₂) is exhaustive.

Note on the README's description: "uses sink facts within distance 1" is true of the *active* facts, but the scripts (and my encoder)
assume all sink units of the full columns; the ones outside distance 1 of a label set are inert because no relation or clause of the block
mentions their 4-sets. This should be said explicitly, because it is what the transfer in B3 needs.

### B3 (CONFIRMED WITH FIXES — the step from R ≤ 12 to all j)

As written, B3 is a sketch ("so the chain transfers"). I attacked it by computing, for every block instance at R = 6, 8, …, 20 and every
position, the **active hypothesis set**: its relations, its clauses, its input and goal units, and those sink units whose 4-set occurs in
some relation or clause (all others cannot influence propagation), then normalising labels by rank (0 fixed, columns fixed, rows by rank)
and hashing (`partB_transfer.py`, `logs_B_transfer.txt`). Result: **exactly one class per (order, block, order type)** —
TOP: 1 class (36 instances); WALK first step b = x: 1 (28); WALK later b < x: 1 (56); BOTTOM b = p−1: 1 (8); BOTTOM b < p−1: 1 (28);
PLUS: 1 (36) — in each order. The active sink rows are the label-set rows and their immediate neighbours (e.g. A B TOP at i = 2 uses
column-2 sinks at rows 1, 3, 5 and column-1 sinks at 2, 4), confirming "distance 1".

Why that is a proof and not just more evidence: propagation is a purely syntactic process on the labelled structure (relations with their
sorted-tuple signs, units, clauses); an order-preserving relabelling that fixes 0 and the column vertices maps sorted tuples to sorted
tuples and so preserves every permutation sign; hence two instances with the same normalised active set have identical propagation runs,
and one checked instance proves all instances in its class. What remains for all j is the (routine) observation that the normalised active
set of each block depends only on the parities (fixed), the order type (b = x or b < x; b = p−1 or b < p−1), and the system membership
of the label sets' 6-sets — the only one involving R+1 is BOTTOM's {0, p, q, q+1}, which is a special set at every j, and no block label set
contains both 1 and R+1 or {0,1,2,3}-type coincidences with the ends (a ≥ 2, x+3 ≤ 2j−1). My computation verifies this for j ≤ 10; for
j > 10 it is the same finite structure by construction.

**Fix 2 (write-up).** State the transfer as a lemma: "Let a block be the propagation problem (relations on the label sets, non-sink clauses
on the fact rows, all sink units of the full columns, inputs). Its active part is invariant under order-preserving relabelling of the rows
that occur, and depends only on the order type listed. Therefore each check at one position of each order type is a proof for every j."
Then list the order types with the position at which each was checked (TOP: any; WALK: x = b at R ≥ 8, x > b at R ≥ 10; BOTTOM: b = p−1
at R ≥ 6, b < p−1 at R ≥ 8; PLUS: any; and the mirrors). With Fix 1 (the two distance-2 end pairs) and Fix 2, Part B is a proof for every
rung in F_R + two sets. Without them it is a correct argument with two sentences missing — I would not call it a plausibility argument,
because every claimed invariance is true and verifiable; but the README does not yet *say* why.

Residual risk for Part B: (i) the gap lemma is a statement about F_R + two sets, not about the full 3-column chirotope system; it is
weaker, not stronger, so the implication "gain ≤ 1 for every chirotope" is safe. (ii) My encoder shares the §0 reading with the package
(same hypothesis discipline); the SAT check of the lemma at R ≤ 12 is a second route that does not share it.

## 5. Part C

### C1 — 222 hand proof (CONFIRMED)

Lemma 1 = H1 at j = 2 ({1,3}, {1,4}, {2,4} are g = 2, 1, 0) ✓; Lemma 2 = H2, and the only disjoint pair among the three patterns is
{1,3} | {2,4} ✓. The sink conventions of the document agree with §0 (section 1 above). Sign bookkeeping for every step, with the permutation
sign of each unsorted tuple (inv = number of inversions):

Case A (known: (2,7): 0237+ 0238− 2378+ 0378− 0278+; (4,7): 0457+ 0458− 4578+ 0578− 0478+; (1,8): 0128+ 0129− 1289+ 0289− 0189+;
(3,8): 0348+ 0349− 3489+ 0489− 0389+; (2,9): 0239+ 023X− 239X+ 039X− 029X+; (4,9): 0459+ 045X− 459X+ 059X− 049X+; X = 10).
- A1: (2,8) not − sink; of its five −-sink signs 0238−, 0239+, 0389+, 0289− hold ⇒ 2389 = + ✓.
- A2: σ{3,8} rest (0,2,4,9). (3,8,0,2) inv 4 → +0238 = −; (3,8,4,9) inv 1 → −3489 = −; T1 = +. (3,8,0,4) inv 3 → −0348 = −; (3,8,2,9) inv 2 → +2389 = +; T2 = −(−)(+) = +. (3,8,0,9) inv 2 → +0389 = +; (3,8,2,4) inv 3 → −2348; T3 = −2348 must be − ⇒ 2348 = + ✓.
- A3: σ{3,8} rest (0,2,4,7). T1 = (0238)(+3478) = −·3478; T2 = −(−0348)(−2378) = −(−)(−) = −; T3 = (−0378)(−2348) = (+)(−) = − ⇒ T1 = + ⇒ 3478 = − ✓.
- A4: (3,7) not − sink; 0348+, 3478−, 0478+, 0378− hold ⇒ 0347 = + ✓.
- A5: σ{3,7} rest (0,2,4,8). T1 = (0237)(−3478) = (+)(+) = +; T2 = −(−0347)(+2378) = −(−)(+) = +; T3 = (0378)(−2347) = (−)(−2347) = 2347 ⇒ 2347 = − ✓.
- A6: σ{3,4} rest (0,2,7,8). T1 = (0234)(3478) = −·0234; T2 = −(0347)(2348) = −; T3 = (0348)(2347) = − ⇒ T1 = + ⇒ 0234 = − ✓.
- A7: σ{3,4} rest (0,2,8,9). T1 = (0234)(3489) = −; T2 = −(0348)(2349) = −2349; T3 = (0349)(2348) = − ⇒ T2 = + ⇒ 2349 = − ✓.
- A8: σ{0,3} rest (2,4,9,X). (0,3,2,4) inv 1 → −0234 = +; T1 = (+)(039X) = −; T2 = −(−0239)(034X) = 034X; T3 = (−023X)(0349) = (+)(−) = − ⇒ 034X = + ✓.
- A9: σ{3,9} rest (0,2,4,X). (3,9,0,2) inv 4 → 0239 = +; (3,9,4,X) inv 1 → −349X; T1 = −349X. (3,9,0,4) inv 3 → −0349 = +; (3,9,2,X) inv 2 → 239X = +; T2 = −. (3,9,0,X) inv 2 → 039X = −; (3,9,2,4) inv 3 → −2349 = +; T3 = − ⇒ T1 = + ⇒ 349X = − ✓.
- (3,9) − sink needs 0349−, 034X+, 349X−, 049X+, 039X−: all hold ⇒ column 9 has a − sink, contradicting Lemma 1 ✓.

Case B (known: (1,7): 0127+ 0128− 1278+ 0278− 0178+; (3,7): 0347+ 0348− 3478+ 0478− 0378+; (2,8): 0238+ 0239− 2389+ 0389− 0289+;
(4,8): 0458+ 0459− 4589+ 0589− 0489+; (1,9): 0129+ 012X− 129X+ 029X− 019X+; (3,9): 0349+ 034X− 349X+ 049X− 039X+).
- B1: (3,8) not − sink; 0348−, 0349+, 0489+, 0389− hold ⇒ 3489 = + ✓.
- B2: same terms as A2: T1 = (0238)(−3489) = −; T2 = −(−0348)(2389) = −(+)(+) = −; T3 = (0389)(−2348) = 2348 ⇒ 2348 = + ✓.
- B3: T1 = (0238)(3478) = +; T2 = −(−0348)(−2378) = 2378; T3 = (−0378)(−2348) = (−)(−) = + ⇒ 2378 = − ✓.
- B4: (2,7) not − sink; 0238+, 2378−, 0378+, 0278− hold ⇒ 0237 = + ✓.
- B5: T1 = (0237)(−3478) = −; T2 = −(−0347)(2378) = −(−)(−) = −; T3 = (0378)(−2347) = −2347 ⇒ T3 = + ⇒ 2347 = − ✓.
- B6: σ{2,3} rest (0,4,7,8). (2,3,0,4) inv 2 → 0234; T1 = (0234)(2378) = −·0234; T2 = −(0237)(2348) = −; T3 = (0238)(2347) = − ⇒ 0234 = − ✓.
- B7: σ{2,3} rest (0,4,8,9). T1 = (0234)(2389) = −; T2 = −(0238)(2349) = −2349; T3 = (0239)(2348) = − ⇒ 2349 = − ✓.
- B8: σ{0,3} rest (2,4,9,X). T1 = (−0234)(039X) = +; T2 = −(−0239)(034X) = −(+)(−) = +; T3 = (−023X)(0349) = −023X ⇒ T3 = − ⇒ 023X = + ✓.
- B9: σ{3,9} rest (0,2,4,X). T1 = (0239)(−349X) = (−)(−) = +; T2 = −(−0349)(239X) = 239X; T3 = (039X)(−2349) = (+)(+) = + ⇒ 239X = − ✓.
- (2,9) − sink needs 0239−, 023X+, 239X−, 039X+, 029X−: all hold ✓.

Both 6-sets {0,2,3,4,c,c+1} are in F_R. Cross-check: my SAT at R = 4, K = 3 gives gain ≥ 6 UNSAT, 5 SAT, i.e. L₂(3) = 5, consistent with
"222 impossible". No error found; one cosmetic point — the document defines "full column = gain ≥ 2" and then proves gain = 2, fine.

### C2 — glued windows (CONFIRMED)

**(i) Soundness.** A potential on S is a pair of functions (O, E) of the S-pattern with, for every real one-column window (σ, τ, w),
O(τ) ≥ E(σ) + 2w − (j+1) and E(τ) ≥ max(0, O(σ) + 2w − (j+1)), bounded by O ≤ j−1, E ≤ 2(j−1), started at (−∞, 0). Along any chain of k
windows in which consecutive windows agree on S at the junction — and on nothing else — these inequalities chain exactly as for a genuine
configuration, giving 2Σw ≤ k(j+1) + (j−1) for odd k and ≤ k(j+1) + 2(j−1) for even k, i.e. Σw ≤ L_j(k) with L_j(k) = j⌈k/2⌉ + ⌊k/2⌋
(for j = 3: 3, 6, 7, 10, 11, 14, 15). An S-glued chain above the law therefore refutes the existence of such a potential. The glued
problem is a relaxation of the true k-column system (private copies of non-S signs), so a glued maximum at the law is no proof of the law,
and the README does not claim that. The test is sound as claimed. Monotonicity used by "indispensable": a potential on T ⊆ S′ is a potential
on S′, so "no potential on S′ = all but s" ⇒ no potential on any S not containing s. ✓

**(ii)–(iv) Re-run** on my own implementation (`glued.py`, written from the description: private copies for every sign not in S, one per
window for anchor signs and one per side for junction signs; the two special sets per column; exact maximum by increasing SAT bound):
- full state (126 signs) k = 3, 5: 7, 11 (= law, as it must: full gluing is the real system) ✓
- rung-2 control (no special sets), 7-set: 5, 8, 11 at k = 3, 5, 7 (= law) ✓
- core13: 9, 14, 20 at k = 3, 5, 7; A37: 8, 12, 16 — "A37 has no potential (8 > 7 at k = 3)" ✓
- S23a: 7, 11, 15 at k = 3, 5, 7 (= law) ✓ (k = 9..13 not re-run)
- one-sign tests, S = all but s, for the 13 core signs (`logs_C2_onesign.txt`): 0123, 012J, 016J, 017J, 023J, 034J, 045J, 0567, 056J,
  067J, 123J, 567J violate at k = 3 (8 > 7) and at k = 5 (12 or 13 > 11); 456J: 7 at k = 3 (no violation), 12 > 11 at k = 5. Exactly the
  package's table, including which signs reach 13 and which 12.

Residual risk: "indispensable" is relative to this specific two-register potential class with these bounds; a different potential
scheme could have a different core. The claims are stated for this class, so no error.

## 6. Part D — do A–C still lean on corrected statements?

1. (Cadical `propagate()` after `solve()` uses learnt clauses.) Parts A1/A2 are checked here by an own propagator: not affected.
   Part B's `p303_verify` / `p304_blocks` propagate on fresh solvers before any `solve()`; my own propagator reproduces every step table
   and every block anyway. `p303_skeleton`'s propagate calls precede its `solve()`. Not affected.
2. (j x j covered only checkerboard outer pairs.) A1 covers all 16 (g, g′) plus the 4 adjacent configurations; verified. Not affected.
3. ((4,8) pair core is a one-row fact.) Not used in A–C.
4. (Two-full-column words give the three-column law only at rungs 2, 3.) A2 uses A1 at rung 3 only; Part B explicitly disclaims the
   three-column law for j ≥ 4. Not affected.

## 7. What is proved vs. what is computed (requested separation)

Proved for all GP chirotopes, with no finite check hiding: H1–H3 (hand); 222 at rung 2 (hand); the planar case B1 (hand, with Fix 1);
the soundness of the glued test (argument above).
Proved at rung 3 by finite, referee-verified proof objects: L₃(3) ≤ 7 (A1), L₃(5) ≤ 11 (A2), hence L₃(k) ≤ 3, 6, 7, 10, 11, 14 for k ≤ 6
(k = 2, 4, 6 by arithmetic from H1 and the odd windows). Exactness of these six values in the relaxed system: by SAT witnesses only.
Proved for every rung by finite check + transfer: B2/B3 (with Fix 2 written down).
Computed only (and labelled so by the authors): S23a/S25 at the law up to k = 13/15; "the law is not finitely generated" (P294, not reviewed
here); everything for k ≥ 7 or rung ≥ 4.

## 8. Files in `referee-certificates-2026-12-08.zip`

Scripts (all mine, Python 3; `python-sat` only for `sat_cross.py`, `partB.py sat`, `glued.py`):
- `myprop.py` — propagation engine from §0 (signs, cells, relations, system membership, fixpoint).
- `check_A1.py` — A1 certificate checker + exhaustive wrapper.  Run: `python3 -I check_A1.py p306_certs_all_R6.json`.
- `check_A2.py` — A2: word reduction by brute force, configurations, statements (incl. tree lemmas), cover.  Run: `python3 -I check_A2.py <folder> [--authors]`.
- `mutate.py` — mutation tests of both checkers.
- `sat_cross.py` — own SAT encoding of F_R + two sets with the gain constraint.  Run: `python3 -I sat_cross.py R K G`.
- `partB.py` — steps (a)/(b) with chains, blocks in both orders, SAT check of the gap lemma.
- `partB_transfer.py` — active-hypothesis fingerprints of the blocks across positions (B3).
- `glued.py` — own S-glued window test (C2).
Logs: `logs_A1.txt`, `logs_A2.txt` (48 minimal configurations), `logs_A2_authors80.txt` (all 80), `logs_mutations.txt`, `logs_sat_cross.txt`,
`logs_B_steps_summary.txt`, `logs_B_steps_chains_R8.txt`, `logs_B_blocks.txt`, `logs_B_transfer.txt`, `logs_B_sat_gap.txt`,
`logs_C2_sets.txt`, `logs_C2_onesign.txt`, `logs_shipped_checkers.txt` (the package's own checkers, run once for comparison only).
