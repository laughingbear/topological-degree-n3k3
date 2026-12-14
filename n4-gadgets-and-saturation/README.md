# n = 4: table-only gadgets on six and seven labels, an end-restriction lemma, the extremal patterns as signed points on a conic (free for every k), and five forms of an end-minor induction for the LP that fail (2026-12-13)

> **Status: published 2026-12-13. Not peer-reviewed.** Every statement below is taken from the outcome registers of
> cold-review batches 20, 21, 22 and 23 (`records/register-batch20.md` … `register-batch23.md`; the referees' reports and code are in
> `referee/`), which win over the frozen records. A separate cold review of this write-up (`referee/REPORT-writeup-addenda32-34-2026-12-13.md`)
> found it ready after fixes, which are applied; §6a was added afterwards from the batch-23 register. §8 reports evidence only and is labelled as such. `python3 verify34.py` reruns the
> exact checks that need no LP (§10).

Thirty-fourth addendum. The thirty-third addendum proved R1\* at V = 11 and 13 (k = 4, 5) through the linear program (E_LP): Φ_LP ≤ B(n)
on every uniform rank-3 chirotope on N labels. This addendum collects what is known about (E_LP) beyond a computer enumeration:

- **Local savings that depend only on the crossing table** (§2): besides the 2 × 2 blocks of Lemma 34.1, four **gadgets on six consecutive
  labels** (Lemma 34.2) and eight **gadgets on seven consecutive labels** (Lemma 34.5) each save 2, for every chirotope. With them, all 22
  hard tables at N = 11 are certified, so **(E_LP) at N = 11 has a proof with no LP at all** (Theorem 34.6).
- **An end-restriction lemma** (Lemma 34.3, and its sharper form 34.4): deleting the first or last two vertices loses at most the LP value
  of the crossing pairs through them.
- **The extremal patterns** (§4). A chirotope is *saturated* if X = U = B(n) is attained (it loses nothing, with the most crossings
  allowed). **Theorem 34.8: the signed conic family C_t is saturated for every k and every t**, with an explicit ±1 point and an
  N-independent finite proof. For k ≤ 5 these are *all* the saturated chirotopes, and every other chirotope with U = B(n) loses at least 1
  (Theorem 34.9).
- **The end-minor route through Lemma 34.3 fails in five forms** (§6): (D-end), (PEEL), (LOCAL), (FB) with its one-sided and degree
  forms, and the slack hypothesis C_max. (D-end), (FB) and C_max fail on realisable chirotopes (explicit integer vectors); (PEEL) and (LOCAL) are
  refuted on chirotopes whose realisability was not tested. All five are statements about the LP value Φ_LP, and so are their
  refutations: for real heights, (FB) and (D-end) still fail, but C_max has no known counterexample (§6a). At the LP level the route has no live form at present.

No novelty is claimed beyond the statements themselves. Found with Claude.

## 1. Setting

As in the thirty-third addendum: a path on labels 0, …, n (N = n + 1), crossing pairs (i, j) with 4-set {i−1, i, j−1, j} and sign ι,
U crossing pairs, cells, the polytope Q, Φ = Φ_LP = max over Q of X, and B(n) with B(2k + 1) = k². "ij" written inside a window means the
pair (a + i, a + j). Everything is stated for uniform rank-3 chirotopes satisfying the 3-term Grassmann–Plücker relations. The
counterexamples to (D-end), (FB), one-sided (FB), (DEG1), (DEG2) and C_max in §6 are also realised by integer vectors (exact
determinants), so the chirotopes come from real planar paths. The hypotheses and their refutations concern Φ = Φ_LP; for real heights see §6a; (SUB) lives on 8 labels, where every uniform rank-3 chirotope is
realisable (Goodman–Pollack); the (PEEL) and (LOCAL) chirotopes were not tested for realisability.

**Ends.** For e ∈ {L, R} let D_L = {0, 1}, D_R = {n − 1, n}; γ_e is γ restricted to the other N − 2 labels (relabelled); E_e is the set of
crossing pairs whose 4-set meets D_e (left: i ≤ 2; right: j ≥ n − 1), a_e = |E_e|, ℓ_e = max over Q(γ) of Σ_{E_e} ι·η, and b_e is the
largest number of disjoint full 2 × 2 blocks inside E_e. The **corner pairs** are (1, n−1), (1, n), (2, n−1), (2, n).

## 2. Table-only gadgets

**Lemma 34.1 (the grid rule, Lemma 33.6; "Lemma G" in the records, not Lemma 30.5).** Crossing-disjoint full 2 × 2 blocks (i, j), (i+1, j), (i, j+1), (i+1, j+1), j ≥ i + 3,
each contribute at most 2 to X on Q, for every chirotope with that table. (Cells have length ≤ 6; batch 20.)

**Lemma 34.2 (R6, the run of six; batch 21).** For 0 ≤ a ≤ n − 5, if all four pairs of one of
G1 = {13, 14, 15, 25}, G2 = {13, 15, 24, 25}, G2′ = {14, 15, 24, 35}, G1′ = {14, 15, 25, 35} cross, then their four 4-sets form one
alternating row of the cell of {a, …, a + 5} with coefficients equal to ι, so they contribute at most 2 on Q, for every chirotope.
*Proof.* The cell, its cyclic order and ι on these four 4-sets depend only on the restriction to the six labels, and a global sign flip
changes nothing. The 11,904 uniform chirotopes on 6 labels (χ(012) = +; equal to the realisable set) were enumerated twice
independently; on every one with the four pairs crossing they form such a row. ∎
(Of the 15 four-element subsets of the six pairs {13, 14, 15, 24, 25, 35}, five are gadgets (G1, G2, G2′, G1′ and the block
{14, 15, 24, 25}), six never all cross, three save on one of their two chirotopes only, and {13, 14, 25, 35} has value 4 on both of its
chirotopes; batch 21 E2.)

**Corner lemma (batch 21).** No chirotope has all of (1,3), (1,4), (1,5), (2,4), (2,5) crossing; (1,3), (1,4), (2,4) never all cross; and
if four of the five cross, they are G1, G2 or the block.

**Lemma 34.3 (end restriction, Lemma E; batch 20).** For each end e, Φ(γ) − Φ(γ_e) ≤ ℓ_e ≤ a_e − 2b_e.
*Proof.* A 6-set avoiding D_e has the same positive 4-subsets, cell and cyclic order in γ and in γ_e (positivity uses only χ on the
4-set's own triples, and the relabelling keeps the order), so η restricted to the 4-sets avoiding D_e lies in Q(γ_e). The crossing pairs
of γ_e are exactly those of γ outside E_e, with the same ι (a pair's 4-set meets D_L iff i ≤ 2, and meets D_R iff j ≥ n − 1). So
X_γ(η) = X_{γ_e}(η restricted) + Σ_{E_e} ι·η ≤ Φ(γ_e) + ℓ_e for every η ∈ Q(γ), which is the first inequality. For the second, each of
b_e disjoint blocks inside E_e contributes at most 2 (Lemma 34.1) and every other end pair at most 1. ∎

**Lemma 34.4 (Lemma E′; batch 21).** ℓ_e ≤ a_e − 2b′_e, where b′_e counts disjoint band blocks and corner gadgets inside E_e. The hard
tables not settled by min_e (a_e − 2b′_e) ≤ n − 2 (with (E_LP) at N − 2) number 8 of 28 at N = 8, 60 of 793 at N = 10, 6 of 22 at N = 11
and 2,484 of 36,114 at N = 12 (Lemma 34.3 alone leaves 11,109).

**Lemma 34.5 (R7, seven consecutive labels; batch 22).** For 0 ≤ a ≤ n − 6, if the six pairs of one of
H1 = {13, 14, 15, 16, 26, 36}, H2 = {13, 14, 16, 25, 26, 36}, H3 = {13, 14, 16, 26, 35, 36}, H4 = {13, 15, 16, 24, 26, 35}
or of a mirror image (H1′ = {14, 15, 16, 26, 36, 46}, H2′ = {14, 15, 16, 25, 36, 46}, H3′ = {14, 15, 16, 24, 36, 46},
H4′ = {15, 16, 24, 26, 35, 46}) all cross, then Σ ι·η ≤ 4 over the six on Q, for every chirotope.
*Proof.* As for R6, with the restriction to seven labels. Every chirotope on 7 labels with the six pairs crossing was enumerated
(20, 10, 24, 14 for H1–H4, the same for the mirrors) by two independent codes, and the exact LP value is 4 on each. ∎
These certificates use several cells, not a single row. The gadget search behind them is complete for minimal gadgets of at most 7 pairs
whose saving is certified by the cells inside a window of 6 or 7 labels (10 and 23 window types up to mirror image); it returns exactly the
block, the four R6 gadgets and these eight.

**Theorem 34.6 (packing; batch 21–22).** (a) If a table holds need(U) = ⌈(U − B(n))/2⌉ crossing-disjoint gadgets (blocks, R6 or R7
gadgets at any shift), then X ≤ B(n) on Q for every chirotope with that table. (b) With blocks and R6 gadgets this certifies 709 of 793
hard tables at N = 10, **22 of 22 at N = 11** and 33,553 of 36,114 at N = 12; adding R7 certifies 2 more of the 84 left at N = 10 and 348
more of the 2,561 left at N = 12. (c) **(E_LP) at N = 11 has a proof with no LP**: level formulas with gadget clauses, 13 UNSATs verified
by drat-trim, Lemma 34.1 and Lemma 34.2 (computer-assisted).

## 3. Free chirotopes

A chirotope is **free** if Φ = U, i.e. η = ι on every crossing pair is a point of Q. **Proposition 34.7 (batch 21).** If γ is free, so
are its end minors γ_L and γ_R.

## 4. The saturated chirotopes are signed points on a conic

A chirotope is **saturated** if it is free with U = B(n). Let N = 2k + 2.

**The family C_t** (0 ≤ t ≤ k − 1). Place the labels on a conic in the circular order 0, 1, …, 2t, n, n − 1, …, 2t + 1 and give label i
the sign (−1)^i; explicitly g_i = (−1)^i (1, x_i, x_i²) with x increasing along that order. Let B = {0, …, 2t}. A 4-set is positive iff
its signs alternate around the circle.

**Proposition 34.8a (the table of C_t; on paper, batch 22).** C_t has crossing table T_t: the checkerboard {(i, j) : j − i even} with the
parity flipped on the rows i ≤ 2t × columns j ≥ 2t + 2, and U = k².
*Proof.* Four points in convex position on a conic have a unique affine dependence, with signs alternating around the conic; so a 4-set
of C_t is positive iff its signs (−1)^i alternate in circular order. For the pair (i, j), S = {i−1, i, j−1, j}: if j ≤ 2t or i ≥ 2t + 2,
the circular order of S is monotone and S alternates iff j − i is even; if i ≤ 2t and j ≥ 2t + 2, the order is i−1, i, j, j−1 and S
alternates iff j − i is odd; if i = 2t + 1 (order 2t, j, j−1, 2t+1) or j = 2t + 1 (order i−1, i, 2t, 2t+1), alternation forces j − i even.
The checkerboard {1 ≤ i, i + 2 ≤ j ≤ 2k + 1, j − i even} has C(k+1, 2) + C(k, 2) = k² pairs, and the flipped block has 2t rows and
2k − 2t columns, both even, so it holds as many pairs of each parity and the flip keeps the count. ∎
For 1 ≤ t ≤ k − 1 the mirror image of C_t is C_{k−t}, and C_0 is its own mirror; this was checked from the vectors for N = 6, …, 24
(batch 22), not proved on paper.

*Relation to earlier addenda.* Every free ±1 point is an edge-rule pattern (Lemma 33.2), so Φ_face(C_t) = Φ_edge(C_t) = k². At N = 8
the three C_t are therefore exactly the three odd-tail labellings of ∂C(8,4) with Φ_face = 9 (Theorem 29.6, Theorem 30.2). For larger
N, C_t presumably corresponds to the reversed tail of length 2k + 1 − 2t in the odd-tail family of Proposition 30.13 (U = Φ_face = k²
there for N ≤ 12); this identification has not been checked.

**Theorem 34.8 (Theorem S; batch 22; computer-assisted, N-independent).** For every k ≥ 2 and every t, C_t is saturated. Explicitly, let
f(S) be the first label of S in the linear order 0, …, 2t, n, …, 2t + 1 and b(S) = |S ∩ B|; put s = − if b(S) ∈ {1, 2} and s = +
otherwise. Then η_S = −(−1)^{f(S)} · s(b(S)) lies in Q(C_t) and equals ι on every crossing pair (for the vector chirotope; on the
normalised masks with χ(012) = + the same rule gives −ι for t ≥ 1, which is equally good since −η ∈ Q).
*Proof.* Call the type of a 6-set the pair (|T ∩ B|, the parities of its labels in the linear order). Since B is an initial segment,
T ∩ B consists of the b = |T ∩ B| smallest labels of T, so in the order 0, …, 2t, n, …, 2t + 1 the labels of T appear as l_1 < … < l_b
followed by l_6 > … > l_{b+1}. So the type fixes the relative positions of T's labels on the conic and their signs, hence the chirotope on T, its positive 4-sets, its cell and cyclic order, ι, and η on its
4-subsets. There are at most 7 · 64 = 448 types of 6-sets and 16 types of domino 4-sets. The batch-22 referee checked all of them
abstractly, with no N: all 448 six-set types satisfy every row, and all 8 positive domino types have η = ι. ∎
Freeness was also confirmed by an exact LP, independently of the rule, for all 27 members at N = 6, …, 16. So **the bound B(n) = k² of
(E_LP) is attained at every k**, by chirotopes realised by explicit vectors.

**Theorem 34.9 (classification for k ≤ 5, and the gap; batches 21–22).** At N = 6, 8, 10, 12 (k = 2, …, 5) the saturated chirotopes are,
up to global sign, exactly C_0, …, C_{k−1} (k of them). Every other chirotope with U = B(n) has Φ ≤ B(n) − 1 (no value in
(B(n) − 1, B(n))); at N = 8 every such chirotope has Φ ≤ B(n) − 2. Three independent codes agree (records P431/P432, P433, and the
batch-22 referee's), with complete enumerations over the gadget-free tables at U = B(n) (55 tables / 795 chirotopes at N = 8; 1,123 /
177,449 at N = 10; 19,673 tables at N = 12). At N = 8, Φ = B(n) only on the three C_t ("rigidity").

## 5. The step U = B(n) + 1 with a heavy end band (remark)

If U = B(n) + 1 and a_e = n − 1 at some end, then U(γ_e) = B(n − 2). If γ_e is not free, the gap at N − 2 gives Φ(γ_e) ≤ B(n − 2) − 1 and
Lemma 34.3 gives Φ(γ) ≤ B(n). If γ_e is free, it is saturated, hence ±C_t, and a finite check of the extensions of ±C_t by a band of n − 1
pairs gives Φ(γ) ≤ B(n) − 1 (complete at N = 8, 10, 12; batch 22 confirmed the counts at N = 8, 10; at N = 14 only the extensions of
C_0 were run, batch 22 E1). So this case of (E_LP) at N follows from
the classification and the gap at N − 2 plus a finite check at N. At N ≤ 12 (E_LP) is already proved, so this adds nothing new there; the
case a_L, a_R ≥ n is not covered.

## 6. What does not work (proved)

Integer vectors realising every mask quoted below (all four (D-end), all four (FB), all three (DEG) and four of the 69 C_max
chirotopes) are in `data/realisations.json` (exact determinants, no zero; checked by `verify34.py`).

- **(D-end)** — "for U > B(n), some end has Φ(γ) − Φ(γ_e) ≤ n − 2", the natural induction step through Lemma 34.3 — **is false at
  N = 12** (batch 21). Four chirotopes with U = 26 or 28 have Φ = 64/3 and Φ(γ) − Φ(γ_e) = 31/3 and 28/3 (three of them) or 28/3 and 28/3
  at the two ends, both above 9 = n − 2; random-phase sampling found five more, all with Φ = 64/3. (E_LP) holds on them.
- **(PEEL)** — peel ends in any order and charge each end its band LP — fails on 30 chirotopes at N = 12 (U = 26): no saving at any
  reachable state, removing one or two vertices at a time, although Φ ≤ 252/13. **(LOCAL)** "some ℓ_e ≤ n − 2" fails at N = 10, and
  **(SUB)** "every sub-table objective ≤ B(n)" fails at N = 8.
- **(FB)** — "every free chirotope has a_e ≤ n − 2 at some end", which with Proposition 34.7 would give "free ⟹ U ≤ B(n)" for every n —
  **is false at N = 11, 12, 13** (batch 22): free chirotopes with a_L = a_R = n − 1 and U = 15, 18 (N = 11), 18 (N = 12), 21 (N = 13). It
  holds at N ≤ 10 (complete). On all of them U ≤ B(n).
- **One-sided (FB)** (every free chirotope has a_L ≤ n − 2) is false at N = 7. **(DEG1)** c_i + c_{i+1} ≤ n − 2 for all i is false at
  N = 7 (i = 1) and N = 8 (i = 2), and **(DEG2)** c_1 + c_n ≤ n − 1 is false at N = 7, where c_i is the number of crossing pairs through
  arc i. All these counterexamples are free and realised by integer vectors (batch 22 §1). (The records' remark that (DEG1) and (DEG2)
  together would give 4U ≤ (n − 1)² was not checked by a referee.)
- **C_max** — "Φ ≤ B(n) and Φ + ℓ_e ≤ B(n) + n − 2 at each end", a slack hypothesis whose induction step through Lemma 34.3 closes
  except in one core case (with x_e = ℓ_e − (n − 2) and κ the number of crossing corner pairs, capped at 2 when all four cross: a heavy
  left end with 2 − κ < x_R < 2x_L + κ − 2; batch-22 report §4a) — **is false at N = 9** (batch 22, record P436): exactly 69 free
  chirotopes (χ(012) = +) violate it at the left end (and 69 at the right end, by mirror symmetry). All 69 have U = 11 ≤ B(8) = 12,
  a_L = 8 = n, a_R = 6, three crossing corner pairs and Φ + ℓ_L = 19 > 18. They lie exactly in the core case (κ = 3), over a minor that
  is tight for C_max(7). There are none among free chirotopes at N = 10 and 11 (complete). The constant-slack, corner-corrected and
  one-end variants do not close the step as it stands (it then gives only Φ ≤ B(n) + 1, or is not inductive; batch-22 report §4e);
  they are not refuted.

The common mechanism: the corner pairs can carry the whole difference while the end minor is tight, and the step needs slack in γ_e that
γ_e cannot see.

## 6a. Real heights versus the LP (batch 23)

The refutations above are about the LP. Batch 23 decided, exactly, which of the failing patterns real heights attain:

- **Attained by real heights ("truly free"):** the three (DEG) masks and the (FB) masks at N = 11 (`0x152a…`) and N = 12, by explicit
  integer heights with every crossing 4 × 4 determinant positive. On such a path the drop at an end is exactly a_e = n − 1 > n − 2, so
  **(FB), one-sided (FB), (DEG1), (DEG2) and (D-end) are false for real heights** too.
- **Not attained by any real heights:** the (FB) masks at N = 11 (`0xad4a…`) and N = 13, and all 69 C_max violators at N = 9. For these
  the all-ι pattern is not even an oriented-matroid lifting (a rank-4 chirotope on the labels plus a point at infinity whose contraction
  there is the given chirotope): each is refuted by unit propagation over 5 to 24 Grassmann–Plücker relations, with drat-trim proofs
  checked on four. At the lifting level the 69 have Φ_OM = 9, not 11, and C_max holds on them; it also holds at the lifting level for all
  N ≤ 8. **So C_max has no known counterexample for real heights.** At N = 9 this rests on an exhaustive LP-level count that has not yet
  had its own cold review.
- **P428's four (D-end) masks (N = 12):** LP value 64/3, lifting-level value 20, and at the lifting level (D-end) holds on all four.

## 7. (SPLIT)

**(SPLIT)**: some end has ℓ_e + Φ(γ_e) ≤ B(n). By Lemma 34.3 it implies (E_LP) at N with no hypothesis at N − 2, so it is a statement at N,
not an induction step. It is not refuted: it holds on all 28,985 N = 8 chirotopes with U ≥ 10 and on 6,911 + 1,058 random-phase
chirotopes at N = 12 (batch-21 referee), and on every hard chirotope at N = 10 and 11 (record P428).

## 8. Evidence (not theorems)

- The classification at k = 6 (N = 14: exactly 6 saturated, all C_t; no gap) rests on one complete run with class blocking (record P433),
  which the batch-22 referee found sound by reading but did not rerun.
- "Free ⟹ U ≤ B(n)" holds on all data.
- With blocks and R6 gadgets in the level clauses, the top levels u = 61…50 at N = 14 leave 326 hard tables (64 fail Lemma 34.4); R7
  certifies 16 of the 326.

## 9. What is not claimed

(E_LP) or R1\* at N ≥ 13 / V ≥ 15; the classification for k ≥ 6; (SPLIT); any inductive hypothesis that closes.

## 10. Files

- `records/` — the outcome registers of batches 20–23 (`register-batch20.md` … `register-batch23.md`), and the records P428–P435 and
  P437 exactly as the referees received them (without correction headers added afterwards). **The registers win over the records.**
- `referee/` — the batch-20, 21 and 22 cold-review reports with the referees' code zips (own chirotope library and exact LP, own CNF with
  R6/R7 gadget lists, the abstract Theorem S check `item2_types.py`, the R7 enumeration, the complete free-C_max enumeration); the
  batch-23 report with its code, logs and two DRAT proofs (`referee-batch23-2026-12-13.tar.gz`); the write-up review.
- `data/realisations.json` — the fifteen masks with integer vectors used in §6 (four (D-end), four (FB), three (DEG), four C_max).
- `code/` — drivers, logs and command lines of records P428–P435 as shipped to the referees (P434, on hold, as `p434.tar.gz`), P436 (`p436_ship.tar.gz`; the exhaustive
  N = 9 C_max count, not yet reviewed on its own) and P437; files over 2 MB left out; `thmS/` for `verify34.py`.
- `verify34.py` — Python 3 (numpy for check 3), under a second (log in `verify34.log`): (1) the integer vectors in
  `data/realisations.json` give exactly the stated masks (exact determinants, no zero) for the four (D-end), four (FB), three (DEG) and four
  of the C_max counterexamples, with U and the end-band sizes a_L, a_R as stated; (2) the table of C_t equals T_t with U = k² for N = 6, …,
  24, all 65 members, from the vectors; (3) the batch-22 referee's abstract Theorem S check over all 448 six-set types and 16 domino types
  (`code/thmS/`, copied unchanged). Freeness, the LP values and the enumerations are rerun by the referees' code in `referee/*.zip`.

## 11. How this was done

Found in the Math Discovery sessions of 2026-12-12 and 12-13 (records P424–P436) by Claude (Opus 5.5; P428 and P433 by Fable 5.2), with
prereg entries before every computation. Checked by independent cold reviews in fresh sessions run by Laughing Bear: batch 20 (Lemma E,
cells), batch 21 (P428–P430) and batch 22 (P431–P435, with the C_max counterexample of P436 added to its prompt). The reviewers wrote their
own code; their corrections are applied here. Reviewer contributions used here: Lemma 34.3 (Lemma E, the batch-20 referee's), the
abstract (N-independent) proof of Theorem 34.8, the
second route to Theorem 34.6 (b), the complete enumerations behind Theorem 34.9 and the C_max count, and the five extra (D-end)
failures. Not peer-reviewed. Responsibility for errors is ours.
