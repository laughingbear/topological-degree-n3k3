# Cold review of `topdeg-SV-strip-lemma-2026-12-07.md` (strip lemma, hook lemma, rung 1; P231–P237)

Referee: Claude Fable 5.1, cloud session, 2026-12-07 ~06:30–07:30 PT. Cold: I had not seen the record or the scripts.
Package: `SVstrip-review-2026-12-07.zip` (record, p231/ scripts + logs + json, helpers, prereg excerpt, background).
Referee code (own encoder, NOT the project's helpers): `referee-SVstrip-2026-12-07.zip` → `ref/enc.py`,
`ref/check0_sanity.py`, `ref/check1_paper.py`, `ref/check2_compute.py`, `ref/check3_rung2_subsets.py`,
`ref/check4_a5_onlyif.py`, outputs in `ref/out/`. All runs from a clean directory with `python3 -I`; total ~5 min
(V = 14 prefix maxima with GP: 158 s).

## Verdict in one line
**The three paper proofs are correct, and all of them are sign-only (they use F1 in its triangle form and nothing
else); every number I was asked to reproduce reproduces with an independent encoder.** Two things in the record are
wrong: the "hook-sum corollary" (every cell lies in exactly two hooks — the V−4 diagonal cells lie in three, so
"2 deg ≤ (V−2) b" is not what the argument gives), and the claim that the first-diagonal exclusion is new (it is the
"staircase diagonal = F1 edge" line of the reviewed P229 record, section 3, and of the P229 referee report R3).
Several statements are stronger than what was proved or computed (section C).

## My encoder (so you can judge the independence)
`ref/enc.py`: chirotope variable per 4-subset; chi(tuple) = var · sign(perm); eps_G := sign det(C_G) for the **real
trigonometric moment curve** (cos θ, sin θ, cos 2θ, sin 2θ), θ = 2πt/V — checked for V = 6..15 to give exactly the
facet sets {i,i+1,j,j+1}, to be coherent across every triangle (eps2 = −(−1)^{i+j} eps1), and to have the origin
interior; 3-term GP clauses written from the relation [σab][σcd] − [σac][σbd] + [σad][σbc] = 0 and checked against 90
random real configurations (0 violations); sink = all four Cramer coordinates negative, p_G ↔ (s_G = +1 ∧ sink),
n_G ↔ (s_G = −1 ∧ sink) as full equivalences; totalizer on negated literals for "signed sum ≥ t". Random real maps give
equal σ-sums at all vertices and the encoder's M_4(0) agrees with the direct count (`check0_sanity.py`). Side result
of the sanity run: eps = +1 on the whole D_0 staircase for every V = 7..14 (as the samesign referee found), and for
EVERY edge {x,y} of C(V,4) (V = 8..13) the quantity eps_G · sign(perm (x,y,p,q)) is constant along the link cycle —
i.e. the P229 "turning sign = s_G up to one sign per edge" convention holds for the hook cycles and the 4-cycle links
alike (the record's section 9 asked a referee to check exactly this).

## A. Paper proofs

### A1. F1 — CONFIRMED (sign-only form is a four-line identity; link form needs GP)
Sign-only form, my derivation: G1 = T ∪ {a} (a at sorted position i), G2 = T ∪ {b} (position j), v = 0 ∉ G1 ∪ G2.
Sink of 0 at G1 requires the a-coordinate negative: chi(G1[a→0]) = −chi(G1). Since 0 is the smallest label,
chi(G1[a→0]) = (−1)^i chi(T+0). Coherence: eps2 = −(−1)^{i+j} eps1. "Both positive" (chi(G1) = eps1, chi(G2) = eps2)
gives chi(T+0) = −(−1)^i eps1 from G1 and chi(T+0) = −(−1)^j eps2 = +(−1)^i eps1 from G2: contradiction. "Both negative"
is the same with eps → −eps. So two facets sharing a triangle are never both sinks of the same sign at any vertex
outside both; mixed signs are allowed. This is exactly the record's "both sinks force opposite signs on chi of the
triangle plus 0", and it is the SAME sign sense for both cells (s_G = +1 for both, with the coherent eps). Verified by
SAT with no relations for every triangle-sharing pair of staircase cells, V = 7..12 (horizontal, vertical,
first-diagonal — there are no other kinds): both-positive UNSAT, both-negative UNSAT, mixed SAT in all cases
(`check1_paper.py` A1). The record's one imprecision: "F1 needs no relations" is true of the triangle form only. The
link-cycle form ("two consecutive steps are never both positive passes of d") presupposes that the contraction by the
edge is a rank-2 chirotope realised in R², which is the 3-term GP with σ = the edge; without GP there is no turning
angle. The record's use of F1 is always through the sign-only form, so nothing downstream is affected. Fix: say so.

### A2. Hook description — CONFIRMED
For i = 1..V−2 the staircase cells containing {i,i+1} are exactly (1,i),…,(i−2,i), the corner (i−1,i+1) when
2 ≤ i ≤ V−3, and (i,i+2),…,(i,V−2); count (i−2) + [2≤i≤V−3] + (V−3−i) = V−4 in every case, including i = 1 (row only),
i = 2 (corner (1,3) + row), i = V−3 (column + corner (V−4,V−2)), i = V−2 (column only). Consecutive cells share a
triangle. They are the link cycle of {i,i+1} in the order 1,…,i−1,i+2,…,V−1,0 with the two steps through 0 removed.
Checked by enumeration V = 7..14 (`check1_paper.py` A2).
**Error in the corollary:** "every cell lies in exactly two hooks" is false. Cell (i,j) contains the consecutive edges
{i,i+1} and {j,j+1}, and if j = i+2 also {i+1,i+2}: the V−4 diagonal cells (i,i+2) lie in THREE hooks (as row cell of
hook i, corner of hook i+1, column cell of hook i+2); enumeration: V = 10 → 15 cells in 2 hooks, 6 in 3. Hence
Σ_hooks (hook sum) = 2 M_4(0) + Σ_i σ(i,i+2), and the hook bound gives 2 M_4(0) + Σ_i σ(i,i+2) ≤ (V−2) b, not
2 deg ≤ (V−2) b. (The latter inequality is true anyway, trivially, from D(V) ≤ (V−2)b/2, but it does not follow from
the hook count as written.) Fix: correct the multiplicity and the formula (see Fixes).

### A3. Strip lemma — CONFIRMED (the inequality is sign-only; the blocker needs GP)
Counting: vertical F1 ⇒ at most one positive cell per column, so P → {3,…,V−2} is injective; horizontal F1 ⇒ inside a
run of used columns consecutive cells are in different rows, so each consecutive pair is a diagonal pair of the block at
those two columns; |P| = k + (number of consecutive pairs) = k + u (a block holds at most one positive diagonal — both
would be four positive cells, against horizontal F1 — and the columns-(3,4) "triangle block" holds none by the
first-diagonal F1, so it does not matter whether u counts it). k ≤ max runs in a subset of V−4 consecutive columns
= ⌈(V−4)/2⌉, which equals ⌊(V−3)/2⌋ for V = 2n (n−2 both) and V = 2n+1 (n−1 both). A = |P| − |N|. So A ≤ k + u − |N|
≤ b + u − |N|. Verified on ~370 solver models (GP and no GP, V = 10, 12): 0 violations.
F2 (blocker): (1,j),(1,j+1),(2,j),(2,j+1) are the four facets containing {2,j+1} for 4 ≤ j ≤ V−3 (for j = V−2 the
partner facets contain 0). The contraction chi'(p,q) = chi(2,j+1,p,q) on {1,3,j,j+2,0} satisfies the rank-2 3-term GP
(= the rank-4 relations with σ = {2,j+1}), hence is a uniform rank-2 chirotope, hence realisable in R²; the 4-cycle
1,j,3,j+2 turns by < π per step, total turning ∈ (−4π, 4π) ⇒ winding ∈ {−1,0,1} = net signed passes of any generic
direction d = −w_0. A positive sink is a positive pass (sink ⇒ d in the open sector, s_G = +1 ⇒ positive turn by the
convention checked above), so two positive diagonal sinks give +2 and one of the other two steps is a negative pass: a
cell with s = −1 and −C_0 in its rank-2 sector (a negative sink or a negative cell with 1 or 2 positive edge
coordinates). SAT check: positive diagonal pair asserted + "neither other cell is negative-with-sector" is UNSAT with
GP for every block and both diagonals at V = 10, 11, 12, and SAT without GP (`check1_paper.py` A3). CONFIRMED, and
it is correctly flagged as GP-dependent. Note that F2 is not used in the inequality A ≤ k + u − |N|.

### A4. Rung 1, A ≤ V−5 — CONFIRMED
|P| ≤ number of used columns from {3,…,V−2}; column 3 holds only (1,3); column 4 holds (1,4) (horizontal neighbour of
(1,3)) and (2,4) (first-diagonal neighbour, triangle {2,3,4}); so columns 3 and 4 are never both used and
|P| ≤ V−5, A ≤ |P|. V = 7: cells (1,3),(1,4),(1,5),(2,4),(2,5), bound 2; V = 8: bound 3. Computed max A = V−5 for
V = 7..14 with and without GP (B1), so the bound is sharp in the relaxation at every V, odd included (the record says
"sharp (P233, P234)" = even V only; at odd V it is 2b−2, also attained).

### A5. Row-lemma "iff" → "only if" — CONFIRMED, and the bound survives
A sink needs all four coordinates negative; the rank-2 sector condition is two of them. Witness: with all GP at
V = 10, 12, for every cell (1,j), "s = +1, sector coordinates negative, coordinate on C_1 (or on C_2) positive" is SAT
(`check4_a5_onlyif.py`), so sector ⇏ sink. The row bound ⌈L/2⌉ follows from the sign-only F1 alone: a row is a path of
L triangle-sharing cells, positive sinks are an independent set in a path (≤ ⌈L/2⌉), and the signed sum ≤ #positive
sinks. The turning-number proof sketch in section 8 was also wrong in a second way: net passes = positive − negative
passes, and negative passes need not be sinks, so "signed sinks ≤ net passes" does not hold; the independent-set
argument is the correct one. (Same for the hook bound ⌈(V−4)/2⌉ = b.)

Section 1 (only even V needs (S_V)): CONFIRMED. c_1 = row 1 = M_4(0) on C(V,4) minus M_4(0) of the restriction to
{0,2,…,V−1} (same 4-sets, GP of a subset is a subset, eps = +1 on both staircases); row 1 has L = V−4 so c_1 ≤
⌈(V−4)/2⌉, which at odd V equals b = D(V) − D(V−1). Section 5 algebra (prefix law ⇔ cost of the first 2j vertices
≤ D(V) − D(V−2j−2)): CONFIRMED by hand (Σ_{k≤j} b_k = D(V) − D(V−2j); D(W) − b(W) = D(W−2) at even W).

## B. Independent computations (own encoder)
- **B1 (rung 1)**: max signed sum of rows 1–2 at v = 0, V = 7..14: **2,3,4,5,6,7,8,9 = V−5, identical with and
  without GP** (`check2_compute.py` b1; ≤ 2 s each). As the record says (P236).
- **B2 (P235)**: first-diagonal pairs (k,k+2),(k+1,k+3), all k, V = 8..12, **no relations**: both positive UNSAT, both
  negative UNSAT (every pair); controls (1,j),(2,j+1), j ≥ 4: SAT without GP and with GP (V = 10, 12). Reproduced.
- **B3 P233 frontier**: Pareto-maximal strip profiles (window share−3..single max as in the script): **V = 10: 6;
  V = 12: 22**, the same 22 profiles as the log (every one with Σe = 0; single-strip excess 2,1,0 and 3,2,1,0). The
  V = 10 count is unchanged with a window share−6 (so it is not a window artefact there; V = 12 not re-run wider).
- **B3 P234 prefix maxima, V = 14 with GP: excess 4, 3, 2, 1, 0** (raw 9, 12, 14, 15, 15; j = 5 is D(14) = 15), 158 s.
  **Without GP (P236): V = 10: 2, 3, 3; V = 12: 3, 5, 6, 6; V = 14: 4, 7, 9, 10, 10**; totals 9, 16, 25. Also with GP at
  V = 10, 12: 2,1,0 and 3,2,1,0. All as recorded.
- **B3 P237**: rows 1–4 ≥ law + 1 (law 6 at V = 10, 9 at V = 12): **UNSAT with all GP, SAT without** (max rows 1–4
  without GP: 8 and 12; with GP: 6 and 9). Own deletion-minimal cores over 6-sets: V = 10: 12 six-sets (forward order;
  all contain 0; 11 meet {1,2,3}) and 13 (reverse order); **V = 12: 37 six-sets (36 contain 0) forward, 20 six-sets
  (all 20 contain 0) reverse**. The record's "33/35 contain 0, so 'all contain 0' is wrong" is therefore an artefact
  of one deletion order: another order gives a core with every 6-set containing 0.
- **Extra (not asked; `check3_rung2_subsets.py`)**: which sub-families of GP already force rung 2? V = 10 and 12,
  rows 1–4 ≥ law + 1: UNSAT with GP restricted to 6-sets containing 0 (6930 relations at V = 12), and to 6-sets meeting
  {1,2,3}; **SAT (rung 2 fails) with all relations whose contraction pair contains 0, with all hook contractions
  σ = {i,i+1}, with both families together, and with σ ∈ {{2,3},{3,4}} only.** So no family of single-edge
  contractions (the "local" picture of the strip/hook lemmas) proves rung 2 at V = 10, 12, but the 6-sets through the
  viewed vertex do. Window probe: 6-sets inside {0,…,w} suffice only from w = V−2 on (V = 10: w = 8; V = 12: w = 10),
  so the relations needed reach the last column. That is a cleaner statement of the record's section 8 than the
  core sizes.

## C. Overstatements and provenance
1. **Title / section 5: "prefix law (exact bound, out-of-sample at V = 14)".** It is a conjecture fitted at V = 10, 12
   and confirmed at V = 14 only (three even values, in the GP relaxation at one vertex). "Exact" means "attained at
   those V"; write it as a conjecture with the evidence, not as a law.
2. **Section 8: "rung 2 is NOT a small local lemma at the level of relations"; "no single contraction carries the
   argument".** Rests on deletion-minimal cores, which are order-dependent (my V = 12 cores: 37 vs 20 six-sets, and
   20/20 vs 36/37 containing 0). The sizes 55/118 relations are upper bounds on a smallest core, not evidence that none
   is small. What IS established (my check3): hook-contraction relations alone, and relations with 0 in the
   contraction pair alone, do not suffice; 6-sets containing 0 do. State that instead.
3. **Section 6, hook-sum corollary** — wrong as written (A2 above). Also the hook lemma is not new: the pair
   (k,k+2),(k+1,k+3) is the staircase diagonal (i,j)–(i+1,j+1), j = i+2, listed as an F1 edge in the reviewed P229
   record (section 3) and in the P229 referee report (R3, "share the triangle {i+1,i+2,i+3} → F1 edge"); P235's
   prediction "needs GP" contradicted already-reviewed material. The genuinely new (and correct) piece is the
   consequence |P| ≤ V−5 via "columns 3 and 4 never both used". Say "hook = link cycle of {i,i+1} minus the two steps
   through 0; the F1 edges of the staircase are exactly the consecutive hook pairs" and cite P229.
4. **Section 2, "F1 ... needs no relations — confirmed by P235(iii)"**: true for the triangle form; the link-cycle form
   stated first in F1 needs GP (A1). The strip inequality is sign-only; the blocker statement is GP-only; the record
   mixes them under one heading "Ingredients (rank-2 contraction ...)". Separate them.
5. **Status line "strip lemma, hook lemma and rung 1 = paper proofs"**: all three are sign-only consequences of the
   triangle form of F1 and the row/independent-set count; after this review they can be marked reviewed. None of them
   touches the GP content of (S_V), which the record itself says starts at rung 2.
6. **Section 1 "Lemma A (published)"**: the inequality c_1 ≤ ⌈(V−4)/2⌉ is the row lemma (F1 on row 1); the cited doc
   is not in the package — I checked the inequality and the arithmetic, not the citation.
7. **Section 6 "sharp (P233, P234)"** for rung 1: sharp at V = 10, 12, 14 by those runs; my B1 shows it is sharp in the
   relaxation at every V = 7..14. Minor.
8. **Section 5 "Reading: excess is never created out of nothing below; each strip below can absorb at most one unit"**
   is an interpretation of three data points, fine as such; do not promote it.
9. Section 4 odd-V remarks ("slack (irrelevant)") and the P232 table were not re-run (not requested).

## Fixes (exact)
- §6 corollary: replace "every cell lies in exactly two hooks ... so 2 deg ≤ (V−2) b" by "a cell (i,j) lies in the hooks
  of {i,i+1} and {j,j+1}, and the V−4 diagonal cells (i,i+2) also in the hook of {i+1,i+2}; summing the hook bound gives
  2 M_4(0) + Σ_i σ(i,i+2) ≤ (V−2) b".
- §2 F1: state the triangle form as the lemma (any two facets sharing a triangle are never both sinks of the same sign
  at a vertex outside both; proof = the four-line sign identity above), and the link-cycle form as a corollary that
  needs the rank-2 contraction (GP). Move F2 under a "needs GP" heading.
- §6 hook lemma: cite P229 §3 / referee R3 for the first-diagonal F1 edges; keep only "columns 3, 4 never both used ⇒
  |P| ≤ V−5" as new.
- §5/§7 "prefix law": "conjecture (prefix law), fitted at V = 10, 12, confirmed at V = 14".
- §8: replace the "not a small local lemma" conclusion by the check3 statement (hook contractions / σ ∋ 0 insufficient;
  6-sets ∋ 0 sufficient at V = 10, 12), and note that core sizes depend on the deletion order (20 vs 37 at V = 12).
- §8 row-lemma note in the samesign excerpt: the independent-set argument replaces the turning argument (A5).

## Numbers reproduced (summary)
V−5 for V = 7..14 (GP and no GP); P235 UNSAT (all k, V = 8..12, no relations) and SAT controls; frontier 6 (V = 10),
22 (V = 12); prefix excess V = 14 GP 4,3,2,1,0 and no-GP 4,7,9,10,10 (V = 10: 2,3,3; V = 12: 3,5,6,6); rows 1–4 ≥ law+1
UNSAT/SAT at V = 10, 12; cores 12–13 (V = 10) and 20–37 (V = 12) six-sets.

## What I would do next
1. Rung 2 as a statement about 6-sets through the viewed vertex: since GP restricted to 6-sets containing 0 already
   proves rows 1–4 ≤ 3b−3 at V = 10, 12, find the smallest such family by a MUS/MCS enumeration (not one deletion
   order) and look for a structure (e.g. all 6-sets {0} ∪ {two consecutive pairs} ∪ {one more point}) — that is the
   shape a hand proof could use, and it is cheap to run.
2. Before the max-plus chain of section 9 item 2, note what check3's window probe says: with GP restricted to 6-sets
   inside {0,…,w}, rung 2 at V = 10 needs w = 8 and at V = 12 needs w = 10, i.e. 6-sets reaching the last column
   (every point but V−1); windows {0,…,V−3} do not suffice. So rung 2 is global in the labels even though it is a
   statement about rows 1–4; a left-to-right scan with a finite state will need the far end in its state. Measure
   the same at V = 14 before building the scanner.
3. Keep the prefix law as the organising conjecture and test one more even V out of sample (V = 16, rows 1–4 only,
   which is cheap) before building anything on it.
