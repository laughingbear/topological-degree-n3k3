# n = 4: the pentagon chain — the third rung gains at most 2k + 2 for every k, and an octagon and an m-gon link at most 2m times (2026-12-09)

Twenty-sixth addendum to the n = 4 results of this repository. It continues the twenty-fifth
([n4-linking-bounds/](../n4-linking-bounds/README.md)), whose setting, orientation convention and Proposition 25.5 are used unchanged.
Found with Claude. Theorem 26.2 is computer-assisted (a finite chain with 3,840 states and an explicit potential); Theorems 26.3 and
26.4 follow from it by short arguments. Everything in sections 1–4 was checked in an independent cold review in a fresh session, in
which the reviewer rebuilt the chain from scratch with code of his own (`referee/`), and the write-up as a whole was audited by a
second referee in a further fresh session, who re-ran every script, recounted the linking numbers of the review's best configurations
with code of his own and proposed the wording of §3 (exactness), §4 (parity in Proposition 25.5) and §5 used here. Not peer-reviewed.

**In one paragraph.** Seen from the vertex A₀, the six rows of the third rung split into two blocks of three, and each block is the
fan of a pentagon: (A₀, A₁, A₂, A₃, A₄) and (A₀, A₄, A₅, A₆, A₇). A pentagon is small enough for its column chain to be computed
completely — it lives on the 3,840 sign maps of six points — and the answer is as simple as it could be: **k consecutive columns of a
pentagon gain at most k + 1, for every k.** Adding the two pentagons gives the bound that Addenda 23–25 left open for all window
lengths: **at the third rung, k consecutive columns gain at most 2k + 2, for every k** — the exact value for even k and one above the
exact value for odd k, wherever the exact value is known (k ≤ 9). In the language of Addendum 25: **an octagon and a polygon with m
sides, disjoint, on S³ or in R³, have linking number at most 2m in absolute value**, a pentagon and an m-gon at most m. Together with
Theorem 25.6 the bound mn/4 now holds for n = 4, 6 and 8 against every m. These are statements about real configurations and about sign
maps satisfying the Grassmann–Plücker relations of the two pentagons with each pair of consecutive columns; they say nothing about the
smaller relation system G₃ of Addenda 23–24.

## 1. Setting and the splitting

As in Addendum 25, §1: vectors in R⁴, χ = sign of the determinant; a polygon is a closed chain of geodesic arcs on S³ between
consecutive vectors, no two consecutive vectors antipodal; for a base polygon A = (A₀, …, A_{n−1}) the cell of row i (1 ≤ i ≤ n − 2) of
the column J → K is (A_i, A_{i+1}, J, K), it is a sink of sign g if χ(A_i, A_{i+1}, J, K) = g and replacing any one entry by A₀, in
place, gives −g, and the gain w_A(J, K) is the sum of the signs of the sink rows. Rung 3 is n = 8, rung 2 is n = 6.

**Lemma 26.1 (splitting).** The sink condition of row i involves only A₀, A_i, A_{i+1}, J, K. Hence for an octagon A = (A₀, …, A₇):
w_A(J, K) = w_P(J, K) + w_Q(J, K), with the pentagons P = (A₀, A₁, A₂, A₃, A₄) (rows 1–3 of A) and Q = (A₀, A₄, A₅, A₆, A₇)
(rows 4–6 of A = rows 1–3 of Q; the relabelling 0,4,5,6,7 → 0,1,2,3,4 preserves the order, hence every sign). For a hexagon
A = (A₀, …, A₅): w_A = w_P + w_T with P = (A₀, …, A₄) and the triangle T = (A₀, A₄, A₅), whose single row is row 4 of A.
(Checked by the reviewer on 100,000 + 100,000 random real columns, row by row, 0 mismatches.)

## 2. The pentagon chain

*Chain.* States: the sign maps on the 4-subsets of {0,1,2,3,4,J} that satisfy the fifteen 3-term Grassmann–Plücker (GP) relations of
that 6-set; there are 3,840. A step s → s′ is a sign map on the 4-subsets of {0,1,2,3,4,J,K} satisfying all 105 GP relations of that
7-set, restricting to s on {0,…,4,J} and to s′ on {0,…,4,K} (K renamed J; the order 0 < 1 < 2 < 3 < 4 < J < K is kept, so no sign
changes). Its weight is the signed number of sinks of rows 1, 2, 3; the chain weight w(s, s′) is the maximum over the steps with the
same (s, s′). There are 3,486,720 steps and 460,800 pairs (s, s′), with chain weights −2: 28, −1: 14,940, 0: 385,680, 1: 59,188, 2: 964.

**Theorem 26.2 (computer-assisted).** (a) The largest total weight of k consecutive chain steps, from any start, is k + 1 for
k = 1, …, 40. (b) The function φ on the states defined as the least φ ≥ 0 with φ(s′) ≥ φ(s) + w(s, s′) − 1 on every pair exists; it
takes the value 0 on 3,270 states and 1 on 570. Hence k consecutive steps weigh at most k + 1 for every k.
(c) Consequently, for every real pentagon P = (A₀, …, A₄) and all real columns c₀, …, c_k such that each 7-set
{A₀, …, A₄, c_{t−1}, c_t} is in general position: Σ_t w_P(c_{t−1}, c_t) ≤ k + 1; and the same for every sign map on these points that
satisfies the GP relations of those 7-sets.
*Proof.* (a), (b): computation, `code/p322_pentagon_chain.py` (which uses the chain builder `code/c6_chain_own.py`, written by the
reviewer of Addendum 25, up to its array `W`), log `logs/p322_pentagon_chain.log`; the potential inequality is verified on all 460,800
pairs. Independently rebuilt from scratch by the reviewer of this addendum (`referee/p2_chain_rebuild.py`: own enumeration, sinks
evaluated literally on every 7-point map), with identical numbers. Given φ, a walk of k steps weighs at most
k + φ(end) − φ(start) ≤ k + 1. (c): real determinant signs satisfy every GP relation, so two consecutive real columns give one step of
the chain, whose weight is at most the chain weight of its pair; the state after the step is the restriction to {0,…,4,K}, which is the
state before the next step; and the bound holds from any start. (Checked by the reviewer on 300,000 real steps: no missing transition,
no real gain above the chain weight, no violation of the potential.) ∎
Second method, all GP relations on all points, SAT with exact two-sided sinks (`code/p320_cyclic_sat.py`, `logs/p322_pentagon_sat.log`;
reviewer's own encoder `referee/my_sat.py`): pentagon windows have maximum exactly k + 1 for k = 1, …, 6 (reviewer: k ≤ 8).

## 3. The third rung for every window length

**Theorem 26.3.** At the third rung, k consecutive columns gain at most 2k + 2, for every k ≥ 1: for every real octagon
A = (A₀, …, A₇) and real columns c₀, …, c_k with each 7-set {A₀, A₁, A₂, A₃, A₄, c_{t−1}, c_t} and {A₀, A₄, A₅, A₆, A₇, c_{t−1}, c_t} in
general position, Σ_t w_A(c_{t−1}, c_t) ≤ 2k + 2; and likewise for every sign map satisfying the GP relations of those 7-sets, in
particular for every sign map satisfying all GP relations.
*Proof.* Lemma 26.1 and Theorem 26.2(c), applied to P and to Q. ∎
Comparison with the exact values L₃(k) under all GP relations (Addenda 23–24: 3, 6, 7, 10, 11, 14, 15, 18, 19 for k = 1, …, 9;
re-derived for k ≤ 8 by the reviewer's encoder, `referee/sat_rung3_win.out` for k ≤ 6 and `referee/sat_extra_r3.out` for k = 7, 8):
2k + 2 = 4, 6, 8, 10, 12, 14, 16, 18, 20. **For k ≤ 9, where L₃(k) is known, the bound is exact for even k and exceeds L₃(k) by one
for odd k.** So the growth rate 2 per column of the conjectured uniform middle law (Addendum 24), proved exactly in Addenda 23–24 for
k ≤ 9, holds for all k as an upper bound; what remains open at the third rung is the exact value for k ≥ 10 — by the middle law it
would be 2k + 2 at even k (the bound attained) and 2k + 1 at odd k (one below the bound).
*Scope.* The relations used are exactly those of the 7-sets named in the theorem — nothing relating {A₁, A₂, A₃} to {A₅, A₆, A₇} and
nothing between non-consecutive columns. The relation system G₃ of Addenda 23–24 contains only two 6-sets through A₇ and does not
contain these; Theorem 26.3 is therefore not a statement about G₃, and the all-k question inside G₃ is as it was.

## 4. Linking numbers

**Theorem 26.4.** Let A and B be disjoint geodesic polygons on S³ (in particular: disjoint polygons in R³), B with m sides.
(a) If A is an octagon, |lk(A, B)| ≤ 2m. (b) If A is a pentagon, |lk(A, B)| ≤ m. (c) If A is a hexagon, |lk(A, B)| ≤ ⌊3m/2⌋
(Theorem 25.6, by a second proof). Hence |lk(A, B)| ≤ mn/4 whenever A has n ∈ {4, 6, 8} sides.
*Proof.* By Proposition 25.5 the cyclic sum S of the gains of the columns B₁ → B₂ → … → B_m → B₁ equals lk(A, −B). (Addendum 25
states Proposition 25.5 for even n, the rungs of its setting; nothing in its justification — Lemma 25.1 row by row, and the cone F_A,
which exists for every n — uses that parity, so it holds for the pentagon as well; for the pentagon the identity lk(A, −B) = ±S was
also confirmed numerically on every best configuration of the review, `referee/search_lk5.out`.) In general position,
run r times round B: (a) r·S ≤ 2rm + 2 by Theorem 26.3, (b) r·S ≤ rm + 1 by Theorem 26.2(c), for all r; so S ≤ 2m, resp. S ≤ m.
(c) By Lemma 26.1 the hexagon's gain is the pentagon's plus the triangle's. A sink of sign g of the triangle (A₀, A₄, A₅) in the column
J → K requires χ(A₀, A₄, A₅, J) = g and χ(A₀, A₄, A₅, K) = −g, i.e. the column crosses the triangle's hyperplane in the direction g;
along a path the crossings of a fixed hyperplane alternate in direction, so k consecutive columns gain at most ⌈k/2⌉ from the
triangle and at most (k + 1) + ⌈k/2⌉ in all; hence r·S ≤ rm + 1 + ⌈rm/2⌉ and S ≤ ⌊3m/2⌋. In each case a reflection of R⁴ negates χ
and S, −B ranges over all m-gons, and lk is unchanged by small moves that keep the polygons disjoint, which removes the
general-position hypothesis. For n = 4: two adjacent rows are never sinks of the same sign (row i of sign g forces χ(A₀, A_{i+1}, J, K)
= −g, row i + 1 of sign g forces it to be +g), so a quadrilateral's column gains at most 1 and |lk| ≤ m. ∎
The reviewer tried to exceed these bounds with real polygons (annealing; linking numbers computed without sinks, by crossing counts
and the Gauss double sum) and with real windows of the third rung; nothing exceeded a bound (`referee/search_*.out`).

## 5. Remarks

- *Correction to Addendum 25.* Its §6 and §8 list the octagon bound |lk| ≤ 2m as open. It is Theorem 26.4(a).
- *The conjectured exact maximum must be read for real polygons only.* Addendum 25, §5, conjectured that the maximal linking number
  of an n-gon and an m-gon is ⌊n/2⌋⌊m/2⌋ − [m and n both even]. For sign maps satisfying all GP relations this fails at odd m: for a
  pentagon and a closed chain of m columns the cyclic maximum is 9, 10, 11 for m = 9, 10, 11 (SAT at m, UNSAT at m + 1;
  `referee/sat_pent_cyc.out` for m = 9, `referee/sat_extra_pentcyc2.out` for m = 10, 11; for m = 9 also `logs/p322_pentagon_sat.log`),
  against 2⌊m/2⌋ = 8, 10, 10 — above it at m = 9 and 11, equal at m = 10. We do not know whether those sign maps are realisable by
  vectors (an attempt to realise one, `referee/realize_5_9.out`, was inconclusive). For m = 3, …, 8 the pentagon's cyclic maximum is
  2, 4, 4, 6, 6, 8 = 2⌊m/2⌋ (both encoders).
- *Attainment by real vectors.* The values 6, 7, 11 of the third rung at k = 2, 3, 5 are attained by real configurations
  (Addendum 25, §6), and the pentagon bound of Theorem 26.4(b) is attained at m = 4, on S³: the search configuration
  `referee/best_lk5_m4.npy` has |lk| = 4 = m, re-counted by crossing number (its vertices do not lie in an open hemisphere, so it
  gives no R³ example). Whether 2k + 2 is attained by real configurations for even k ≥ 4, and whether 2m is attained by a real
  octagon and m-gon, is open; in these open cases the reviewer's searches stayed below the sign-map maxima, and his attempts to
  realise extremal sign maps were inconclusive.
- *Why the pentagon.* For the fan from A₀ of a general n-gon, three consecutive rows form a pentagon (at most k + 1), two a
  quadrilateral (at most k), one a triangle (at most ⌈k/2⌉). This reaches rate at most n/4 per column precisely for n = 3, 4, 5, 6, 8
  (with equality for n = 4, 6, 8; below it for n = 3, 5). For the fourth rung (n = 10) the natural pieces are a pentagon and a
  heptagon, and the heptagon's chain lives on eight points.

## 6. Not claimed

The exact third-rung value for k ≥ 10 (conjecturally 2k + 2 at even k and 2k + 1 at odd k); anything about the relation system G₃;
attainment of the bounds of Theorems 26.3 and 26.4 by real vectors beyond the cases named in §5; the conjectured exact maxima of
linking numbers; bounds for n-gons with n = 7 or n ≥ 9; novelty (the literature search of Addendum 25, §7, and a further search by
this addendum's reviewer found no proof of |lk| ≤ mn/4, of |lk| ≤ 2m for an octagon or of |lk| ≤ m for a pentagon; neither search was
exhaustive).

## 7. Files

`code/` — `c6_chain_own.py` (chain builder, numpy only; from Addendum 25's review), `p322_pentagon_chain.py` (pentagon chain, window
maxima, potential and its verification; about 15 s), `p320_cyclic_sat.py` (SAT, all GP relations: `python3 p320_cyclic_sat.py n m T
cyc|win`). numpy; python-sat for p320. Run from inside `code/`.
`logs/` — their outputs (`p322_pentagon_sat.log`: pentagon windows k = 1..6, closed m-gons m = 3..9).
`referee/` — the cold review: `REPORT.md`, the reviewer's scripts (own sink test, own chain rebuild, own SAT encoder, real-vector
searches, linking numbers without sinks, realisation attempts) with their outputs, SAT models and best configurations found. The
report refers to the review package of that day (`CLAIMS.md`: P1 = Lemma 26.1, P2 = Theorem 26.2, P3(a) = Theorem 26.3,
P3(b)–(e) = Theorem 26.4). The referee scripts read and write absolute paths of that session (`/home/claude/ref/…`:
`p2_chain_rebuild.py` writes there what `p2c_real_steps.py` reads, and `search_real.py` saves its best configurations there), and
`code/c6_chain_own.py` writes to `/tmp`, as in Addendum 25.
`referee/writeup/` — the write-up review: `WRITEUP-REVIEW-REPORT.md` and the second referee's scripts and outputs (SAT re-runs, own
potential check, own linking-number recounts). `SHA256SUMS`.
