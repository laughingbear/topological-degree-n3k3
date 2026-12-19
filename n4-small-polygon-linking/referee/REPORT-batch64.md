# Batch 64 cold review: P567 (heptagon linking bound; (B) for L = 10, 12 by splitting)

Referee: independent cold review, 2026-12-18. Cloud container only. All code is my own and is in `/home/claude/review64/work/`.
Every linking number reported below was computed in exact integer or `Fraction` arithmetic.

## Verdicts

- **(a) Heptagon, |lk(A, B)| ≤ ⌊3m/2⌋ on S³: CONFIRMED.** The bound is sharp on S³ for m = 4, 6, 8 (see C5). It is computer-assisted:
  it rests on the Addendum 38 certificate.
- **(b) Splitting; (B) for L = 10 and 12 against every m: CONFIRMED WITH FIXES.** The fixes are wording and attribution only. The
  mathematics holds. The most useful fix is to state the consequence symmetrically: (B) holds for every pair (L, L′) in which at least
  one of L, L′ is in {3, …, 8, 10, 12}.

No critical or moderate errors.

## C1. Does Theorem 38.1 apply to an arbitrary closed polygon B on S³?

Yes.
- **What L(k) is.** L(k) is a maximum over all sign maps of the span-1 relaxation. It needs no ordering, no hemisphere condition and
  no assumption on where the columns lie, apart from each 9-set {h₀, …, h₆, c_{q−1}, c_q} being in general position. Real vectors in R⁴
  satisfy every GP relation, so real configurations with B not in an open hemisphere are included.
- **Start and end.** The certificate telescopes with a free start and a free end (README 38, §2).
- **The two halves of the heptagon signs.** pp and pm with Lemma S cover all heptagon sign patterns. mp and mm are a second, direct
  certificate for the other half.
- **Which vertex is A₀.** The choice does not matter, because lk does not depend on which 2-chain bounds A.
- **The "+C_j" convention.** The gain is computed with the column points +B_q, as in Addendum 25's w(J, K). Proposition 25.5 then gives
  lk(A, −B), and −B ranges over all m-gons.
- **Repeated and degenerate vertices.** Non-consecutive repeated vertices of B do no harm. Consecutive vertices are distinct and not
  antipodal by the definition of a polygon. General position is reached by a small move that keeps the polygons disjoint, as in
  25.6(iv).

Checks:
- **Proposition 25.5 for odd n** (`t1_prop255.py`). On S³, for 1,500 random integer pairs (n = 5..9, m = 3..9; 621 with n = 7), the
  cyclic gain equals the join degree Σ χ·[p ∈ cone] at three generic points p in every case (0 mismatches). In R³, on 1,384 lifted pairs
  (591 with lk ≠ 0), the gain sum over the columns of −lift(Q) equals −lk_classical(P, Q) exactly. lk_classical was counted from exact
  signed crossings (0 mismatches). The minus sign is Addendum 25's convention.
- **The shipped leaf files applied to real data** (`t2_cert_real.py`). This uses my own determinants, sink test, class computation and
  leaf lookup. I took 400 random real heptagons, which fell into all four quarters (pp 89, pm 86, mp 112, mm 113), each with 5 closed
  real polygons B (m = 3..10, 2,000 chains). Each heptagon lies in exactly one leaf. The leaf condition 2·gain − 3 + φ(J) − φ(K) ≤ 0
  held on every edge (0 violations, 103 tight edges). No chain had 2|S| > 3m.

## C2. Is the round trip valid?

Yes.
- **The r-times walk.** The constraints of the span-1 relaxation, and the gains, involve only the 9-sets of consecutive column pairs.
  In the r-times walk every such 9-set is a real one. The 4-subsets that join non-consecutive columns, including the repeated labels
  c_q and c_{q+m}, are unconstrained and can be set arbitrarily. So the walk is a legal window. r·S ≤ ⌊(3rm + 5)/2⌋ for every r gives
  S ≤ 3m/2.
- **A shorter route.** For a closed chain, c_m = c₀, so telescoping the certificate gives 2S ≤ 3m directly, with no r. For the same
  reason, the direct files mp and mm give the bound on their half without Lemma S, because max φ cancels on a closed chain. This is
  optional, and mm is not referee-checked.

## C3. Additivity and the per-piece bounds

- **Additivity.** Take F_A = Σ_{i=1}^{L−2} (A₀, A_i, A_{i+1}). This is exactly the sum of the fans from A₀ of the pieces
  (A₀, A_a, …, A_b), with the same orientations. So for B in general position (missing the chords, after a small move that keeps it
  disjoint from A), lk(A, B) = I(B, F_A) = Σ_pieces lk(P, B).
  - This direct argument is cleaner than citing Lemma 26.1, which is stated only for the octagon and hexagon. The general row split is
    immediate.
  - Checked in `t8_split.py`: 600 random S³ pairs (L = 9, 10, 11, 12; 252 with lk ≠ 0). Total gain = sum of the piece gains = join
    degree of A, and each piece's gain = its own join degree (0 mismatches).
- **The per-piece bounds.** All are on S³ against every m-gon:
  - triangle: ⌊m/2⌋ (Thm 25.4, or Lemma 41.4);
  - quadrilateral: ≤ m. This comes from the end of the proof of Theorem 26.4: two adjacent rows are never sinks of the same sign, so a
    column gains at most 1. That is a sign-map argument and is valid on S³. Corollary 41.5 gives 2⌊m/2⌋ ≤ m as well. So ρ = 1 is
    right. The ℝ³-only "m − 1" of draft A42 is not used.
  - pentagon: ≤ m (26.4b);
  - hexagon: ⌊3m/2⌋ (25.6);
  - heptagon: ⌊3m/2⌋ (part (a));
  - octagon: 2m (26.4a).

## C4. Arithmetic and other combinations

- **The excess table.** The excesses e = ρ − r/4 are right, and L = Σr + 2 gives "(B) iff Σe ≤ 1/2". The only pairs with Σe ≤ 1/2 use
  two pieces of excess 1/4 (triangle, pentagon or heptagon). They give L = 4, 6, 8, 10 (pentagon + heptagon) and 12 (heptagon +
  heptagon). Odd L ≥ 9 would need a single piece, so it is out of reach.
- **Dynamic programme** (`t6_dp.py`). I closed all published bounds under chord splitting of both polygons, for L, m ≤ 40. The bounds
  used were:
  - the fan bound (Cor 41.5);
  - 25.6 together with 25.7's −1 for 3 ≤ m ≤ 11;
  - 26.4;
  - 41.6;
  - (a);
  - optionally also the SAT cyclic maxima quoted as remarks in 25 §5 and 26 §5.

  (B) follows exactly for the pairs in which L or m is in {3, …, 8, 10, 12}. The −1 terms and the small-m SAT values add **no** further
  pair. The smallest pair still open is **(9, 9)**, then (9, 11), (11, 11), (9, 13), and so on. Without (a), (B) fails to follow already
  at (7, 9) and (9, 7).

## C5. Numerical sanity checks (exact linking numbers)

- **Heptagon on S³** (`t3_planar7.py`). The repository's planar S³ heptagon witnesses (`n4-linking-bounds/referee/c6_break_n7_planar.json`),
  recomputed exactly and checked by perturbation and by the join degree at two points, give |lk| = 3, 6, 6, 9, 9, 12 for m = 3..8. So
  **⌊3m/2⌋ is attained on S³ for m = 4, 6, 8**. At odd m the bound is not reached (3(m−1)/2 = ⌊3m/2⌋ − 1).
- **Annealing on S³** (`t7_S3_anneal.py`, about 0.3–0.7 M moves per m from those witnesses, exact objective). For m = 3..8 the best
  values were 3, 6, 6, 9, 9, 12. Nothing went above ⌊3m/2⌋.
- **Annealing in ℝ³** (`t4_anneal_R3.py`, random starts; `t5_seeded.py`, seeded from the hexagon ℝ³ witnesses with a vertex inserted).
  The heptagon's best values for m = 4..10 were 5, 6, 8, 9, 11, 11, 11. This is ⌊3m/2⌋ − 1 for m ≤ 8, always ≤ ⌊3m/2⌋, and each
  value was rechecked by the `Fraction` crossing count and by the gain sum.
- **10-gons in ℝ³.** For m = 3..8 the best values were 3, 6, 7, 8, 9, 11, far below 10m/4.

The searches are weak lower bounds only.

## C6. Novelty within the repository

I grepped all READMEs and referee reports for heptagon linking statements, ⌊3m/2⌋, 7m/4, 10- and 12-gons, and "(B) holds".
- **No addendum states (a) or (b).** Addenda 37 and 38 use the heptagon only for windows of the staircase, and Addendum 41 does not
  mention the heptagon bound.
- **Addendum 41 is out of date.** Addendum 26 §4 already gives |lk| ≤ mn/4 for n = 4, 6, 8, and pentagon ≤ m ≤ 5m/4. So (B) for
  L ∈ {3, 4, 5, 6, 8} against every m already follows from Addenda 25–26 and Lemma 41.4. Yet Addendum 41 (its §3, Corollary 41.5 and
  Theorem 41.6, and the top-level README) says (B) is known only for min ≤ 4 and for (5,5), (5,6), (6,6), (5,7).
  - Theorem 41.6 is therefore subsumed, and by sharper bounds: (5,6) ≤ 6 and (5,7) ≤ 7 by 26.4b, (6,6) ≤ 9 by 25.6.
  - It is still a valid independent check.
- The ear and chain-splitting idea itself appears in the batch-53 report (its P5), so additivity is not new. Its use here is.

## Numbered findings

1. **(minor, attribution)** (b)'s "(B) holds for L = 3, …, 8" is new only at L = 7. L = 3, 4, 5, 6, 8 are in Addenda 25/26 and
   Lemma 41.4. Say so.
2. **(minor, needed correction elsewhere)** Addendum 41 (README §3 item 3, the sentence after Cor 41.5, and the top-level README entry)
   understates what is known, as described in C6. Add a note there.
3. **(minor, statement)** State the result symmetrically, and name the first open pair (9, 9) instead of "first open L are 9, 11,
   L ≥ 13".
4. **(minor, rigour)** In (b), say that B is first moved slightly, keeping it disjoint from A, so that it misses the chords and every
   9-set is in general position. Chord endpoints are generically not antipodal. Prefer the direct 2-chain identity F_A = Σ F_P to
   Lemma 26.1, which is stated only for n = 6, 8.
5. **(minor, scope)** (a) is computer-assisted: it rests on the pp/pm certificate of Addendum 38 (batch 42, re-run twice) and Lemma S.
   Say so in the statement. The direct telescoping argument (C2) may replace "run r times".
6. **(remark)** Add the sharpness: on S³ the bound is attained for m = 4, 6, 8 by the planar witnesses already in the repository. In
   ℝ³ nothing above ⌊3m/2⌋ − 1 was found.

## Wording I would accept

> **Theorem (heptagon; computer-assisted).** Let A be a geodesic heptagon and B a geodesic m-gon on S³ with A ∩ B = ∅ (in particular,
> disjoint polygons in ℝ³). Then |lk(A, B)| ≤ ⌊3m/2⌋. On S³ the bound is attained for m = 4, 6, 8.
> *Proof.* After a small move keeping the polygons disjoint, assume general position. By Proposition 25.5 (valid for every n,
> Addendum 26 §4), the cyclic gain S of the columns B₁ → … → B_m → B₁, computed with the column points +B_q, equals lk(A, −B).
> These m columns form a closed span-1 window of the heptagon. Summing the leaf condition of the Addendum 38 certificate (pp, pm, with
> Lemma S) round the closed chain telescopes to 2S ≤ 3m. Equivalently, r·S ≤ L(rm) ≤ (3rm + 5)/2 for every r. A reflection negates
> χ and lk, and −B ranges over all m-gons. ∎
>
> **Corollary (splitting).** Cutting a polygon along chords from one vertex writes its fan as the sum of the fans of the pieces, so
> lk is additive over the pieces. Combining the bounds triangle ⌊m/2⌋, quadrilateral m, pentagon m, hexagon ⌊3m/2⌋, heptagon ⌊3m/2⌋
> and octagon 2m (all on S³), the two-polygon bound (B), |lk(c, −c′)| ≤ LL′/4, holds whenever L or L′ is in {3, 4, 5, 6, 7, 8, 10, 12}
> (L = 10: pentagon + heptagon; L = 12: two heptagons). The cases L ∈ {3, 4, 5, 6, 8} were already implied by Addenda 25–26. The
> smallest open pair is (9, 9). Combining the published bounds (including Theorem 25.7 for small m) by splitting either polygon gives
> no other pair.

## Files

`/home/claude/review64/work/`:
- `geo.py`: exact determinants, sinks, gains, join degree, exact ℝ³ linking number;
- `t1_prop255.py`: Proposition 25.5 for n = 5..9;
- `t2_cert_real.py`: the leaf files applied to real closed chains;
- `t3_planar7.py`: the sharp S³ witnesses;
- `t4_anneal_R3.py`, `t5_seeded.py`, `t7_S3_anneal.py`: searches, with logs `*.log` and best configurations `*.json`;
- `t6_dp.py`: the combination DP;
- `t8_split.py`: additivity.
