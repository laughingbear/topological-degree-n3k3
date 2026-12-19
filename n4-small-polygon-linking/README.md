# Linking numbers of short polygons: a quadrilateral and an n-gon link at most n − 1 times, the pentagon bound is attained for 8 ≤ n ≤ 13, the conjecture of Addendum 25 fails, and a heptagon links at most ⌊3m/2⌋ times (2026-12-19)

> **Status:** the results were cold-reviewed in batches 61 and 62 (reports in [referee/](referee/)), with the reviewers' own code throughout,
> and a literature check was run (P565). Write-up review: batch 63 (CONFIRMED WITH FIXES, all applied; report in [referee/](referee/)). The heptagon theorem and the splitting
> corollary of §5 were cold-reviewed in batch 64 (CONFIRMED / CONFIRMED WITH FIXES, all applied; report in [referee/](referee/)).
> Not peer-reviewed.

Forty-second addendum. It concerns the stick-link question behind the two-polygon bound (B) of the forty-first addendum
([n4-two-polygon-bound/](../n4-two-polygon-bound/README.md)): how large can |lk(A, B)| be for disjoint closed polygons A, B in ℝ³ with
m and n straight edges? (B) is the statement |lk| ≤ mn/4 (on S³; ℝ³ is the one-hemisphere case). Found with Claude: Theorem 42.1 and
Lemma 42.2 were proposed by Claude Fable 5.2 in reply to our brief; the counterexample of §3 was found by an independent referee
(batch 61); all were checked by independent referees.

**In one paragraph.** (1) **A quadrilateral and an n-gon in ℝ³ link at most n − 1 times, and n − 1 is attained for every n ≥ 3**
(Theorem 42.1). This answers a question posed in Hsu (2014). It sharpens the bound n of Addendum 26 for a quadrilateral. Addendum 25 (§5, the remark
after Theorem 25.7) had already found, by computer and with one encoder, that the sign-pattern maximum for a quadrilateral and an
m-gon is m − 1 for m = 3, …, 10, which implies the upper bound n − 1 for n ≤ 10 (on S³), and that it is attained on S³ for m ≤ 8;
Theorem 42.1 proves the bound for every n by hand, and attains it in ℝ³ for every n. (2) **The pentagon bound |lk| ≤ n of Addendum 26 is
attained in ℝ³**: one explicit pentagon links n-gons exactly n times for n = 8, …, 13 (§3). So the exact maximum for a pentagon and an
n-gon in ℝ³ is n for 8 ≤ n ≤ 13. (3) **The conjecture of Addendum 25, §5,** that the maximal linking number is
⌊m/2⌋⌊n/2⌋ − [m and n both even], **is false for real polygons**: a pentagon and a 9-gon link 9 > 8 times (also 11 > 10 at n = 11 and
13 > 12 at n = 13). Addendum 26 had already shown that it fails for sign patterns. (4) **A heptagon and an m-gon link at most ⌊3m/2⌋ times** (Theorem 42.5, computer-assisted, from Addendum 38), sharp on S³ for
m = 4, 6, 8. With the published bounds and lk's additivity under cutting a polygon into pieces, **(B) holds whenever one polygon has
3, 4, 5, 6, 7, 8, 10 or 12 edges** (Corollary 42.6); the smallest open pair is (9,9) *(on S³; in ℝ³ every pair is settled by Theorem
43.1 of the forty-third addendum, [n4-stick-link-quarter/](../n4-stick-link-quarter/README.md))*. This also corrects Addendum 41, which listed far fewer cases (§5).

## 1. Setting

A, B: disjoint closed polygons in ℝ³ with straight edges (A an m-gon, B an n-gon), lk(A, B) the linking number. B may also be any
closed polygonal walk (a cycle of segments, not necessarily simple) disjoint from A. All bounds below concern |lk|. "General position"
is assumed in proofs and is harmless: a small move that keeps A and B disjoint does not change lk.

For an oriented 2-chain D with ∂D = A and a directed segment e in general position, I(e, D) is the signed intersection number; then
lk(A, B) = Σ_{e ∈ B} I(e, D).

## 2. A quadrilateral and an n-gon

**Lemma 42.2 (hull lemma).** Let K be a convex polytope and D a 2-chain supported on ∂K, every piece oriented outward. Then
I(e, D) ∈ {−1, 0, 1} for every segment e in general position.
*Proof.* A segment meets ∂K at most twice: entering once, leaving once. With outward orientation, entering counts −1 and leaving +1. ∎

*Consequences* (batch 62, item 2a, CONFIRMED WITH FIXES).
(a) If v₁v₂v₃v₄ is a quadrilateral in general position and Tet its tetrahedron, both hinge discs D₁ = [v₁v₂v₃] + [v₁v₃v₄] and
D₂ = [v₂v₃v₄] + [v₂v₄v₁] lie on ∂Tet, with D₁ − D₂ = ±∂Tet; so |I(e, D_i)| ≤ 1 and |lk| ≤ n (Addendum 26's bound for a quadrilateral).
(b) If every edge of A lies on the boundary of conv(A), then A is a simple closed curve on the boundary sphere of the hull and bounds a
disc made of (pieces of) hull faces (if A is planar, A is a convex polygon and bounds a flat disc); so |lk(A, B)| ≤ n for every m. Hence linking more than once per edge of B needs an edge of A
that is an interior chord of conv(A).

**Theorem 42.1.** Let A be a quadrilateral and B a closed polygonal walk with n ≥ 3 edges in ℝ³, disjoint from A. Then
|lk(A, B)| ≤ n − 1. For every n ≥ 3 there are a quadrilateral and a simple n-gon with |lk| = n − 1.

*Proof of the upper bound* (Fable, round 4; batch 62, item 2b, CONFIRMED: checked line by line). Perturb to general position. Let
β₁, …, β₄ be the barycentric coordinates of Tet = conv(v₁, …, v₄), choose the orientations so that D₂ consists of the faces β₁ = 0 and
β₃ = 0 and D₁ of the faces β₄ = 0 and β₂ = 0, with D₁ oriented outward (a choice without loss of generality). By (a), |lk| ≤ n. Suppose |lk| = n;
reversing B if necessary, lk = n.

1. By (a), every edge e of B has I(e, D₁) = I(e, D₂) = 1. Since I(e, D₁) − I(e, D₂) = ±(χ_Tet(start) − χ_Tet(end)), every edge has
   both ends on the same side of ∂Tet, so all vertices of B are on the same side.
2. They are not all inside (then I(e, D₁) = 0), so all are outside, and every edge passes through Tet, entering through a face
   i ∈ {1, 3} and leaving through a face j ∈ {2, 4}.
3. Take an edge P → Q entering by face i and leaving by face j; β_i goes from negative to positive along it. The next edge out of Q
   must enter by a face whose coordinate is negative at Q, so by ī (the other element of {1, 3}). Since β_ī is positive inside Tet,
   which PQ crosses, and negative at Q, it decreases along PQ, so β_ī(Q) < 0 < β_ī(P). The same
   argument at P for the leaving faces shows that β_j and β_j̄ also change sign. So all four signs flip along every edge (each β is
   affine along an edge).
4. Hence, up to relabelling 2 ↔ 4 (which leaves D₁ and D₂ unchanged as sets of faces), B alternates between
   G = {β₁, β₂ < 0 < β₃, β₄} and G′ = {β₃, β₄ < 0 < β₁, β₂}; in particular n is even. Edges G → G′ enter by face 1 and leave by
   face 4; edges G′ → G enter by face 3 and leave by face 2.
5. Put ρ = β₂/β₁, positive on G ∪ G′. On an edge P → Q from G to G′, entering by β₁ = 0 means β₂ vanishes before β₁, i.e.
   |p₂|/(|p₂| + q₂) ≤ |p₁|/(|p₁| + q₁), which is ρ(P) ≤ ρ(Q). On an edge Q → P′ from G′ to G, leaving by β₂ = 0 means
   q₂/(q₂ + |p₂′|) ≤ q₁/(q₁ + |p₁′|), which is ρ(Q) ≤ ρ(P′). Equality would put a point of B on the edge v₃v₄ of A, which is excluded.
6. So ρ strictly increases all the way round the closed walk B: a contradiction. ∎

The argument never uses that B is simple. For odd n the bound already follows from step 4.

*Lower bound* (batch 62, item 2b, CONFIRMED WITH FIXES; batch 63, fix 2). For odd n = 2k + 1 take B the star polygon {n/k} in a
plane, slightly perturbed off the plane so that it is embedded. Let A cross the plane four times, in the cyclic order near the centre,
outside, near the centre, outside, with the two outside crossings on opposite sides. The two central crossings, made by opposite edges
of A, have the same direction and winding number k, and the outside ones have winding number 0. This gives 2k = n − 1. For even
n = 2k, let B zigzag across a line, with k down-crossings in (0, 1), k − 1 up-crossings in (−1, 0) and one up-crossing beyond 1, again
perturbed slightly off the plane. Let A cross the plane at (0, δ), (1, 0), (0, −δ), (−1, 0), in this cyclic order, with δ small. The
winding numbers are −(k − 1), 1, −(k − 1), 0, and the alternating signs give 2k − 1.
Explicit rational examples with |lk| = n − 1 for n = 3, …, 10 (built by the referee): [data/quadrilateral_examples.json](data/quadrilateral_examples.json),
rechecked by [code/check_examples.py](code/check_examples.py) ([logs/check_examples.log](logs/check_examples.log)).

*Checks* (batch 62). The theorem is equivalent to the acyclicity, on every point set, of the digraph of segments with
I(e, D₁) = I(e, D₂) = 1; this was tested exactly on 160 quadrilaterals of four kinds (random, flat, nearly collinear, skew) against
250–500 integer points: no cycle, and the best closed walk of length k was exactly k − 1 for k = 3, …, 10. 1848 hill climbs and exact
adversarial climbs from the n − 1 examples never reached n. At the sign-pattern level (the encoder of Addendum 41, `sat/twopoly_sat.py`
there), (4,7) at K = 7 and (4,8) at K = 8 are UNSAT and K = 6, 7 respectively SAT: the UNSAT sides by two solvers each, without proof
files; the SAT sides by one solver, with the models re-evaluated (these re-run, with a different encoder, the quadrilateral values of
Addendum 25, §5).

## 3. A pentagon and an n-gon: the bound n is attained, and the conjecture of Addendum 25 fails

Theorem 26.4(b) of Addendum 26 ([n4-pentagon-chain/](../n4-pentagon-chain/README.md)) gives |lk| ≤ n for a pentagon and an n-gon,
on S³ and in ℝ³; Addendum 26, §5, records real attainment only at n = 4 on S³, with no ℝ³ example.

**Proposition 42.3.** The pentagon A with vertices (exact rationals)
(−0.56, 0.33, 0.37), (−0.15, −0.54, 0.23), (−0.55, 0.33, −1), (−0.06, −0.06, −0.16), (−0.69, −0.33, 0.43)
and suitable simple n-gons B_n disjoint from it have |lk(A, B_n)| = 6, 6, 8, 9, 10, 11, 12, 13 for n = 6, …, 13. Hence the maximal
linking number of a pentagon and an n-gon in ℝ³ is exactly n for 8 ≤ n ≤ 13.

*Proof.* The polygons are in [data/pentagon_family.json](data/pentagon_family.json) (batch 61's original (5,9) pair, with
the same pentagon and a different 9-gon, is in [data/pentagon_9gon.json](data/pentagon_9gon.json)). Their linking numbers were computed exactly in rational arithmetic, by crossing
counts in several projections (over- and under-sums agree), by an exact signed count against a fan of triangles spanning A, and by
the Gauss integral as a floating-point check (batch 62, item 1, CONFIRMED; batch 61 for the (5,9) pair); B_n is simple and disjoint
from A (checked exactly). The upper bound n is Theorem 26.4(b). ∎

How the polygons were found: batch 61's referee found the (5,9) pair by hill climbing; for every n (including a new 9-gon) this pentagon was fixed
and closed walks of each length were maximised over 160 rational sample points by max-plus matrix powers, the best walk of each length
being reconstructed and checked exactly (P560). The values at n = 6, 7 are only the best found *(note, 2026-12-19: at n = 6 the value 6 equals the upper bound n, so it is exact too)*; the values for n ≥ 8 are exact by the
upper bound. A has its five vertices in convex position (a triangular bipyramid with equator v₁v₂v₃ and apexes v₄, v₅), and its only
edge that is not on the hull is the interior diagonal v₄v₅ (by Lemma 42.2(b), linking more than n times would need such a chord;
for a pentagon |lk| ≤ n anyway, by Theorem 26.4(b)).

**Corollary 42.4 (the Addendum 25 conjecture is false for real polygons).** Addendum 25, §5, conjectured that the maximal linking
number of an n-gon and an m-gon is ⌊n/2⌋⌊m/2⌋ − [m and n both even]; Addendum 26, §5, showed that it fails for sign maps and asked for
it to be read for real polygons only. It fails for real polygons too: a pentagon and a 9-gon link 9 > 8 times (11 > 10 at m = 11, 13 > 12
at m = 13).

*Not claimed.* Whether a pentagon and an n-gon can link n times for every n ≥ 8; whether odd polygons with m ≥ 7 sides can link more
than ⌊m/2⌋/2 per edge of the other polygon *(answered in ℝ³, negatively, by Theorem 43.1 of the forty-third addendum)*; any exact maximum beyond the cases stated.

## 4. Link types

The extremal links are not the torus links T(2, 2|lk|). Their one-variable Alexander polynomials, computed exactly from the polygons
(Wirtinger presentation, Fox calculus, Bareiss determinant; projection-independent in two projections; validated on T(2, 2k), whose
polynomial 1 − t + t² − … − t^{2k−1} it reproduces) differ from those of T(2, 2|lk|) in both orientations for every quadrilateral
example with n ≥ 4 and every pentagon example with n ≥ 8 ([logs/check_examples.log](logs/check_examples.log)). The quadrilateral and
triangle example at n = 3 has the Alexander polynomial of T(2,4) (antiparallel orientation). This answers a referee's question raised by the literature check (§6): Ventura (2006) argues that
a quadrilateral and a pentagon cannot form T(2,8), and our (4,5) link with |lk| = 4 is a different link. We did not identify the link types
(SnapPy was not available).

## 5. The heptagon bound, splitting, and a correction to Addendum 41

Addendum 41 (summary item 3 and §4) lists (B) as known when one polygon has at most 4 edges, at (5,5), and at (5,6), (6,6), (5,7) by SAT. In fact our own
earlier addenda already give (B) against every partner for polygons with 5, 6 and 8 edges: |lk| ≤ n for a pentagon
(Theorem 26.4(b)), ≤ ⌊3n/2⌋ for a hexagon (Theorem 25.6), ≤ 2n for an octagon (Theorem 26.4(a)), on S³. So (B) is known whenever one
polygon has 3, 4, 5, 6 or 8 edges (Theorems 25.6 and 26.4 are computer-assisted); Theorem 42.5 and Corollary 42.6 below add 7, 10 and 12. The SAT values of Addendum 41 at (5,6), (6,6), (5,7)
follow from these theorems. Two further sign-pattern values were checked here with the Addendum 41 encoder, both UNSAT with DRAT proofs
verified by drat-trim: (5,6) at K = 7 and (6,6) at K = 9 ([logs/](logs/); the CNFs are regenerated byte for byte by
`sat/dump.py` of Addendum 41, [logs/cnf_regeneration.log](logs/cnf_regeneration.log)); these agree with the published sign-map values (Addendum 26,
§5: pentagon cyclic maximum 6 at m = 6; Theorem 25.7: hexagon ≤ 8 at m = 6) and give an independent check by a different encoder.

**Theorem 42.5 (heptagon; computer-assisted).** Let A be a geodesic heptagon and B a geodesic m-gon on S³ with A ∩ B = ∅ (in
particular, disjoint polygons in ℝ³). Then |lk(A, B)| ≤ ⌊3m/2⌋. On S³ the bound is attained for m = 4, 6, 8.

*Proof.* After a small move keeping the polygons disjoint, assume general position. By Proposition 25.5 (valid for every n, Addendum 26
§4), the cyclic gain S of the columns B₁ → … → B_m → B₁, computed with the column points +B_q, equals lk(A, −B). These m columns form a
closed span-1 window of the heptagon. Summing the leaf condition of the Addendum 38 certificate (cases pp and pm, with Lemma S) round
the closed chain telescopes to 2S ≤ 3m; equivalently r·S ≤ L(rm) ≤ (3rm + 5)/2 for every r (Theorem 38.1). A reflection negates
both χ and lk, and −B ranges over all m-gons. ∎

The proof rests on the computer-checked certificate of Addendum 38. Sharpness: the planar S³ heptagon witnesses of the repository,
recomputed exactly, attain ⌊3m/2⌋ at m = 4, 6, 8. In ℝ³, annealing for m = 3, …, 10 found nothing above ⌊3m/2⌋ − 1.

**Corollary 42.6 (splitting).** Cut a polygon A = A₀A₁…A_{L−1} along chords from A₀; after moving B slightly (keeping it disjoint
from A) so that it misses the chords and is in general position, the fan of A from A₀ is the sum of the fans of the pieces (the 2-chain
identity: the interior chords cancel), so lk(A, B) is the sum of the pieces' linking numbers with B. Combining the bounds, all on S³,
for a triangle ⌊m/2⌋ (Theorem 25.4), a quadrilateral and a pentagon m (Theorem 26.4; for the quadrilateral also Corollary 41.5), a hexagon ⌊3m/2⌋ (Theorem 25.6), a heptagon
⌊3m/2⌋ (Theorem 42.5) and an octagon 2m (Theorem 26.4), **the two-polygon bound (B), |lk(c, −c′)| ≤ LL′/4, holds whenever L or L′ is
in {3, 4, 5, 6, 7, 8, 10, 12}** (L = 10: a pentagon and a heptagon give m + ⌊3m/2⌋ ≤ 10m/4; L = 12: two
heptagons give 2⌊3m/2⌋ ≤ 3m). The cases L ∈ {3, 4, 5, 6, 8} were already implied by Addenda 25–26; L = 7, 10, 12 are new. The smallest open pair is
(9, 9). *(Note, 2026-12-19: this refers to (B) on S³. For polygons in ℝ³, i.e. c and −c′ in one open hemisphere, every pair, (9,9)
included, is settled by Theorem 43.1 of the forty-third addendum ([n4-stick-link-quarter/](../n4-stick-link-quarter/README.md)),
|lk| ≤ ½·min(⌊L/2⌋n, L⌊n/2⌋); in particular two 9-gons in ℝ³ link at most 18 times.)* Splitting either polygon in every way and combining all published bounds (including Theorem 25.7 for small m and the SAT values)
gives no further pair (checked for L, m ≤ 40 by the batch-64 referee).

## 6. Literature (P565, as far as we could check)

- Hsu, *On Relating Linking Number and Stick Number*, CSUSB NSF-REU report (2014), https://reuatcsusb.github.io/papers/2014/Hsu14.pdf
  (unrefereed): proves |lk| < mn/2, gives an informal proof (Prop. 4.1.1, stated as a stick-number bound) that a triangle and an n-gon
  link at most ⌊n/2⌋ times, and after
  that result asks for the analogous bound for n-gons with n ≥ 4. Theorem 42.1 answers this for the quadrilateral. The triangle bound is
  also the case n = 3 of Theorem 25.4 (Addendum 25).
- We found no published proof of the quadrilateral bound, of any bound better than mn/2 in general, or of mn/4; small values are
  known only as lower bounds through stick numbers ((4,4) ≥ 3, from s(6²₁) = 8 and the triangle bound; Adams–Brennan–Greilsheimer–Woo,
  JKTR 6 (1997), and Podleśny (CSUSB REU 2001), the former seen only through citations).
- Ventura (2006, CSUSB REU, unrefereed) on stick numbers of T(2, 2k); see §4.
The search was not exhaustive (21 web queries, arXiv; several sources seen only as abstracts); details in
[referee/REPORT-litcheck-P565.md](referee/REPORT-litcheck-P565.md).

## 7. Reviews and attribution

| Review | Scope | Verdict |
|---|---|---|
| Batch 61 (cold, own code) | Fable's round-3 constructions and lemmas; exact pairs; found the (5,9) counterexample | constructions CONFIRMED; Fable's conjecture (= the Addendum 25 formula) REFUTED |
| Batch 62 (cold, own code) | Theorem 42.1 (line by line plus tests), Lemma 42.2, the pentagon family, hull claim, SAT regression | CONFIRMED / CONFIRMED WITH FIXES (fixes applied above) |
| P565 literature check | novelty | not found; Hsu's question |
| Batch 63 (write-up review) | this README, data, logs, cross-references, Hsu's report | CONFIRMED WITH FIXES (16 fixes, applied) |
| Batch 64 (cold, own code) | Theorem 42.5 (Prop. 25.5 for odd n, the certificate on 2,000 real chains, the closed-chain telescoping), Corollary 42.6 (additivity, excess arithmetic, closure to L, m ≤ 40), sharpness, novelty | CONFIRMED / CONFIRMED WITH FIXES (6 minor fixes, applied) |

Theorem 42.1 and Lemma 42.2: proposed by Claude Fable 5.2 (round 4, unreviewed reply), checked line by line by the batch-62 referee, whose
fixes (the sign convention in step 1, the orientation choice, degenerate position in (b), the perturbation of the star) are applied,
as are the batch-63 fixes (among them the crossing order and perturbation in the lower-bound recipe). Theorem 42.5 and Corollary 42.6:
our own derivation from Theorem 38.1 and Proposition 25.5 (P567); the statements in §5 are the batch-64 referee's wording.
The batch-62 referee also built the quadrilateral examples. The (5,9) pair was found by the batch-61 referee; the remaining pentagon
pairs by our own max-plus search (P560).

## 8. Files

| Path | Content |
|---|---|
| `data/quadrilateral_examples.json` | quadrilateral and n-gon with \|lk\| = n − 1, n = 3..10 (exact rationals) |
| `data/pentagon_family.json` | the pentagon A and n-gons with \|lk\| = 6, 6, 8, …, 13 for n = 6..13 |
| `data/pentagon_9gon.json` | the (5,9) pair of batch 61 |
| `code/check_examples.py` | exact linking numbers, simplicity and disjointness, Alexander polynomials, hull edges |
| `logs/check_examples.log` | its output |
| `logs/twopoly_*_check.log` | drat-trim logs for (5,6) K = 7 and (6,6) K = 9 |
| `logs/cnf_regeneration.log` | the two CNFs regenerated from the Addendum 41 encoder, with hashes |
| `referee/` | reports of batches 61, 62, 63, 64 and the literature check; referee scripts. The scripts are the referees' working copies: `climb4.py` and `m4test.py` need the batch-62 referee's `fanint.py` (not included), `hull.py` reads `../in/pentagon_family.json` (here `../../data/`), and `lower4.py` writes `lower4_examples.json`, identical to `data/quadrilateral_examples.json` |
| `SHA256SUMS` | checksums of every file |
