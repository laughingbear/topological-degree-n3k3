# Batch 63: write-up cold review of Addendum 42 (`n4-small-polygon-linking/`)

Referee: independent, cold. Draft not modified; all runs on a copy (`/tmp/rev/copy`). My own code: `/tmp/rev/mine/`
(`indep.py`: float Gauss integral (segment-pair solid angles) and an exact rational fan-of-triangles count from two
off-polygon apexes; `hull2.py`: exact hull of the pentagon; `acyc.py`: exact acyclicity test of Theorem 42.1;
`solve*.py`: SAT re-runs with the Addendum 41 encoder). All jobs nice -n 19, each under 20 min.

**Overall: no statement found that makes a mathematical claim false. Publishable after the fixes below; none is major.**
Fixes 1 and 2 are medium (fix 1: attribution and completeness; fix 2: the lower-bound recipe as written is incomplete).
The rest are minor wording, data-description and file-path fixes.

## Verdicts per section

| Section | Verdict |
|---|---|
| Title, one-paragraph summary | CONFIRMED WITH FIXES (1, 12) |
| §1 Setting | CONFIRMED |
| §2 Lemma 42.2 and consequences (a), (b) | CONFIRMED (optional fix 16) |
| §2 Theorem 42.1, upper bound (steps 1–6) | CONFIRMED WITH FIXES (4, 5: wording only; the proof is correct) |
| §2 Lower-bound recipe | CONFIRMED WITH FIXES (2) |
| §2 Examples and Checks | CONFIRMED WITH FIXES (14) |
| §3 Prop. 42.3, Cor. 42.4 | CONFIRMED WITH FIXES (3, 6) |
| §4 Link types | CONFIRMED WITH FIXES (8, 11) |
| §5 Correction to Addendum 41 | CONFIRMED WITH FIXES (7) |
| §6 Literature | CONFIRMED WITH FIXES (9) |
| §7 Reviews and attribution | CONFIRMED WITH FIXES (13, 15) |
| §8 Files, referee scripts | CONFIRMED WITH FIXES (10, 11) |

## 1. Mathematics

**Lemma 42.2.** Correct. A segment in general position meets ∂K at most twice. With outward orientation, entering counts −1
and leaving +1, so I ∈ {−1, 0, 1}.
(a) The faces are correct: β₄ = 0 is [v₁v₂v₃] and β₂ = 0 is [v₁v₃v₄] (D₁); β₁ = 0 and β₃ = 0 are D₂. ∂D₁ = ∂D₂ = A, and D₁ − D₂ is
a closed chain covering each face once, so it is ±∂Tet. With D₁ outward, D₂ is inward.
(b) Correct. An edge on ∂conv(A) lies in one face (supporting-plane argument). An edge not on the boundary has its relative
interior in int conv(A), so "interior chord" is the right dichotomy. The lemma is stated for whole faces, but (b) uses pieces of
faces; the same proof covers any outward-oriented 2-chain supported on ∂K (optional fix 16).

**Theorem 42.1, upper bound.** I re-derived every step.
- Step 1. lk = Σ I(e, D₁) = Σ I(e, D₂) = n with each |I| ≤ 1 forces I = 1 on every edge. I(e, D₁) − I(e, D₂) = I(e, ∂Tet) =
  χ(start) − χ(end) under the lemma's convention; the README's "±" is fine.
- Step 2. With D₁ outward and D₂ inward, I(e, D₁) = 1 means leaving through face 2 or 4 and not entering through D₁. I(e, D₂) = 1
  means entering through face 1 or 3. Correct.
- Step 3. Correct. On P → Q, β_i rises from negative to positive, and β_j falls from positive to negative. At Q the next edge
  enters by a face that is negative at Q, so by ī. The README does not say why β_ī(P) > 0. The reason is that β_ī is positive
  inside Tet, which PQ crosses, and negative at Q, so it decreases along PQ (fix 4). The same holds for j̄ at P.
- Step 4. Correct. The negative set at a vertex is {one of 1, 3} ∪ {one of 2, 4}, and it is complemented along every edge. Swapping
  labels 2 ↔ 4 reverses A and keeps D₁ and D₂ as sets of faces. The faces for G → G′ (1, 4) and for G′ → G (3, 2) are correct.
- Step 5. Correct. Write a = |p₂|, b = q₂, c = |p₁|, d = q₁. Then a/(a+b) < c/(c+d) ⟺ ad < bc ⟺ a/c < b/d, i.e. ρ(P) < ρ(Q). The
  G′ → G case reduces the same way to ρ(Q) < ρ(P′). Equality puts the entry or exit point on {β₁ = β₂ = 0} ∩ Tet, the edge v₃v₄. In
  either labelling that is an edge of A (after the swap it is the original v₃v₂). So the inequalities are strict.
- Step 6. Correct. Also correct: "never uses that B is simple" (only single edges and consecutive pairs are used), and "for odd n
  the bound follows from step 4".
- Fix 5: the proof assumes "lk = n" without saying "reversing B if necessary". Together with "D₁ outward" (a choice of A's
  orientation) this is a WLOG and should be said.

My own exact test (`acyc.py`) agrees. 35 integer configurations (random, nearly flat and skew quadrilaterals, 70 random points
each) gave no cycle in the digraph {I(e, D₁) = +1}. The best closed walk of length k was exactly k − 1 for k = 3, …, 8.

**Lower-bound recipe.** I re-derived it with rightward-ray winding numbers. The windings are as follows.
- Odd n: k at points near the centre and 0 outside.
- Even n: −(k − 1) at (0, ±δ) (δ small, so the k down-crossings and the up-crossing beyond 1 are to the right), +1 at (1, 0) (only
  the far up-crossing is to the right), and 0 at (−1, 0).

Then lk = Σ ± w over A's four crossings, and the crossing directions alternate around A. So the two "large" crossings must be
**non-consecutive edges of A**. Odd case: centre, outside, centre, outside. Even case: the cyclic order (0, δ), (1, 0), (0, −δ),
(−1, 0). The README does not state this order. With the order (0, δ), (0, −δ), (1, 0), (−1, 0) the recipe gives |lk| = 1, not
2k − 1. Also the even-case B (a planar zigzag) needs the same small out-of-plane perturbation as the odd case: batch 62's E3 says
so, and `lower4.py` does it. Fix 2. With these two additions the recipe is a proof. `referee/scripts/lower4.py` (run on the copy)
reproduces `data/quadrilateral_examples.json` exactly, with the predicted windings [k,0,k,0] and [−(k−1),1,−(k−1),0].

## 2. Data

- `python3 -I code/check_examples.py` from the copy: output **identical** to `logs/check_examples.log` (diff empty), "ALL CHECKS
  PASSED", 39 s. `SHA256SUMS` verifies.
- My independent checks (`indep.py`) on all 16 pairs plus the batch-61 pair: the float Gauss integral (±1e-6) and the exact fan
  count from two different apexes both equal the claimed lk for every pair. For example, quadrilateral vs 10-gon gives 9.000000 /
  [9, 9], and pentagon vs 13-gon gives 13.000000 / [13, 13].
- Pentagon hull (`hull2.py`, exact): 6 faces (1,2,4), (1,2,5), (1,3,4), (1,3,5), (2,3,4), (2,3,5). This is a bipyramid with equator
  v₁v₂v₃ and apexes v₄, v₅, and the segment v₄v₅ pierces the interior of the triangle v₁v₂v₃. The README's coordinates equal the data
  file.
- **The 9-gon in `pentagon_family.json` is not the batch-61 9-gon** in `pentagon_9gon.json` (same pentagon, different B, both lk = 9).
  The README says "(the (5,9) pair also in pentagon_9gon.json)" and "for the other n the 9-gon's pentagon was fixed" (fix 3).
- `check_examples.py` does not read `pentagon_9gon.json`, although its docstring says "every pair in ../data/*.json". With the
  script's own functions, that pair is simple, disjoint, and lk = 9 in three projections (fix 11).
- The T(2, 2k) validation claimed in §4 holds: the script's `torus2` + `alexander` give exactly −1 + t − … + t^{2k−1} (normalised) in
  the parallel orientation for k = 1, …, 13, and k(t − 1) in the other. But the script never prints or asserts this (fix 11).
  The n = 3 example matches T(2, 4) in the antiparallel orientation (2(t − 1)).

## 3. Cross-references

- **Addendum 25.** Theorem 25.4 (planar n-gon, ⌊m/2⌋⌊n/2⌋; n = 3 gives the triangle bound): correct as cited. Theorem 25.6
  (hexagon, ⌊3m/2⌋, every geodesic hexagon on S³, computer-assisted): correct. Theorem 25.7: hexagon ≤ 8 at m = 6, correct. The §5
  conjecture formula: correct. The quadrilateral values m − 1 (m = 3..10) are **not in Theorem 25.7**. They are in the paragraph
  after it, from the reviewer's encoder only. That paragraph also says that planar quadrilaterals (on S³, `c6_break_n4_planar.json`:
  4-vectors, A on x₄ = 0) attain m − 1 for m = 3..8, "so they are the exact maxima there". Since every real pair gives a GP sign map,
  this **already implied |lk| ≤ n − 1 for a quadrilateral and n ≤ 10, on S³ (computer-assisted, one encoder)**, and S³ attainment
  for n ≤ 8. The draft only says "agrees with" (fix 1). Theorem 42.1 is still new as a proof for all n and as an ℝ³ attainment
  for all n.
- **Addendum 26.** Theorem 26.4(a) (octagon ≤ 2m) and (b) (pentagon ≤ m) are stated for disjoint geodesic polygons on S³,
  including ℝ³. The quadrilateral bound ≤ m is in its proof (the n = 4 remark). §5: the formula fails for sign maps (the pentagon
  cyclic maximum is 9, 11 at m = 9, 11), "must be read for real polygons only", the pentagon cyclic maximum is 6 at m = 6, and real
  attainment of (b) is known only at m = 4 on S³, with no ℝ³ example. All are cited correctly.
- **Prop. 42.3 "exactly n".** Justified: Theorem 26.4(b) covers polygons in ℝ³ ("in particular: disjoint polygons in R³"), and the
  examples give ≥ n for 8 ≤ n ≤ 13.
- **Addendum 41 / the §5 correction.** (B) is |lk(c, −c′)| ≤ LL′/4 for closed geodesic polygons c, c′ on one point set in general
  position, with shared vertices and c = c′ allowed. −c′ is again a geodesic L′-gon, disjoint from c (Addendum 41, §1). Shared
  vertices are separated by a small move that keeps c and −c′ disjoint (Addendum 41 §4; Theorem 26.4's own last step).
  - So Theorem 26.4(a), (b) and Theorem 25.6, with A = c and B = c′ (or A = −c′, B = c by symmetry of lk), give |lk(c, −c′)| ≤ 2L′,
    L′ and ⌊3L′/2⌋ against every partner. These are ≤ LL′/4 for L = 8, 5, 6.
  - Triangles are covered by Theorem 25.4 or Lemma 41.4, and quadrilaterals by Corollary 41.5 or the n = 4 remark of 26.4.
  - **The correction is accurate**: (B) is known whenever one polygon has 3, 4, 5, 6 or 8 edges, on S³.
  - The Addendum 41 SAT values (5,6) ≤ 7, (6,6) ≤ 9, (5,7) ≤ 8 indeed follow, even strengthened: 6, 8 (Theorem 25.7) and 7.
- Two location errors (fix 7):
  - Addendum 41's list of known cases is in its summary item 3 and §4 (Cor. 41.5, Thm 41.6), not in "§3", which defines (B).
  - "the first open cases are 7 edges and 9 or more" should say that both polygons must have 7 or ≥ 9 edges.
- The encoder `sat/twopoly_sat.py` and `sat/dump.py` in the clone have the sha256 prefixes stated in `logs/cnf_regeneration.log`.

## 4. SAT logs

- CNFs regenerated with python-sat 1.9.dev27 and the clone's `dump.py`:
  - `twopoly_5_6_K7.cnf`: 1406 vars, 223656 clauses, sha256 1051171a…edda53.
  - `twopoly_6_6_K9.cnf`: 2002 vars, 414504 clauses, sha256 34f554a0…ef869d2.
  - Both are byte-identical to the log and to the `cnf_sha256` lines of the drat-trim logs.
  - Control: `twopoly_5_6_K8` reproduces Addendum 41's published hash f5ed3738….
- Both drat-trim logs end in "s VERIFIED", and the solver exit code is 20 (UNSAT). The logs do not name the solver or its version;
  add them if known. I did not re-solve these (≈ 32 min and 2.7 h).
- My re-runs:
  - SAT sides: (5,6) K = 6 SAT (0.1 s) and (6,6) K = 8 SAT (0.3 s). So the published maxima 6 and 8 are reproduced exactly at the
    sign level, and "agree" is justified.
  - The §2 regression: (4,7) K = 6 SAT, K = 7 UNSAT (cadical153, 40 s); (4,8) K = 7 SAT, K = 8 UNSAT (cadical195, 246 s).
  - "By two solvers each" is true for the UNSAT sides only (batch 62: cadical153 + maplechrono at (4,7), cadical195 + maplechrono at
    (4,8)). The SAT sides were single runs with re-evaluated models (fix 14).

## 5. Literature

I fetched Hsu14.pdf (Jackson Hsu, 16 Sep 2014).
- Prop. 4.1.1 is "3 + 2n ≤ s(L) ≤ 3 + 2n + 1" for a triangle component and lk = n. It is equivalent to |lk(triangle, m-gon)| ≤
  ⌊m/2⌋, with an informal proof ("it is possible that this not geometrically realizable").
- Right after it: "As an open question, one can consider the same proposition but for arbitrary n-gons; for n ≥ 4, the n-gon is no
  longer planar".
- Prop. 4.3.1 is lk < mn/2. §4.3 states the goal of improving it by a factor 1/2.
- Ventura is cited there as an REU 2006 report.

The README's description is accurate. "Proves (Prop. 4.1.1, heuristic proof)" is self-contradictory wording (fix 9). "Answers this
for the quadrilateral" is fair: Theorem 42.1 plus the examples give the quadrilateral analogue of the lower bound of 4.1.1, sharp.

`REPORT-litcheck-P565.md` has no over-claims that the README adopts, with one exception. The README says "small exact values are
known only through stick numbers ((4,4) ≥ 3 …, Adams–Brennan–Greilsheimer–Woo)". (4,4) ≥ 3 is a lower bound, not an exact value.
The lit report took s(6²₁) = 8 jointly from Adams et al. and Podleśny, and did not read Adams et al. 1997 in full. The deduction
also uses the triangle bound (fix 9).

## 6. Wording, links, paths

Every relative link in the README resolves. Paths and wording are covered in fixes 3 and 6–15.

## Required fixes

1. **(Medium; attribution and completeness; §0 paragraph (1), §2.)** Replace "and agrees with the sign-pattern values m − 1
   (m ≤ 10) recorded in Addendum 25, Theorem 25.7." by:
   "Addendum 25 (§5, the remark after Theorem 25.7) had already found, by computer and with one encoder, that the sign-pattern
   maximum for a quadrilateral and an m-gon is m − 1 for m = 3, …, 10. That implies the upper bound n − 1 for n ≤ 10 (on S³). It had
   also found that the bound is attained on S³ for m ≤ 8. Theorem 42.1 proves the bound for every n by hand, and attains it in ℝ³
   for every n."
   In §2 "Checks", after the SAT sentence, add: "(these re-run, with a different encoder, the quadrilateral values of Addendum 25,
   §5)".
2. **(Medium; §2 lower-bound recipe.)** Replace the recipe by:
   "For odd n = 2k + 1 take B the star polygon {n/k} in a plane, slightly perturbed off the plane so that it is embedded. Let A cross
   the plane four times, in the cyclic order near the centre, outside, near the centre, outside, with the two outside crossings on
   opposite sides. The two central crossings, made by opposite edges of A, have the same direction and winding number k, and the
   outside ones have winding number 0. This gives 2k = n − 1. For even n = 2k, let B zigzag across a line, with k down-crossings in
   (0, 1), k − 1 up-crossings in (−1, 0) and one up-crossing beyond 1, again perturbed slightly off the plane. Let A cross the plane
   at (0, δ), (1, 0), (0, −δ), (−1, 0), in this cyclic order, with δ small. The winding numbers are −(k − 1), 1, −(k − 1), 0, and
   the alternating signs give 2k − 1."
3. **(Minor–medium; data description; §3.)**
   - Replace "(the (5,9) pair also in data/pentagon_9gon.json)" by "(batch 61's original (5,9) pair, with the same pentagon and a
     different 9-gon, is in data/pentagon_9gon.json)".
   - In "How the polygons were found", replace "for the other n the 9-gon's pentagon was fixed" by "for every n (including a new
     9-gon) this pentagon was fixed".
4. **(Minor; Theorem 42.1 step 3.)** Replace "… so by ī (the other element of {1, 3}), and β_ī(Q) < 0 < β_ī(P)." by "… so by ī (the
   other element of {1, 3}). Since β_ī is positive inside Tet, which PQ crosses, and negative at Q, it decreases along PQ, so
   β_ī(Q) < 0 < β_ī(P)."
5. **(Minor; Theorem 42.1 setup.)** Replace "Suppose lk = n." by "By (a), |lk| ≤ n. Suppose |lk| = n; reversing B if necessary,
   lk = n."
6. **(Minor; §3, last sentence of "How the polygons were found".)** Replace "as Lemma 42.2(b) requires for |lk| > n" by "(by Lemma
   42.2(b), linking more than n times would need such a chord; for a pentagon |lk| ≤ n anyway, by Theorem 26.4(b))". As written it
   suggests that these examples have |lk| > n.
7. **(Minor; §5.)**
   - Replace "Addendum 41, §3, lists (B) as known" by "Addendum 41 (summary item 3 and §4) lists (B) as known".
   - Replace "the first open cases are 7 edges and 9 or more" by "it is open only when both polygons have 7 or at least 9 edges, the
     smallest open case being (7,7)".
   - Optionally add "(Theorems 25.6 and 26.4 are computer-assisted)".
8. **(Minor; §4.)** Replace "The quadrilateral and triangle example at n = 3 is T(2,4)." by "The quadrilateral and triangle example
   at n = 3 has the Alexander polynomial of T(2,4) (antiparallel orientation)". Only the polynomial was computed, and it does not
   determine the link.
9. **(Minor; §6.)**
   - Replace "proves (Prop. 4.1.1, heuristic proof) that a triangle and an n-gon link at most ⌊n/2⌋ times" by "gives an informal
     proof (Prop. 4.1.1, stated as a stick-number bound) that a triangle and an n-gon link at most ⌊n/2⌋ times".
   - Replace "small exact values are known only through stick numbers ((4,4) ≥ 3 from s(6²₁) = 8, Adams–Brennan–Greilsheimer–Woo,
     JKTR 6 (1997))" by "small values are known only as lower bounds through stick numbers ((4,4) ≥ 3, from s(6²₁) = 8 and the
     triangle bound; Adams–Brennan–Greilsheimer–Woo, JKTR 6 (1997), and Podleśny (CSUSB REU 2001), the former seen only through
     citations)".
10. **(Minor; §8 and referee scripts.)**
    - `climb4.py` and `m4test.py` import `fanint`, which is not shipped.
    - `hull.py` reads `../in/pentagon_family.json`, which does not exist (it should be `../../data/pentagon_family.json`).
    - `lower4.py` writes `lower4_examples.json`, which is identical to `data/quadrilateral_examples.json`. I checked this; it runs as
      shipped.
    - Add to the §8 `referee/` row: "The scripts are the referees' working copies: `climb4.py` and `m4test.py` need the batch-62
      referee's `fanint.py` (not included), `hull.py` reads `../in/pentagon_family.json` (here `../../data/`), and `lower4.py` writes
      `lower4_examples.json`, identical to `data/quadrilateral_examples.json`."
    - Add `logs/cnf_regeneration.log` and `SHA256SUMS` to the table.
11. **(Minor; `code/check_examples.py`.)**
    - Either include `pentagon_9gon.json` in its cases, or change the docstring "For every pair (A, B) in ../data/*.json" to "For the
      pairs in quadrilateral_examples.json and pentagon_family.json".
    - Print the T(2, 2k) validation, or soften §4 to "checked separately".
    - If the script changes, regenerate the log and SHA256SUMS.
12. **(Minor; title.)** "the pentagon bound is sharp" → "the pentagon bound is attained for 8 ≤ n ≤ 13".
13. **(Minor; §7.)** "proved correct by the batch-62 referee" → "checked line by line by the batch-62 referee". Also list the
    even-case perturbation among the applied fixes (fix 2).
14. **(Minor; §2 Checks.)** "by two solvers each (no proof files)" → "the UNSAT sides by two solvers each, without proof files; the
    SAT sides by one solver, with the models re-evaluated".
15. **(Required housekeeping.)** Status line and §7 table: replace "Write-up review: pending" with the batch-63 verdict once the
    fixes are applied. Add the top-level repository README entry at publication.
16. **(Optional; Lemma 42.2.)** State it for "a 2-chain supported on ∂K, every piece oriented outward" so that it covers (b)
    literally. In (b), add the degenerate planar case: if A is planar, A is a convex polygon and bounds a flat disc.

## Note on the (4,8) K = 8 re-run

cadical195 (pysat): UNSAT in 246 s, matching batch 62.
