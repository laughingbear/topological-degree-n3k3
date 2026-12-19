# Two polygons in ℝ³ link at most mn/4 times: the double-wedge identity, its spherical version, and what it leaves open (2026-12-19)

> **Status:** Theorems 43.1 and 43.5 and Proposition 43.7 were cold-reviewed in batch 65 (CONFIRMED; fixes applied), with the
> referee's own exact code ([referee/](referee/)). A literature check (P574) and a reading of Banchoff (1976) in full found neither the
> polygonal identity nor the bound. Write-up review: batch 66 (CONFIRMED WITH FIXES, all applied). Not peer-reviewed.

Forty-third addendum. It concerns the stick-link question behind the two-polygon bound (B) of the forty-first addendum
([n4-two-polygon-bound/](../n4-two-polygon-bound/README.md)). Found with Claude: Theorems 43.1 and 43.5, Lemmas 43.2–43.4 and 43.6, and
Proposition 43.7 were proposed by Claude Fable 5.2 (round 6) in reply to our brief and checked by an independent referee.

**In one paragraph.**
1. **Two disjoint closed polygons in ℝ³ with L and n edges link at most ½·min(⌊L/2⌋·n, L·⌊n/2⌋) ≤ Ln/4 times**
   (Theorem 43.1). In particular, every two-component stick link with m and n sticks has |lk| ≤ mn/4. The constant 1/4 cannot be
   lowered (Proposition 41.2). The literature we found has only |lk| < mn/2; Hsu (2014) states mn/4 as an open goal.
2. The proof is a short identity: **twice the linking number counts the crossings of one polygon with the "double wedges" at the
   vertices of the other** (Lemma 43.3). It is the polygonal form of the tangent-line formula of Pohl and Montesinos–Nuño (§6).
3. **On S³, the same bound holds for lk(A,B) − lk(A,−B)** (Theorem 43.5). This gives (B) for many pairs, and for all pairs in one
   open hemisphere, but **not (B) in general, and not Bihan's constant 1/8** (§4). The missing case is stated exactly in §4.

## 1. Setting

Polygons are closed and in general position. A has vertices a_1, …, a_L; B has vertices b_1, …, b_n and edges f_j = [b_j, b_{j+1}],
indices mod n. In ℝ³, ℓ_j is the line of f_j. On S³ ⊂ ℝ⁴, polygons are geodesic, with edges shorter than π, and a denotes the
antipodal map x ↦ −x, which preserves the orientation of S³. lk is the linking number. General position means:
- A misses every line (great circle) ℓ_j;
- no vertex of A lies on a vertex plane P_j (below);
- no three consecutive vertices of B are collinear (on S³: linearly dependent).

Small perturbations change none of the linking numbers involved, so general position costs nothing.

## 2. ℝ³: the double-wedge identity and the bound

**Double wedges.** Let P_j be the plane through b_{j−1}, b_j, b_{j+1}, with u = b_{j−1} − b_j and v = b_{j+1} − b_j. Let
S₁ = {b_j + su + tv : s, t ≥ 0} be the sector spanned by the two edges at b_j and S₃ = {s, t ≤ 0} its opposite sector. The
**double wedge** is W_j = S₁ ∪ S₃, oriented with P_j so that ∂S₁ comes in along the u-ray and leaves along the v-ray.

**Lemma 43.2 (rays cancel).** As locally finite (Borel–Moore) 1-chains, Σ_j ∂W_j = 2B.

*Proof.*
- Rotation by π about b_j preserves the orientation of P_j and carries S₁ to S₃. So ∂W_j consists of the whole line ℓ_{j−1},
  oriented toward b_j on both sides, and the whole line ℓ_j, oriented away from b_j on both sides.
- Parametrise ℓ_j as b_j + t(b_{j+1} − b_j). Then W_j contributes directions −, +, + on t < 0, 0 < t < 1, t > 1, and W_{j+1}
  contributes +, +, −.
- The sum is 0, 2, 0. ∎

**Lemma 43.3 (identity).** 2·lk(A,B) = Σ_j I(A, W_j), where I is the algebraic intersection number.

*Proof.*
- Let D be a compact 2-chain with ∂D = A, in general position (for instance a cone from a generic point).
- Then 2·lk(A,B) = I(D, 2B) = Σ_j I(D, ∂W_j).
- Since D is compact and W_j closed, D ∩ W_j is a compact 1-chain whose boundary is ±(∂D ∩ W_j) ± (D ∩ ∂W_j). So
  I(D, ∂W_j) = ±I(∂D, W_j), with a sign that depends only on dimensions. With the orientations above it is +, checked exactly in §5. ∎

Explicitly, edge i of A contributes c_ij = sgn det(v, u, a_{i+1} − a_i) if it crosses P_j at a point b_j + su + tv with st > 0, and 0
otherwise. Then 2·lk(A,B) = Σ_{i,j} c_ij.

**Lemma 43.4 (alternation).** |I(A, W_j)| ≤ k_j/2 ≤ ⌊L/2⌋, where k_j is the number of edges of A that cross P_j.

*Proof.* Each edge not in P_j crosses it at most once. A closed curve crosses a plane an even number of times, alternately in the two
directions, so any subset of the crossings has signed count at most k_j/2. ∎

Lemma 43.4 uses only that A is closed, not that it is simple, so Lemmas 43.3–43.4 and Theorem 43.1 also hold for closed walks.

**Theorem 43.1.** For disjoint polygons A, B in ℝ³ with L and n edges,

    |lk(A,B)| ≤ ½·min(⌊L/2⌋·n, L·⌊n/2⌋) ≤ Ln/4,

and, if A and B are in general position (§1), more sharply, |lk(A,B)| ≤ ¼·#{(i,j) : edge i of A crosses P_j}.

*Proof.* Apply Lemmas 43.3 and 43.4, then exchange A and B, using lk(A,B) = lk(B,A). ∎

**Corollary 43.1a (stick links).** A two-component stick link with m and n sticks has |lk| ≤ mn/4. The bound ½·min(⌊m/2⌋n, m⌊n/2⌋)
is attained for (3,4) (T(2,4) from a triangle and a quadrilateral: Naimi–Pavelescu, as reported by Flapan–Kozai; also the n = 3 entry
of `n4-small-polygon-linking/data/quadrilateral_examples.json`), for (4,n) with every odd n (Theorem 42.1), and for (5,n) with
n = 6, 8, …, 13 (`n4-small-polygon-linking/data/pentagon_family.json`, and the (5,9) pair `data/pentagon_9gon.json`, in which every
column is 2 and the crossing count is 36 = 4·lk). Asymptotically, 1/4 is sharp (Proposition 41.2).

**Comparison with earlier bounds.** The published bounds of Addenda 25, 26, 41 and 42 are S³ results, except Theorem 42.1 (a quadrilateral, ℝ³ only). Theorem 43.1 proves its bound in ℝ³, the one-hemisphere
case, for every L, n at once. In ℝ³ it gives:
- triangle ⌊n/2⌋;
- quadrilateral n − 1 for odd n (equal to Theorem 42.1, and attained) and n for even n (Theorem 42.1 gives n − 1);
- pentagon n (n ≥ 4);
- hexagon ⌊3n/2⌋ − 1 for odd n (new in ℝ³ for odd n ≥ 13) and 3n/2 for even n;
- heptagon ⌊3n/2⌋;
- octagon 2n − 2 for odd n (new in ℝ³ for odd n ≥ 7) and 2n for even n;
- **two 9-gons at most 18 times.**

It replaces the ℝ³ readings of Corollary 41.8 (3mn/8) and Proposition 41.9. What it does not give is the "−1 when both are even" of
conjecture R, |lk| ≤ ½·min(⌊L/2⌋n, L⌊n/2⌋) − [L and n both even], which Fable proposed in an earlier round (unpublished; for L, n both
even it coincides with the formula conjectured in Addendum 25, §5, which fails for odd sizes, Corollary 42.4). In ℝ³ the −1 is
published for L = 4 with every even n (Theorem 42.1) and for L = 6 with even n ≤ 10 (Theorem 25.7). The first open even pairs are (8,8)
and (6,12).

## 3. S³: the antisymmetrised bound

On S³ the lines ℓ_{j−1}, ℓ_j are great circles meeting at ±b_j, and P_j is the great 2-sphere through b_{j−1}, b_j, b_{j+1}. They cut
P_j into four lunes with corners ±b_j. Let S₁ be the lune containing the two edges at b_j and S₃ the opposite lune, both oriented with
P_j, and W_j = S₁ ∪ S₃.

**Lemma 43.6 (lunes).** ½·Σ_j ∂W_j = B − aB.

*Proof.*
- Let R₁ be the half of ℓ_{j−1} from −b_j to b_j that contains f_{j−1}, and R₁′ the other half, from b_j to −b_j. Let R₂ be the half
  of ℓ_j from b_j to −b_j that contains f_j, and R₂′ the other half, **oriented from −b_j to b_j** (batch-65 fix m2: with the other
  orientation the formula is wrong).
- Then ∂S₁ = R₁ + R₂ and ∂S₃ = −R₁′ − R₂′.
- Cut ℓ_j at ±b_j and ±b_{j+1} into the arcs α, f_j, β, a(f_j), in order. Vertex j contributes ½(f_j + β − a(f_j) − α) and vertex
  j + 1 contributes ½(α + f_j − β − a(f_j)). The sum is f_j − a(f_j), where a(f_j) runs from −b_j to −b_{j+1}, which is the
  orientation of aB. ∎

**Theorem 43.5.** If A and B are geodesic polygons on S³ with A ∩ (B ∪ aB) = ∅, then

    |lk(A,B) − lk(A,aB)| ≤ ½·min(⌊L/2⌋·n, L·⌊n/2⌋).

*Proof.* The proof of Lemma 43.3 goes through with Lemma 43.6 in place of Lemma 43.2. Lemma 43.4 holds verbatim, since an edge
shorter than π meets a great 2-sphere at most once. For the symmetric form, use lk(B, aA) = lk(aB, A); a preserves orientation. ∎

**Consequences for (B)** (batch 65, M1). (B) asks for |lk(c, −c′)| ≤ LL′/4 for closed geodesic polygons c, c′ on a common point
set, with shared vertices and c = c′ allowed.
- **Vertex-disjoint c, c′.** Put A = c and B = −c′. Then Theorem 43.5 gives (B), and in fact the stronger bound
  ½·min(⌊L/2⌋L′, L⌊L′/2⌋), whenever lk(c, c′) is zero or has the sign opposite to lk(c, −c′). In particular this holds whenever c and
  −c′ lie in one open hemisphere, which is the ℝ³ case of Theorem 43.1.
- **Shared vertices, and c = c′.** Theorem 43.5 does not cover these. The diagonal terms lk(c, −c) = 2·deg(c) in Proposition 41.3 are the
  degree problem itself. After separating c′ by a small push-off c′_ε, Theorem 43.5 applies, but lk(c, c′_ε) depends on the push-off.
  For the record torus polygons Γ, every push-off Γ_ε we tried has lk(Γ, Γ_ε) of the same sign as lk(Γ, −Γ), so Theorem 43.5 gives
  nothing there (our own runs, P573; not included here and not reviewed):
  - V = 7: lk(Γ,−Γ) = 6, push-offs 1 to 5;
  - V = 9: 12, push-offs 6 to 10;
  - V = 11: 20, push-offs 13 to 18;
  - V = 13: 30, push-offs 22 to 27;
  - 150 random push-offs each (P573).

  *(Update 2026-12-19: the self case c = c′ is partly handled in the forty-fourth addendum,
  [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md). Writing lk(Γ,−Γ) through the single lunes S_j^± avoids the push-off
  ambiguity, up to one term z = lk(Γ₁, Γ̃) with the alternated polygon. Together with an apex count this gives
  |lk(Γ,−Γ)| ≤ (9/32)V² + O(V), hence κ ≤ 9/64. (B), and the constant 1/8, remain open.)*
- **Antipodally symmetric A** (batch 65, M2). If L is even and a_{i+L/2} = −a_i, then aA = A, so lk(A,aB) = lk(A,B) and Theorem 43.5
  says nothing. Such A are excluded by the general position of (B), but every small perturbation of one has the same property, so the
  obstruction is real.
- On the heptagon witnesses of the repository (planar on S³), lk(A,aB) = 0, so Theorem 43.5 is sharp on S³ for L = 7 at m = 4, 6, 8
  (values 6, 9, 12).

## 4. What remains for 1/8

**Hemisphere formula.**

**Proposition 43.7** (proposed by Fable as a sketch; batch 65 checked it by hand and in 2,299 of 2,299 exact tests). Let A lie in an
open hemisphere H and work in its affine chart.
- Let B̂ be the affine n-gon through the chart images of the vertices of B, where vertices outside H are projected through their
  antipodes.
- Let V₊ be the vertices of B in H, and Ext the edges of B joining V₊ to its complement.
- Let X_j = I(A, W_j(B̂)), with the orientations of Lemma 43.3.
- Let w_e be the linking number of A with the full line of the chart edge e, oriented from b̂_j to b̂_{j+1}.

Then

    lk(A,B) = ½·Σ_{j∈V₊} X_j − ½·Σ_{e∈Ext} w_e   (general position as below).

*Proof* (batch 65). In general position (no vertex of B on ∂H, no three consecutive vertices of B̂ collinear, A missing every chart
line used): a disc for A lies in H, and arcs of B in −H do not meet it. In the chart, an interior run of B ∩ H is part of B̂, and the
wedges at its interior vertices give 2f on each of its edges, as in Lemma 43.2. At a run end b_j (j ∈ V₊), ½∂W_j(B̂) restricted to the
line of the Ext edge e equals the actual ray of B ∩ H on that line plus ½ times the whole line, oriented from b̂_j to b̂_{j+1}.
Summing, and intersecting with the disc of A, gives the formula. ∎

So (B) for such A is the ℝ³ statement (\*): this expression is at most Ln/4 in absolute value, for every affine n-gon and every subset
V₊. Every pair (B̂, V₊) is realisable, by lifting vertex j to ±(1, b̂_j). (\*) with the bound ½n⌊L/2⌋ is the A-side half of conjecture R (§2),
without its −1, for A in a hemisphere. It agrees with (B) when L is even.

**Termwise bounds cannot prove (\*).** They give ½⌊L/2⌋(|V₊| + |Ext|) ≤ ¾·n⌊L/2⌋, which is the 3/8 of Corollary 41.8 again. A
near-planar pentagram A and a "Z-arc" B̂ = (far, near, near, far) give lk = 4 with every local term maximal (batch 65,
`referee/scripts/t6_zarc.py`). Fable's remark that such Z-arcs cannot be chained round a planar pentagram is unchecked.

**The exact form of the gap** (batch 65, M2). Since max(|x|, |y|) = ½(|x + y| + |x − y|), (B) for both pairs (A, B) and (A, aB) is
equivalent to

    |lk(A, B + aB)| + |lk(A, B − aB)| ≤ Ln/2.

- Theorem 43.5 bounds the second term by ½n⌊L/2⌋ ≤ Ln/4.
- The lune chains of Lemma 43.6 cannot reach B + aB. Any 2-chain in P_j bounded by ℓ_{j−1} and ℓ_j has boundary coefficients on the
  four arcs of ℓ_j with coef(f) + coef(a(f)) = coef(α) + coef(β), and B + aB has 1 + 1 ≠ 0 + 0.
- B + aB is the lift of a polygon in ℝP³. A separate bound |lk(A, B + aB)| ≤ Ln/4 is not the route: for symmetric A that term is
  2·lk(A,B). A proof has to trade the two terms against each other.

**So (B) in general, and Bihan's constant 1/8, remain open. The smallest open pair of (B) on S³ is still (9,9)** (Corollary 42.6). In
ℝ³, (9,9) is now settled (≤ 18 < 81/4).

## 5. Checks

`code/check_identities.py` uses exact integers and Fractions; its output is in [logs/check_identities.log](logs/check_identities.log).
lk is computed independently as the signed intersection of B with the fan of A. In ℝ³ the fan is the triangles A₀A_iA_{i+1}. On S³
the triangles are spherical: an arc meets one iff the five Cramer coefficients of the 4 × 5 kernel have the right signs. lk is checked
to be symmetric.
- **T1 (ℝ³):** 2,994 random integer pairs, L, n ∈ [3,9], 1,224 of them with lk ≠ 0. 2·lk = Σc_ij held in every case, with global
  sign +1. There were no violations of Theorem 43.1 or of its sharper form.
- **T2 (S³):** 1,499 random pairs, 667 of them with lk(A,B) − lk(A,aB) ≠ 0, and 93 with lk(A,B) and lk(A,aB) of the same strict sign.
  ½Σ = lk(A,B) − lk(A,aB) held in every case. There were no violations of Theorem 43.5.
- **T3:** the (5,9) pair of Addendum 42 has lk 9, Σc_ij = 18, 36 crossings, and column maximum 2; the pentagon family (n = 6, 8, …, 13)
  attains the bound n with every column 2 and crossings = 4·lk.

The batch-65 referee's own code (`referee/scripts/`, from the definitions) found:
- 3,022 ℝ³ pairs and 2,895 S³ pairs, with 0 mismatches;
- 1,371 closed walks;
- the Addendum-42 examples in ℝ³;
- the repository's heptagon witnesses on S³;
- 2,299 tests of Proposition 43.7, against 597 failures for the variant with the opposite sign;
- annealing searches with no violations (a weak search).

## 6. Literature (P574, and Banchoff 1976 read in full)

- **Smooth identity: known.** Montesinos Amilibia and Nuño Ballesteros, *The self-linking number of a closed curve in ℝⁿ*, arXiv
  math/9906015, Prop. 2.7: for a nowhere-zero vector field μ along α, 2·lk(α,β) = Σ sgn(λ_i)·ε_i over the points α(t_i) + λ_iμ(t_i)
  at which β meets the ruled surface α + λμ (ε_i the local intersection sign). With μ = α′, 2·lk is the signed number of tangent lines
  of α that meet β, forward and backward half-lines counting with opposite signs. The same mechanism is in Pohl, *The self-linking
  number of a closed space curve*, J. Math. Mech. 17 (1968) 975–985. Lemma 43.3 is the polygonal form of that formula. For a polygon the
  tangent rays along an edge stay on the edge's line, and at the vertex b_j the forward and backward tangent rays sweep the two sectors
  of P_j complementary to W_j (spanned by −u, v and by u, −v). Since A meets each plane P_j with algebraic intersection 0, the signed
  count of A against those sectors is −Σ_j I(A, W_j), which gives the double-wedge form.
- **Banchoff**, *Self linking numbers of space polygons*, Indiana Univ. Math. J. 25 (1976) 1171–1188, read in full.
  - His Theorem 3 writes lk(X, Y) of two polygons as Σ c_ij + Σ w_ij, where c_ij is a sign attached to the pair of edges X_iX_{i+1},
    Y_jY_{j+1} and w_ij is the winding number of the quadrilateral X_{i−1}Y_{j−1}X_{i+1}Y_{j+1} about the line X_iY_j; the terms are
    indexed by pairs of edges and vertices of both polygons, not by the vertex planes of one polygon.
  - His §4 expresses the *self*-linking of one polygon as the algebraic number of forward or backward cross-tangents (or cross-normals,
    cross-binormals), citing Pohl's Theorems 7–8. This is the closest statement we found: a one-polygon analogue of Lemma 43.3.
  - Neither the two-polygon double-wedge identity nor any bound on lk in terms of the numbers of edges appears.
- **Bound: not found.**
  - Hsu, *On Relating Linking Number and Stick Number*, CSUSB NSF-REU report (2014), https://reuatcsusb.github.io/papers/2014/Hsu14.pdf
    (unrefereed), proves |lk| < mn/2 and states mn/4 as the next goal.
  - The crossing-count bound mn/2 is folklore (e.g. Burkholder–Harrell–Leake, Rose-Hulman REU 2021).
  - Bounds for thick or lattice links (Diao–Ernst–Janse van Rensburg, JKTR 11 (2002)) concern a different model.
  - Stick-number lower bounds via superbridge index cannot see lk (P571).
- **Background:** Călugăreanu (1959); White (1969); Fuller (1971); Jin, JKTR 6 (1997) (torus-link constructions with lk ≈ mn/4);
  Huh–No–Oh (arXiv 1411.1850), whose T(2,6) from two quadrilaterals gives lk = 3 ≤ 4.

The searches (P571, P574) were not exhaustive. MathSciNet and zbMATH were not searched.

## 7. Reviews and attribution

| Review | Scope | Verdict |
|---|---|---|
| Batch 65 (cold, own code) | Lemmas 43.2–43.4, 43.6; Theorems 43.1, 43.5; Proposition 43.7; the consequences for (B); the comparison table | CONFIRMED / CONFIRMED WITH FIXES (m1: table scope; m2: orientation of R₂′; m3: (\*) is R, not (B), for odd L; m4: the both-even −1 partly published; M1, M2: scope of the consequences; all applied) |
| P574 literature check, and Banchoff 1976 | novelty | the smooth identity is known (Pohl; Montesinos–Nuño); the polygonal identity and the bound were not found |
| Batch 66 (write-up review) | this README, code, logs, cross-references, referee scripts | CONFIRMED WITH FIXES (16 fixes, applied) |

Lemmas 43.2–43.4 and 43.6, Theorems 43.1 and 43.5 and Proposition 43.7 were proposed by Claude Fable 5.2 (round 6) and checked line by
line by the batch-65 referee. The referee also upgraded Proposition 43.7 from a sketch, supplied the gap formulation of §4 (M2) and the
Z-arc example, and found the scope limits M1 and M2. The push-off data are ours (P573). The reports use Fable's names: Lemma 1 =
Lemma 43.2, Lemma 2 = Lemma 43.4, Theorem A = Theorem 43.1 (with the identity, Lemma 43.3), Lemma 1′ = Lemma 43.6, Theorem B =
Theorem 43.5, the hemisphere formula = Proposition 43.7.

## 8. Files

| Path | Content |
|---|---|
| `code/check_identities.py` | exact checks T1–T3 (§5); run `python3 -I check_identities.py ../../n4-small-polygon-linking/data` |
| `logs/check_identities.log` | its output |
| `referee/REPORT-batch65.md` | the cold review |
| `referee/REPORT-litcheck-P574.md` | the literature check (written before Banchoff 1976 was read; see §6 for that reading; its item 2 names the wrong sectors, see §6) |
| `referee/REPORT-batch66-writeup.md` | the write-up review |
| `referee/scripts/` | the referee's working code and logs (`geom.py` primitives; `t1_*` ℝ³ identities and walks; `t2_S3.py`; `t3_hept.py` heptagon witnesses, which read the repository's `n4-linking-bounds/referee/c6_break_n7_planar.json`; `t5_hemi.py` Proposition 43.7; `t6_zarc.py`; `anneal.py`). The referee's working paths are kept: run them from `referee/scripts/` with `python3` (not `-I`; they import `geom.py`); `t1b_examples.py` and `t3_hept.py` read the repository from `/home/claude/review65/repo/`, and `t1b_examples.py` stops with an error at its last part (the pentagon family), after printing the results quoted in the report |
| `SHA256SUMS` | checksums of every file |
