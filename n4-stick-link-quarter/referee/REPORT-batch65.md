# Batch 65 cold review: Fable round 6 (P568), Theorems A and B

Referee: independent, own code from the definitions, exact integer arithmetic (Python ints). Code: `/home/claude/review65/work/`
(`geom.py` primitives; `t1_identities.py`, `t1b_examples.py`, `t1c_walks.py`, `t2_S3.py`, `t3_hept.py`, `t5_hemi.py`, `t6_zarc.py`, `anneal.py`).
Nothing was pushed, posted or sent.

## Verdicts

| Item | Verdict |
|---|---|
| Lemma 1 (ℝ³, Σ∂W_j = 2B as locally finite chains) | CONFIRMED |
| Lemma 2 (|I(A,W_j)| ≤ ⌊L/2⌋) | CONFIRMED (simplicity of A not used; holds for closed walks) |
| Theorem A (ℝ³: |lk| ≤ ½ min(⌊L/2⌋n, L⌊n/2⌋)), refinement |lk| ≤ ¼·#crossings | CONFIRMED |
| Lemma 1′ (S³: ½Σ∂W_j = B − aB), Theorem B | CONFIRMED |
| §2 consequences: (B) when lk(A,aB) = 0 or opposite sign; open hemisphere | CONFIRMED WITH FIXES (scope: see M1) |
| §3(i) "lune chains cannot reach B alone" | CONFIRMED (as a statement about 2-chains in the P_j bounded by ℓ_{j−1}, ℓ_j); polar-circle remark UNCHECKED |
| §3(ii) hemisphere formula (*) (marked SKETCH) | CONFIRMED (by hand derivation and 2,299 exact tests; can be upgraded to PROVED) with wording fix m3 |
| §3(ii) termwise bound ¾n⌊L/2⌋ | CONFIRMED (arithmetic) |
| §3(iii) Z-arc example | CONFIRMED numerically (an explicit pentagram + Z-arc with lk = 4, every local term extremal); the "chain impossible for planar pentagram" remark is only plausible, UNCHECKED |
| §1 comparison table | CONFIRMED WITH FIXES (m1) |
| T3 (heptagon S³ witnesses) | CONFIRMED: lk(A,aB) = 0 ≥ 0 for every witness |
| "Smooth meaning" (tangent developable) and the 0.2-certificate remark | UNCHECKED (the certificate checks out by a hand count, ρ = L/4; not needed) |
| Both-even −1 | UNCHECKED (no SAT run); partly already published, see m4 |

No relaxation-only steps: Theorems A and B and the hemisphere formula are statements about real polygons proved by intersection
theory. Only Fable's proposed T4/T6 would be relaxations.

## 1. Line-by-line

**Lemma 1.** S₁ = {b_j + s u + t v : s, t ≥ 0}, S₃ = {s, t ≤ 0}. With P_j oriented by (v, u), ∂S₁ comes in along the u-ray and leaves
along the v-ray. Rotation by π about b_j preserves the orientation of P_j, so ∂S₃ is the −u-ray oriented toward b_j plus the −v-ray
oriented away. Parametrising ℓ_j as b_j + t(b_{j+1} − b_j): W_j gives direction −, +, + on t < 0, 0 < t < 1, t > 1; W_{j+1} gives +, +, −.
So the sum is 0, 2, 0. The rays cancel exactly, so Σ∂W_j = 2B holds as locally finite (Borel–Moore) chains. The sectors are convex
because consecutive vertices are not collinear (general position). Correct.

**I(D, ∂W) = ±I(∂D, W).** D is compact and W_j is a closed, locally finite 2-chain in ℝ³. D ∩ W_j is then a compact 1-chain whose
boundary is ±(∂D ∩ W_j) ± (D ∩ ∂W_j), and a compact 0-boundary has degree 0. The sign depends only on dimensions, so it is global.
Transversality: A must miss every ℓ_j (and B), and D is chosen generic (e.g. a cone from a generic point). Correct. Our tests give
2·lk = +Σ c_ij with one global sign in every case.

**Lemma 2.** An edge not contained in P_j crosses it at most once. A closed curve crosses a plane an even number of times, with
alternating directions. With k ≤ L crossings, |I(A,W_j)| ≤ k/2 ≤ ⌊L/2⌋. Closedness is used; **simplicity is not**. The identity and the
bound hold for closed walks (1,371 exact tests on walks through a repeated vertex and on doubly traversed polygons: 0 mismatches, 0
violations).

**Theorem A.** It follows. The symmetric form uses lk(A,B) = lk(B,A) in ℝ³. The refinement follows from |I(A,W_j)| ≤ k_j/2.

**Lemma 1′.** I recomputed the lune boundaries: ∂S₁ = R₁ + R₂ and ∂S₃ = −R₁′ − R₂′, provided R₂′ is oriented from −b_j to b_j. The
text says only "the other half". **Fix:** state that orientation, because the formula is wrong with the other one. The sum of the four
lunes then has zero boundary, as it must. On ℓ_j the arcs in order are α, f_j, β, a(f_j). Vertex j contributes f + β − a(f) − α,
vertex j+1 contributes α + f − β − a(f), and half the sum is f_j − a_*f_j. Here a_*f_j runs from −b_j to −b_{j+1}, which is the
orientation of aB. Correct. Edges must be shorter than π for the order of the arcs and for Lemma 2. This holds automatically, since
consecutive vertices are not antipodal. A must miss the whole great circles ℓ_j, which include ±b_j and the arcs of aB. Generically
this costs nothing once A ∩ (B ∪ aB) = ∅, because moving A slightly inside the complement of B ∪ aB changes neither linking number.

**Theorem B.** The antipodal map is orientation-preserving on S³ (degree (−1)⁴ = +1), so lk(B, aA) = lk(aB, A). The symmetric bound
½L⌊n/2⌋ is therefore legitimate. Correct.

## 2. Exact tests (own code)

- **lk itself.** In ℝ³, lk = I(cone_p(A), B). On S³, lk = I(spherical cone from p, B), where an arc meets a spherical triangle iff all
  five Cramer coefficients of the 4 × 5 kernel have one sign. Validated by the Hopf link, a float Gauss integral (29/30 agree; the one
  disagreement is a coarse-quadrature artefact: p-independence and symmetry agree there), independence of the cone point, symmetry,
  and agreement of S³ with ℝ³ through the hemisphere lift (397/397).
- **T1 (ℝ³ identity).** 3,022 random pairs with L, n ∈ [3,9] (1,193 with lk ≠ 0): 0 mismatches, sign +1 throughout. Lemma 2 held in
  every column (crossing counts even, |column| ≤ k/2 ≤ ⌊L/2⌋). There were 0 violations of Theorem A and 0 of the refinement.
- **Published extremal ℝ³ examples** (`n4-small-polygon-linking/data`). The identity holds from both sides on the (5,9) = 9 example and
  the quadrilateral examples n = 3..10. In the (5,9) example **every** X_j = 2 is extremal and the crossing count is 36 = 4·lk, so the
  refinement is tight there. The quadrilateral examples have X_j = (1, 2, …, 2, 1) or (0, 2, …, 2), the "nearly extremal" pattern Fable
  predicted.
- **T2 (S³ identity).** 2,895 random pairs in ℤ⁴: 0 mismatches between ½Σ c_ij and lk(A,B) − lk(A,aB); 0 violations of Theorem B.
  lk(A,aB) ≠ 0 in 991 of them, and lk(A,B), lk(A,aB) had the same strict sign in 239. So the uncovered case is common, not exotic.
- **Annealing** (exact objective, random starts, 0.3–0.8 M moves per case). Best values: ℝ³ (4,6) 5, (4,8) 5, (3,7) 3, (5,5) 4,
  (5,9) 8, (6,6) 8, (6,7) 8, (7,7) 9, (8,8) 9, (9,9) 12. S³: (6,6) 5, (9,9) 9. All are below the bounds, and no violation was found.
  This search is weak for larger sizes: it did not reach the known 9 at (5,9). The real evidence is the proof plus the exact identity
  tests.
- **T3.** I used the repository's planar S³ heptagon witnesses (`n4-linking-bounds/referee/c6_break_n7_planar.json`), scaled to integers
  and perturbed 3 times. Oriented so that lk(A,B) = 3, 6, 6, 9, 9, 12 (m = 3..8), they give **lk(A,aB) = 0** in every case, so
  Λ = lk(A,B). At m = 4, 6, 8, Λ = 6, 9, 12 equals Theorem B's bound ½min(3m, 7⌊m/2⌋). So Theorem B is sharp on S³ for L = 7 at even
  m, and these witnesses lie in its proved case.

## 3. Consequences, table, gap

**M1 (moderate, wording of the consequences for Bihan).** In Addendum 41, (B) is stated for polygons on a common point set: "sharing
vertices allowed, c = c′ allowed". Prop. 41.3 needs exactly that, since the diagonal terms c_iᵀMc_i = lk(c_i, −c_i) = 2·deg(c_i) are the
original degree problem. With A = c and B = −c′, Theorem B's hypothesis A ∩ aB = ∅ reads c ∩ c′ = ∅, which fails whenever c and c′ share
a vertex, in particular for c = c′. After separating c′ by a small perturbation c′_ε (which leaves lk(c, −c′) unchanged), Theorem B
applies, but lk(c, c′_ε) depends on the perturbation. Theorem B then gives (B) only if some perturbation makes lk(c, c′_ε) zero or of
opposite sign. Your own push-off data (V = 13: lk(Γ,−Γ) = 30, push-offs 22–27) show this fails for the record polygons.
**Suggested wording:** "Theorem B gives (B), indeed R, for every pair with lk(c, c′) = 0 or of opposite sign to lk(c, −c′), where c and c′
are vertex-disjoint. It says nothing about the diagonal terms c = c′, which are the degree problem itself, unless a push-off c′_ε with
lk(c, c′_ε) ≤ 0 (in the orientation where lk(c, −c) > 0) exists."

**M2 (moderate, new observation: Theorem B is vacuous on a natural class).** If A is antipodally symmetric (L even,
a_{i+L/2} = −a_i), then aA = A as an oriented curve, so lk(A,aB) = lk(aA,aB) = lk(A,B) and Λ ≡ 0. Exact check: 300/300. So for such A,
Theorem B gives nothing, and the "same-sign case" contains all of them. Equivalently: lk(A,B) = ½[lk(A, B − aB) + lk(A, B + aB)], and
lune chains only reach B − aB (the §3 invariant forbids B + aB as well: 1 + 1 ≠ 0 + 0). A clean statement of what is missing: since
max(|x|,|y|) = ½(|x+y| + |x−y|), (B) for both pairs (A,B) and (A,aB) is **equivalent** to

  |lk(A, B + aB)| + |lk(A, B − aB)| ≤ Ln/2.

Theorem B bounds the second term by ½n⌊L/2⌋ ≤ Ln/4. So a proof must trade the two terms against each other; a separate bound
|lk(A, B + aB)| ≤ Ln/4 is not the route, because for symmetric A that term is 2·lk(A,B). B + aB is the lift of a polygon in ℝP³, so the
missing piece is a projective-space statement. I report this as an idea only.

**Does Theorem B plus anything published give (B) or 1/8?** No. The published S³ bounds are size-specific (one polygon with 3–8, 10 or
12 edges). Theorem A settles (B) only when c and −c′ lie in one open hemisphere, and Prop. 41.3 needs all pairs including c = c′, which
never lie in a hemisphere together with their antipodes. **(9,9) on S³ remains open**: in ℝ³ it is now settled (≤ 18 < 20.25).

**Positive consequence worth stating plainly.** In ℝ³, Theorem A gives |lk| ≤ mn/4 for every two-component stick link (equality in the
bound form when m, n are both even), and that 1/4 is asymptotically sharp by Prop. 41.2. That is exactly the open goal stated by Hsu
(2014). It also supersedes the ℝ³ reading of Cor. 41.8/Prop. 41.9 (3mn/8, 31mn/98). Novelty: one quick web search (stick number,
linking number, mn/4) found nothing beyond Hsu; a recent arXiv paper on stick-link discriminants (arXiv 2608.01277) has no such bound.
Fable's own caveat stands: a proper literature check (tangent developables, Banchoff-type formulas, MathSciNet/zbMATH) is needed
before claiming novelty.

**m1 (minor, table).** The table compares an ℝ³ theorem with published **S³** results; say so in its caption. "Reproduces exactly"
overstates: for L = 4 and L = 8 with n even, Theorem A gives n and 2n, weaker than the published n − 1 and the same 2n respectively.
Every entry checked: triangle ⌊n/2⌋; quadrilateral n − 1 for odd n, n for even n; pentagon n for n ≥ 4; hexagon 3(n−1)/2 = ⌊3n/2⌋ − 1
for odd n, 3n/2 for even n; heptagon ⌊3n/2⌋; octagon 2n − 2 for odd n, 2n for even n; (5,9) 9. All correct as ℝ³ statements. The
claim "the hexagon −1 for all odd n" is new only in ℝ³.

**m2 (minor).** State the orientation of R₂′ in Lemma 1′ (see §1).

**m3 (minor, §3(ii) wording).** (*) with the bound ½n⌊L/2⌋ is R for A in a hemisphere, not (B). (B) has Ln/4; the two agree for even L.
Sign conventions confirmed: X_j = I(A, W_j(B̂)) in the orientation of Theorem A (so that 2·lk_ℝ³ = ΣX_j), and w_e = linking of A with the
full line of the chart edge, oriented from b̂_j to b̂_{j+1}. With these, lk_S³(A,B) = ½Σ_{V₊}X_j − ½Σ_{Ext}w_e held in 2,299 of 2,299
exact tests (the "+" variant fails in 597 of them). My derivation: for a run endpoint, ½∂W_j restricted to the Ext line equals the
actual ray of B∩H plus ½ times the whole line oriented along the chart edge, and interior edges give 2f as in Lemma 1. So the formula
can be marked PROVED. Equivalence with (*) also needs every pair (affine n-gon, subset V₊) to be realisable. It is: lift each chart
vertex to ±(1, b̂_j); the lifts are never antipodal. The termwise bound is correct: max(|V₊| + |Ext|) = 3n/2 at alternating V₊, giving
¾n⌊L/2⌋ ≤ 3Ln/8.

**Z-arc.** An explicit near-planar pentagram A with B̂ = (far, near, near, far) gives exactly lk_S³ = 4, with X₁ = X₂ = 2,
w = −2, −2 (`t6_zarc.py`). Every local term is maximal, as Fable says; the formula gives 4 as well.

**m4 (minor, both-even −1).** Fable's equality analysis is correct: every edge crosses every P_j, with positive crossings inside W_j
and negative ones outside. Already-published S³ results imply the −1 for L = 4 with every even n (M(4,n) = n − 1) and for L = 6 with
even n ≤ 10 (Thm 25.7). The first open even pair is (6,12) or (8,8). Not tested by SAT here.

## 4. Suggested write-up wording

"Theorem A (ℝ³). For disjoint polygons A, B in ℝ³ with L and n edges, 2·lk(A,B) = Σ_j I(A, W_j), where W_j is the double wedge at
the j-th vertex of B. Hence |lk| ≤ ½·min(⌊L/2⌋n, L⌊n/2⌋) ≤ Ln/4; in particular every two-component stick link with m and n sticks has
|lk| ≤ mn/4 (the constant is asymptotically sharp). Theorem B (S³). For geodesic polygons with A ∩ (B ∪ aB) = ∅,
|lk(A,B) − lk(A,aB)| ≤ the same bound. Consequently the two-polygon bound (B) holds for vertex-disjoint c, c′ whenever lk(c,c′) is zero
or has the sign opposite to lk(c,−c′), and in particular whenever c and −c′ lie in an open hemisphere. It does not cover polygons with
shared vertices (in particular c = c′, the degree problem itself) and is vacuous for antipodally symmetric A. (B) in general, and
Bihan's constant 1/8, remain open; the smallest open pair on S³ is still (9,9)."
