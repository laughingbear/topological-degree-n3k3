# n = 4: same-sign maps on cyclic polytopes reach exactly D(V) (2026-12-07)

Twentieth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3); notation as in the seventh addendum
([n4-depth-law/](../n4-depth-law/README.md) §1): C(V,4), vertex maps C_0, …, C_{V−1} ∈ ℝ⁴ with all 4×4 minors nonzero,
facet signs s_G, b = ⌊(V−3)/2⌋, T(k) = k(k+1)/2, and **D(V) = T(b)**, i.e. (V−1)(V−3)/8 for odd V and (V−2)(V−4)/8 for
even V. Found with Claude. The results below were checked in three independent cold reviews in fresh sessions, and this
write-up in a fourth (`referee/`); where a review corrected our wording or supplied a proof, the corrected version is used.
Not peer-reviewed.

**In one paragraph.** Call a map *same-sign* if all its facets are positively oriented (s_G = +1). On the cyclic
polytope we determine the largest degree of a same-sign map exactly, for every number of vertices: it is D(V), the
value conjectured for all maps. The upper bound is a per-vertex count. Fix a vertex v; the degree counts the facets
whose cone contains −C_v. Two such facets cannot share a triangle (Lemma 20.1, the fold lemma, valid on every 3-sphere),
and on C(V,4) two opposite facets around an edge cannot both contain −C_v when the four facets around that edge are
positive (Lemma 20.2, the edge lemma, by a turning-number argument in the plane). So the counted facets form an
independent set in a king's graph on a staircase, whose independence number is exactly T(b) = D(V). The lower bound
is the cyclic construction (Theorem C of [n4-bounds/](../n4-bounds/README.md)) at odd V and, at even V, a same-sign
version of the insertion lemma of the seventh addendum.

## 1. Statement

**Theorem 20.4.** For every V ≥ 5, the largest degree of a same-sign map on C(V,4) is exactly D(V).

What was known: at odd V the upper bound is Theorem S of the seventh addendum, and the lower bound is Theorem C. At even V
Theorem S gives ⌊(V² − 5V + 2)/8⌋ = D(V) + ⌊(V − 6)/8⌋, which exceeds D(V) for every even V ≥ 14 (by one for
14 ≤ V ≤ 20, and by more for larger V), and a SAT computation in that addendum's
review gave exactly D(V) in the same-sign chirotope relaxation for V ≤ 19. **New here:** the upper bound D(V) at every even
V (better than Theorem S for every even V ≥ 14; for even V ≤ 12 Theorem S already gives D(V)), with a proof that works one vertex at a time and needs only the
three-term Grassmann–Plücker relations (Theorem 20.3); and same-sign maps of degree D(V) at every even V (Proposition
20.5). The fold lemma (20.1) holds on every 3-sphere.

The theorem says nothing about maps with facets of both signs: whether |deg| ≤ D(V) for *every* map on C(V,4) is still
open for V ≥ 16 (it is known for V ≤ 15 ([n4-sparse-and-V14/](../n4-sparse-and-V14/README.md)) and computed but not
reviewed at V = 16, 17 (ibid. §7).

## 2. Sinks and the fold lemma

Let K be an oriented simplicial 3-sphere with a vertex map. For a vertex v and a facet G ∌ v, call v a **sink** of G if
−C_v lies in the open cone spanned by the four vectors of G (all four coordinates of C_v in the basis C_G are negative).
Since all 4×4 minors are nonzero, −C_v lies on no hyperplane spanned by three other vectors and in no cone spanned by three
vectors (for a triangle containing v this is the coordinate −1 below), so u = −C_v is a regular value and

  **deg = M_4(v) := Σ_{G ∌ v, v a sink of G} s_G**   for every vertex v,

since facets containing v never contain −C_v in their cone (the coordinate of C_v is −1 there).

**Lemma 20.1 (fold lemma).** If v is a sink of two facets G, G′ that share a triangle, then s_G = −s_{G′}. Hence the
facets counted positively in M_4(v) are pairwise non-adjacent in the dual graph of the 3-ball K − st(v), and

  **|deg| ≤ min_v α(K − st(v))**,

where α is the independence number of the dual graph (facets adjacent when they share a triangle).
*Proof.* Let G = T ∪ {p}, G′ = T ∪ {q} with T a triangle, and let ℓ be a linear functional vanishing on the three vectors
of T. Since G and G′ induce opposite orientations on T, s_G = s_{G′} exactly when ℓ(C_p) and ℓ(C_q) have opposite signs
(the map does not fold across T). If −C_v = Σ_{t∈T} a_t C_t + a_p C_p = Σ_{t∈T} b_t C_t + b_q C_q with all coefficients
positive, then ℓ(−C_v) = a_p ℓ(C_p) = b_q ℓ(C_q), so ℓ(C_p) and ℓ(C_q) have the same sign and s_G = −s_{G′}. ∎
This is the argument of Lemma W of the seventh addendum (there applied to a vertex link), applied to K − st(v). The
reviewer checked the proof line by line, found no reference for it, and noted that it uses no relation between the
signs at all: it holds for every sign assignment of the chirotope relaxation, so in the SAT models of the earlier addenda
"d > α" is unsatisfiable by proof.

*Consequences* (`code/fold_alpha.py`, log `logs/fold_alpha.log`). On C(V,4), α(C(V,4) − st(v)) = 3, 4, 7, 9, 13, 16, 21 for
V = 7, …, 13, between F/5 and F/3, so one vertex alone does not give the constant 1/8. On the 3,540 neighbourly 10-vertex spheres
(data of [n4-neighbourly/](../n4-neighbourly/README.md)) min_v α = 8 on 3,157 and 9 on 383, so Lemma 20.1 alone gives the
bound |deg| ≤ 8 of the third addendum's Theorem B on 3,157 of them (89 %), with no solver.

## 3. The edge lemma and the king bound on C(V,4)

C(V,4) has vertices 0, …, V−1 in cyclic order and facets {i, i+1, j, j+1}. Fix v = 0 (the label rotation i ↦ i+1 maps the facet built from (i, i+1), (j, j+1) to the one built
from (i+1, i+2), (j+1, j+2) with the same determinant, so it is an orientation-preserving automorphism). The facets avoiding 0 are the cells (i, j), 1 ≤ i, i+2 ≤ j ≤ V−2, of the staircase
D_0, the cell (i, j) being the facet {i, i+1, j, j+1}; row i has length V−3−i.

**Lemma 20.2 (edge lemma).** Let x, y be vertices at cyclic distance at least 3, so that the link of the edge xy is the
4-cycle on x−1, x+1, y−1, y+1 and the four facets around xy are {x−1, x, y−1, y}, {x−1, x, y, y+1}, {x, x+1, y−1, y},
{x, x+1, y, y+1}. If these four facets are all positive, then a vertex v outside them is a sink of at most one of them.
*Proof* (the reviewer's). Project ℝ⁴ → ℝ⁴/span(C_x, C_y) ≅ ℝ², C_p ↦ w_p. v is a sink of {x, y, p, q} only if −w_v lies in
the open sector spanned by w_p, w_q. With the coherent orientation, the four facet signs are (up to one common sign) the
signs det(w_p, w_q) of the four consecutive steps of the closed link polygon (x−1, y−1, x+1, y+1); all four positive means
the polygon turns the same way at each step by an angle in (0, π). The total turning is then in (0, 4π) and is 2π times a
winding number, so it is exactly 2π: the four open sectors tile the plane once and are pairwise disjoint, and −w_v lies in
at most one. Besides the facet minors, only −C_v ∉ span(C_x, C_y) is used. ∎
At cyclic distance 2 the link is a triangle, and the same count (k = 3 in the k-wedge lemma below) gives the same
conclusion; in the king's graph below those pairs share a triangle and are handled by Lemma 20.1.
For a sign assignment that is not given by vectors, the same proof works whenever the three-term Grassmann–Plücker
relations hold for the 4-sets containing {x, y}: those relations say exactly that χ′(p, q) := χ(x, y, p, q) is a uniform
rank-2 chirotope, and every rank-2 chirotope is realisable by vectors in ℝ². The hypothesis is needed: with one or two
negative facets around the edge, two opposite sinks occur, already for real 7-point configurations (reviewer). The same
count gives the **k-wedge lemma**: around an edge of degree k with all facets positive, a direction lies in at most
⌊(k−1)/2⌋ of the k wedges.

**The king's graph.** Two cells of D_0 that are horizontal or vertical neighbours are facets sharing a triangle (Lemma
20.1). Two diagonal neighbours (i, j), (i+1, j+1), or (i, j+1), (i+1, j), are opposite facets around the edge {i+1, j+1},
and the other two facets around that edge are cells of D_0 too (the reviewer checked every case, including the boundary
of the staircase, where the "diagonal" pairs share a triangle and Lemma 20.1 applies instead). So for a same-sign map the
sinks of 0 form an independent set in the king's graph on D_0.

**Lemma 20.3a.** The king's graph on D_0 has independence number T(b), b = ⌊(V−3)/2⌋.
*Proof.* Upper bound: rows i and i+1 (i = 1, 3, 5, …; at odd V the last row, of length 1, stands alone) have lengths L and L−1 and are right-aligned (both end at j = V−2);
grouping their columns in pairs from the right covers them by ⌈L/2⌉ cliques of the king's graph (2 × 2 squares,
truncated at the left end of the shorter row). Summing over L = V−4, V−6, … gives T(b). Lower bound: every other cell of
every other row, starting from the right. ∎ (Two independent computations: α = 3, 3, 6, 6, 10, 10, 15, 15, 21 for
V = 7, …, 15; `code/p229_edge_king.py` prints V = 7..14.)

**Theorem 20.3 (king bound).** Let χ be a sign assignment on the 4-sets of {0, …, V−1} that satisfies the three-term
Grassmann–Plücker relations, and suppose all facets of C(V,4) avoiding v are positive. Then M_4(v) ≤ T(b). In particular
every same-sign map on C(V,4) has deg ≤ T(b) = D(V).
*Proof.* Lemmas 20.1, 20.2 and 20.3a; deg = M_4(v) for real maps (§2). ∎
The bound is attained in the relaxation (same-sign + all three-term relations reach M_4(0) = T(b), and not T(b) + 1, for
V = 9, …, 12; reviewer, `referee/king-bound-REPORT.md`) and by real maps (Proposition 20.5 and Theorem C).

## 4. Even V: a same-sign insertion

**Proposition 20.5.** For every even V ≥ 6 there is a same-sign map on C(V,4) of degree D(V).
*Proof.* Let V′ = V − 1 = 2m + 1 and C_0, …, C_{V′−1} the map of Theorem C on C(V′,4): same-sign, degree D(V′) = D(V),
with all 4×4 minors nonzero. (Since (−1)^i cos kt = cos(kt + πi) for odd k, C_i is the point of the symmetric moment curve
(cos s, sin s, cos 3s, sin 3s) at s_i = 2πi(m+1)/V′, and det(C_a, C_b, C_c, C_d) = 16 Π_{p<q} sin(s_q − s_p) over the four
angles (expand through z = e^{is}: a Vandermonde determinant in z²), which vanishes only if two angles differ by a multiple
of π — impossible for distinct V′-th roots of unity with V′ odd. Checked numerically on every 4-set for V′ = 5..29.)
We use the facet-sign convention of §1: s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}) for the facet built from the cycle edges
(i, i+1), (j, j+1), each written in cyclic order. With it nothing below depends on where the new label sits, so the
insertion position j = 0, …, V′−1 (indices mod V′, including the wrap-around j = V′−1) needs no special treatment.
Insert a new vertex N between j and j+1: C_N = (C_j + C_{j+1})/2 + δg, δ > 0, g ∈ ℝ⁴; fix g first, then take δ small
(depending on g).
1. *Facets not containing N* are pairs of old cycle edges other than (j, j+1): the same determinant, so s = +1.
2. *Facets* (j, N), (k, k+1) and (N, j+1), (k, k+1) with {k, k+1} ∩ {j, j+1} = ∅: det(C_j, C_N, C_k, C_{k+1}) =
   ½ det(C_j, C_{j+1}, C_k, C_{k+1}) + O(δ), and likewise det(C_N, C_{j+1}, C_k, C_{k+1}); so s = +1 for small δ.
3. *The two remaining facets* (j−1, j), (N, j+1) and (j, N), (j+1, j+2) have determinants exactly
   det(C_{j−1}, C_j, C_N, C_{j+1}) = δ·f_1(g) and det(C_j, C_N, C_{j+1}, C_{j+2}) = δ·f_2(g), with
   f_1(g) = det(C_{j−1}, C_j, g, C_{j+1}) and f_2(g) = det(C_j, g, C_{j+1}, C_{j+2}). Their kernels span(C_{j−1}, C_j, C_{j+1})
   and span(C_j, C_{j+1}, C_{j+2}) differ, because {j−1, j, j+1, j+2} is a facet of C(V′,4) (nonzero determinant). So f_1, f_2
   are linearly independent, and the sign pattern making both facets positive is attained on a nonempty open cone of g.
4. *Degree.* The insertion lemma of the seventh addendum (§7) gives deg = D(V′). (Directly: for a fixed generic y, deg is
   the signed number of facet cones containing y; at δ = 0 the cones of the two step-2 facets subdivide the old cone of
   (j, j+1), (k, k+1) and the step-3 cones are 3-dimensional, so for small δ no membership changes.)
5. *General position:* all minors involving C_N are nonzero for generic g in the open cone and small δ. ∎
New here is step 3: the insertion lemma keeps the degree for any direction g; choosing g in the right open cone also
keeps every facet positive.

*Checks.* `code/insertion_check.py`: for every odd V′ = 7, …, 29 and every j (216 insertions), a random g with δ = 10⁻⁵
gives a same-sign map with M_4(v) = D(V) at every vertex (determinants as exact integers of round(10¹⁵·C); δ is within a
factor about 5 of the smallest zeroth-order facet determinant at V = 30, so larger V would need a smaller δ). The
reviewer's `code/referee_checks_samesign.py` adds V = 6, checks steps 1–2 at δ = 0 exactly (floating-point determinants,
tolerance 10⁻⁹) for V′ = 5, …, 29 and every j (including the wrap-around), the general-position margins of the Theorem C
maps, and the label rotation as an orientation-preserving automorphism. The reviewer of this write-up also ran the
construction with g taken from the open cone, every j including the wrap-around, V′ = 5..29, in 40-digit arithmetic
(all facets positive, M_4(v) = D(V) everywhere; `referee/referee-addendum20-2026-12-07.zip`).

## 5. Proof of Theorem 20.4

Upper bound: Theorem 20.3. Lower bound: Theorem C at odd V, Proposition 20.5 at even V. ∎

**Remarks.** (a) What fails for mixed signs is Lemma 20.2: with a negative facet among the four around an edge, two
opposite sinks occur (in the relaxation: `logs/p229_edge_king.log`; by real 7-point configurations:
`referee/king-bound-REPORT.md` R2(b)), so the sinks need no longer be independent in the king's graph.
(b) Theorem 20.4 shows that D(V) is the exact answer within the same-sign class; the general conjecture |deg| ≤ D(V) on
C(V,4) is open from V = 16 on.

## 6. Files and re-running

| Path | What it is |
|---|---|
| `code/p226_cyclic_colouring.py` | helpers: facets of C(V,4), coherent orientation, permutation signs |
| `code/p229_edge_king.py` | Lemma 20.2 in the chirotope relaxation (228 placements on V = 11, 14, 17, 20: never two opposite sinks with four positive block facets; 228 each for the other three sign patterns), the 2-item UNSAT cores that led to it, and α of the king's graph for V = 7..14 (log `logs/p229_edge_king.log`; ~10 s; python-sat, networkx) |
| `code/insertion_check.py` | Proposition 20.5 for every even V = 8..30 and every insertion position (log `logs/insertion_check.log`; ~10 s; numpy) |
| `code/referee_checks_samesign.py` | the reviewer's checks of Proposition 20.5 (steps 1–2 at δ = 0, margins, V = 6, orientation facts); run `python3 -I code/referee_checks_samesign.py code` (log `logs/referee_checks_samesign.log`) |
| `code/fold_alpha.py` | α(K − st(v)) on C(V,4), V = 7..13, and min_v α on the 3,540 neighbourly 10-vertex spheres (log `logs/fold_alpha.log`; ~30 s; networkx) |
| `referee/` | the four cold-review reports (fold lemma; edge lemma + king bound; same-sign insertion; this write-up, with the reviewer's own checks in a zip) |

```
pip install python-sat networkx numpy
python3 code/p229_edge_king.py
python3 code/insertion_check.py
python3 -I code/referee_checks_samesign.py code
python3 code/fold_alpha.py
```
The odd-V maps of Theorem C are checked in [n4-bounds/](../n4-bounds/README.md) (`cyc_formula.py`: same sign and degree
(V−1)(V−3)/8 for odd V ≤ 61).

## 7. How this was done

The statements were found and proved with Claude (Anthropic) on 6 December 2026: the fold lemma from UNSAT cores of the fold system, the edge lemma from 2-item UNSAT cores of a
Grassmann–Plücker encoding, the insertion argument on paper. Each piece was then checked in three cold reviews, each by a separate
fresh AI session (Claude Fable 5.1) that re-implemented or independently re-ran the computations and read the proofs
adversarially, and this write-up was checked in a fourth. The proof of Lemma 20.2 given here, the elementary degree argument
in step 4 of Proposition 20.5, the remark that Lemma 20.1 needs no relation between the signs, and the closed formula for the
minors of the Theorem C map are the reviewers'. The reports are in `referee/`. The
author directed the work, checked the results and takes responsibility for the content.
