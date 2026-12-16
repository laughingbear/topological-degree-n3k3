# n = 4: pentagon blocks — the topological degree on a cyclic 4-polytope with V vertices is at most ⌊(V−4)(V+1)/6⌋ (2026-12-09)

Twenty-seventh addendum. A corollary, on paper, of the pentagon chain (Theorem 26.2, [n4-pentagon-chain/](../n4-pentagon-chain/README.md))
and of the description of the degree at one vertex as a signed count over a staircase of facets (Theorem L, [n4-linking/](../n4-linking/README.md);
Lemma 25.1, [n4-linking-bounds/](../n4-linking-bounds/README.md)). It gives the first proved upper bound on cyclic polytopes with a constant
below the 3/16 of Theorem M ([n4-bounds/](../n4-bounds/README.md)): deg ≤ V²/6 + O(V). Cold-reviewed (CONFIRMED WITH FIXES, all writing;
the reviewer's own degree computation, block certificates, attacks and literature search are in [referee/](referee/)). No novelty is claimed.
Found with Claude.

## 1. Statement

**Theorem 27.1.** For every vertex map on the boundary complex of the cyclic polytope C(V,4), V ≥ 7, with 0 outside the convex hull
of the image of every facet (in particular for every map in general position),

    |deg| ≤ U(V) := ⌊(V − 4)(V + 1) / 6⌋.

In particular |deg| ≤ V²/6 + O(V) on cyclic 4-polytopes. For comparison: Theorem C gives deg = (V−1)(V−3)/8 at odd V; the value D(V) = b(b+1)/2,
b = ⌊(V−3)/2⌋ ([n4-same-sign/](../n4-same-sign/README.md)), is conjectured to be the maximum on C(V,4) for every V; Theorem M gives |deg| < (3V² − 11V)/16 on every simplicial 3-sphere.

| V | U(V) | D(V) = (V−1)(V−3)/8 at odd V | Theorem M: |deg| < |
|---|---|---|---|
| 9 | 8 | 6 | 9 |
| 11 | 14 | 10 | 15.125 |
| 13 | 21 | 15 | 22.75 |
| 15 | 29 | 21 | 31.875 |
| 17 | 39 | 28 | 42.5 |
| 19 | 50 | 36 | 54.625 |
| 21 | 62 | 45 | 68.25 |
| 31 | 144 | 105 | 158.875 |
| 101 | 1649 | 1225 | 1843.25 |

At V = 9 both theorems give |deg| ≤ 8; U(V) first improves on Theorem M at V = 11 (14 against 15), and the ratio U(V)/V² tends to 1/6
against Theorem M's 3/16. Theorem 27.1 is about cyclic polytopes only (it uses Gale's facet list and the fan from one vertex). For
simplicial 4-polytopes in general the published bounds remain 1/8 ≤ c ≤ 3/16 (Theorems C and M); non-simplicial Newton polytopes are
not addressed here.

## 2. The staircase of a vertex

Number the vertices of C(V,4) by 0, …, V−1 in the cyclic order and let C₀, …, C_{V−1} ∈ R⁴ be a vertex map in general position (every
four of the C's independent). By the regular-value formula, deg = Σ_G s_G over the facets G whose cone contains the generic point
u = −C₀ (Theorem L's proof, Remark (i): the count does not depend on u). No facet containing vertex 0 has −C₀ in its cone
(αC₀ + … = −C₀ with non-negative coefficients contradicts the independence of four of the C's), so

    deg = Σ over the cells (i, j) of the staircase of 0 of ε(i, j),      ε(i, j) ∈ {−1, 0, +1},

where the cells are the facets F_ij = {i, i+1, j, j+1} with 1 ≤ i and i + 2 ≤ j ≤ V − 2 (Gale: the facets avoiding vertex 0), and
ε(i, j) = s_{F_ij} if −C₀ ∈ cone(F_ij), else 0. Row i of the staircase has V − 3 − i cells (j = i+2, …, V−2); the rows are 1, …, V−4.

By Lemma 25.1, ε(i, j) ≠ 0 exactly when the geodesic arc −C_j → −C_{j+1} on S³ pierces the spherical triangle Δ_i = (C₀, C_i, C_{i+1}),
and ε(i, j) is the piercing sign; equivalently, the cell is a sink of sign ε(i, j) in the sense of Addenda 22–26 (the circuit of the five
vectors C₀, C_i, C_{i+1}, C_j, C_{j+1} has all coefficients of one sign). In the language of those addenda: row i is the i-th triangle of
the fan from vertex 0, column j is the arc −j → −(j+1), and ε(i, j) is the sink sign of row i in column j.

> **Erratum pointer (2026-12-16).** Here and in §3, the columns should be read with column points **+C_j**, not −C_j: with −C_j the
> sink signs of the path are not the staircase signs. Theorem 27.1 and its proof are unaffected, because Theorem 26.2(c) holds for every
> real configuration. See [n4-heptagon-blocks/, §6](../n4-heptagon-blocks/README.md#6-correction-to-addendum-27).

## 3. Proof of Theorem 27.1

Group the rows in threes. For t = 0, 1, …, rows 3t+1, 3t+2, 3t+3 are the three fan triangles of the **pentagon**
P_t = (C₀, C_{3t+1}, C_{3t+2}, C_{3t+3}, C_{3t+4}) seen from C₀. The cells of this block are:

- the full columns j = 3t+5, …, V−2 (all three rows present): these are k_t = V − 3t − 6 consecutive columns, i.e. the polygonal path
  −C_{3t+5} → −C_{3t+6} → … → −C_{V−1} of k_t arcs against the pentagon P_t. Every 7-set {C₀, C_{3t+1}, …, C_{3t+4}, C_j, C_{j+1}} is in
  general position, so by **Theorem 26.2(c)** (a pentagon's k consecutive columns gain at most k + 1, for every k ≥ 1) their total is at
  most k_t + 1 (column points: read +C_j, see the erratum pointer in §2);
- the partial column j = 3t+3 (one cell, row 3t+1) and j = 3t+4 (two cells, rows 3t+1 and 3t+2, which are adjacent). A single cell
  contributes at most 1. Two adjacent rows are never sinks of the same sign in one column (Lemma 23.1(a) of
  [n4-window-law/](../n4-window-law/README.md): a sink of sign g in row i forces χ(C₀, C_{i+1}, C_j, C_{j+1}) = −g, a sink of sign g′ in
  row i+1 forces it to be +g′), so two adjacent cells contribute at most 1.

Hence block t contributes at most (k_t + 1) + 2 = V − 3t − 3, as long as the block is complete, i.e. 3t + 3 ≤ V − 4 (then k_t ≥ 1).
If V − 4 ≡ 1 (mod 3) one row is left over (one cell: ≤ 1); if V − 4 ≡ 2 (mod 3) two rows are left over (three cells in two columns, the
two in column V−2 adjacent: ≤ 1 + 1 = 2). Writing B = ⌊(V − 4)/3⌋ and r = (V − 4) mod 3,

    Σ ε ≤ Σ_{t=0}^{B−1} (V − 3 − 3t) + r = B(V − 3) − 3B(B − 1)/2 + r = ⌊(V − 4)(V + 1)/6⌋

(the last equality for every V in 7..400 by `u_of_v.py`; for V ≡ 1 (mod 3) it is exact arithmetic, (V−4)(V+1)/6, and for the other
residues the floor absorbs the tail). Applying the same argument to the reflected map C_i ↦ RC_i with det R = −1, which negates every
χ and hence every sink sign, gives −Σ ε ≤ U(V); so |deg| ≤ U(V) in general position.

Finally, the degree is defined and locally constant on the open set of vertex maps with 0 ∉ conv(C_G) for every facet G, in which the
maps in general position are dense; so the bound extends to every map in that set. ∎

## 4. Remarks

1. **Why pentagons.** An n-gon seen from one vertex has n − 2 rows, and k of its columns gain at most ⌊n/2⌋·k/2 + O(1) when the
   polygon is flat (Theorem 25.4) and conjecturally in general. Per row and column this is ⌊n/2⌋ / (2(n−2)): 1/3 for the pentagon and
   the octagon, 3/8 for the hexagon (which reproduces Theorem M's 3/16), 3/10 for the heptagon, 2/7 for the nonagon, and 1/4 in the
   limit, which is the constant 1/8 of Theorem C. Odd polygons are the efficient atoms; the pentagon is the only one whose all-k law is
   proved (Theorem 26.2). The heptagon would give 3/20; its chain lives on 8-point chirotopes and is not enumerable (the same obstacle
   as the octagon's own chain).
2. **The same cut in linking language.** By Theorem L, deg = ½·lk(Γ, −Γ). As 1-chains, Γ = Σ_{t<B} P_t + Q, where the chords
   C₀C_{3t+1} cancel between consecutive pentagons and Q = (C₀, C_{3B+1}, …, C_{V−1}) is the closed (r + 4)-gon that remains (a
   quadrilateral, pentagon or hexagon for r = 0, 1, 2). Each summand is disjoint from −Γ (the argument of Lemma A of
   [n4-linking/](../n4-linking/README.md) applies to any chord of Γ). The two arcs of −Γ through −C₀ pierce no triangle of the fan of
   P_t, so lk(P_t, −Γ) is the gain of the open path −C₁ → … → −C_{V−1} of V − 2 arcs, at most V − 1 by Theorem 26.2(c). Hence
   lk(Γ, −Γ) ≤ B(V − 1) + lk(Q, −Γ): the same leading term V²/6 with a weaker linear term; the staircase count above is sharper because
   block t only meets V − 3t − 3 columns.
3. **The bound is loose, and where.** The reviewer's SAT certificates (all Grassmann–Plücker relations; `referee/logs/b1_gp_sat*.log`)
   show that a single block never reaches its bound V − 3t − 3: the block-0 maxima are 3, 5, 5, 7, 7, 9, 9 for V = 8, …, 14 (bound
   5, …, 11), i.e. V − 4 at odd V and V − 5 at even V; block 1 gives 3, 5, 5, 7 for V = 11, …, 14. So U(V) is loose by at least
   B ≈ V/3; the constant 1/6 is what the pentagon atom gives, the linear term is not. The whole staircase, in the same relaxation, has
   maxima 6, 6, 10, 10, 15, 15, 21 for V = 9, …, 15 — exactly b(b + 1)/2 with b = ⌊(V − 3)/2⌋, the conjectured maximum D(V) — against
   U(V) = 8, 11, 14, 17, 21, 25, 29.
4. **Not claimed.** Nothing about non-cyclic polytopes; nothing about the exact maximum; no tightness (1/6 against the conjectured 1/8).
   The polygons P_t are not planar, so Theorem 25.4 does not apply to them; the argument uses only Theorem 26.2(c) and Lemma 23.1(a).

## 5. Review

`referee/REPORT.md` is the cold review (2026-12-09; it covered this addendum as item B1 together with two computational records, B2 and B3,
that are not part of this addendum). Verdict on Theorem 27.1: CONFIRMED WITH FIXES, all of them writing: the table entry for V = 9,
Remark 2 (the chain identity Γ = Σ P_t + Q and the open-path reading of lk(P_t, −Γ)), the general-position hypothesis in the statement,
and the mirror sentence — all applied above. The reviewer recomputed deg against the staircase sum on 14,000 random maps (V = 7..13,
100% agreement, no sign discrepancy), re-derived the adjacent-row rule, rebuilt the block sum and the closed form for V = 7..400,
rebuilt the pentagon chain from scratch, searched for counterexamples on real vectors and in the relaxation (none: see Remark 3), and
found no prior bound of this kind in the literature (Bihan's general Theorem 2 gives the constant 1/4 for n = 4). The reviewer's
scripts (`referee/scripts/`, written for a session with absolute paths `/home/claude/review/…`, left as received) and all logs
(`referee/logs/`) are included.

## 6. Addendum (2026-12-10): a sharper block bound — Theorem 27.2

**Lemma 27.3.** In block t of the staircase, the three cells outside the full columns — (3t+1, 3t+3), (3t+1, 3t+4) and (3t+2, 3t+4),
i.e. the facets {3t+1, 3t+2, 3t+3, 3t+4}, {3t+1, 3t+2, 3t+4, 3t+5}, {3t+2, 3t+3, 3t+4, 3t+5} — contribute at most 1 in absolute value
together. The same holds for the three cells of the tail when r = 2.

*Proof.* The three facets are pairwise adjacent (they share the triangles {3t+1, 3t+2, 3t+4}, {3t+2, 3t+3, 3t+4}, {3t+2, 3t+4, 3t+5}).
Two facets sharing a triangle whose cones both contain −C₀ have opposite signs (Lemma 20.1, the fold lemma, of [n4-same-sign/](../n4-same-sign/README.md);
for two cells in one column this is Lemma 23.1(a) of [n4-window-law/](../n4-window-law/README.md)). Among three pairwise adjacent facets, any two nonzero cells have opposite signs, so
at most two are nonzero, and then their contributions cancel: the sum lies in {−1, 0, 1}. ∎

**Theorem 27.2.** For every vertex map on C(V,4), V ≥ 7, in general position,

    |deg| ≤ U′(V) := Σ_{t<B} (V − 3t − 4) + [r ≥ 1] = U(V) − B − [r = 2],   B = ⌊(V − 4)/3⌋, r = (V − 4) mod 3.

*Proof.* As for Theorem 27.1, block by block: the k_t = V − 3t − 6 full columns of block t gain at most k_t + 1 by Theorem 26.2 (the
potential bound k + φ(end) − φ(start) ≤ k + 1 from any start), and the three remaining cells of the block add at most 1 (Lemma 27.3):
at most V − 3t − 4 per block, against V − 3t − 3 in §3. The tail is as in §3 (nothing for r = 0, one cell for r = 1), with Lemma 27.3
in place of "≤ 1 + 1" when r = 2; so the tail adds [r ≥ 1]. The mirror argument is as in §3 (Lemma 27.3 is symmetric under reflection),
and the last paragraph of §3 extends the bound to every map with 0 outside the convex hull of every facet image. ∎

| V | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 31 | 101 |
|---|---|---|---|---|---|---|---|---|---|
| U(V) (Theorem 27.1) | 8 | 14 | 21 | 29 | 39 | 50 | 62 | 144 | 1649 |
| U′(V) (Theorem 27.2) | 6 | 12 | 18 | 25 | 35 | 45 | 56 | 135 | 1617 |
| D(V) (conjectured maximum) | 6 | 10 | 15 | 21 | 28 | 36 | 45 | 105 | 1225 |

At V = 9 the bound equals D(9). The constant stays 1/6.

**Block maxima in the sign relaxations (computer-assisted, for the record).** With the staircase's own start (the three cells of
Lemma 27.3 are functions of the chirotope of the pentagon and the next vertex; their sum is −1, 0, +1 on 216, 3,408, 216 of the 3,840
states), the pentagon chain of Addendum 26 gives the largest gain of a whole block as 3, 3, 5, 5, 7, 7, 9, 9, 11, 11, 13 for
k = 1, …, 11 and k + 2 for k = 12, …, 40 (`p324_chain.py`; an upper bound for real maps, exact for the chain); the SAT encoder of
Addendum 26 with all Grassmann–Plücker relations and the true block geometry gives 3, 3, 5, 5, 7, 7, 9 for k = 1, …, 7
(`p324_block_sat.py`: k ≤ 5 in `logs/p324.log`, whose first six lines are a superseded encoding with free partial columns; k = 6, 7 in the
reviewer's rerun `referee/writeup-P324/p324_block_sat.rerun.log`). The term
"+1" of Lemma 27.3 is attained by real maps: on Theorem C's map the three head cells of every block sum to +1 (V = 7, …, 31). So
Lemma 27.3 cannot be improved to 0, and in the relaxations the remaining gap to D(V) lies between blocks, not inside them.
(Reviewed: `referee/writeup-P324/REPORT-writeup-review-2026-12-10.md`, Part D — Lemma 27.3, Theorem 27.2 and the computations CONFIRMED.)

## 7. Files
- `README.md` (this file); `u_of_v.py` (the block sum, the closed form, the table; pure arithmetic);
- `referee/REPORT.md`, `referee/scripts/`, `referee/logs/`; `SHA256SUMS`.
- §6 (added 2026-12-10): `p324_chain.py` (block maxima from the pentagon chain; reads `../n4-pentagon-chain/code/c6_chain_own.py`; numpy, ~1 min), `p324_block_sat.py` (SAT encoder of Addendum 26 with the true block geometry; needs python-sat; usage as in the log), `logs/p324.log`; the write-up review with its own check of §6 in `referee/writeup-P324/`.

## 8. References inside this repository
Theorem L and Lemma A: [n4-linking/](../n4-linking/README.md) (Addendum 4). Lemma 23.1: [n4-window-law/](../n4-window-law/README.md)
(Addendum 23). Lemma 25.1, Theorem 25.4: [n4-linking-bounds/](../n4-linking-bounds/README.md) (Addendum 25). Theorem 26.2, Theorem 26.4:
[n4-pentagon-chain/](../n4-pentagon-chain/README.md) (Addendum 26). Theorems C and M: [n4-bounds/](../n4-bounds/README.md). D(V) and Lemma 20.1 (the fold lemma): [n4-same-sign/](../n4-same-sign/README.md).
