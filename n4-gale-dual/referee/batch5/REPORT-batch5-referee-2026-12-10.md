# Batch-5 cold review — REPORT (2026-12-10, referee: Claude Fable 5.1, fresh context)

Package: `batch5-review-2026-12-10-package.zip`, SHA256 `ddf71886…2246` (verified). Read in the README order. Everything below was
re-derived by hand and re-computed with my own code (`referee-batch5/*.py`, numpy 2.5.3 + scipy 1.18.1; the shipped scripts were run
only as oracles in item 5). The scripts, their logs (`out/*.log`) and my own sphere list (`out/spheres_own.json`) are in the zip.

## Verdict table

| Item | Verdict | One line |
|---|---|---|
| D1 | **CONFIRMED** | crossing ⟺ complement is a cone facet; cone pointed & full-dimensional once a pair crosses; P simplicial of dim 2k−2 |
| D2 | **CONFIRMED** | heights/shear ≅ ℝ^{2k−1} via y = Ḡᵀh, ℓ_ij = (positive)·⟨x_F, y⟩ |
| D3 | **CONFIRMED** | Plücker sign (−1)^{ΣT}, sorting sign (−1)^{N−3−i}, ι = −sign(c)·o(F); all three steps checked line by line and numerically |
| D3′ | **CONFIRMED** | the three slide types are the only adjacencies (proved by case analysis + brute force N ≤ 16); parity counts equal; ι_F ι_{F′} = −1 |
| D4 (incl. (ii)) | **CONFIRMED WITH FIXES** | correct for every y ∈ ℝ^{2k−1} (cone statement, not just points outside P); wording fix: "codimension-2 face of P" must read "face of P with 2k−4 vertices (codimension 2 in ∂P, codimension 3 in P)" |
| T7 | **CONFIRMED** | (a), (b), (c) complete; (b) uses only D1, D3′, D4(ii); (a) also verified exhaustively over all polygons on subsets of {0..5} |
| N1 | **CONFIRMED** | Φ_conn = 11 > Φ_LP = 7 = Φ_face at the U = 13 vertex (reproduced) |
| N2 | **CONFIRMED WITH FIXES** | Φ_face = Φ_LP on all 56 stored vertices with U ≥ 8 (same histogram); climbed-data: 38 mismatches confirmed, but the type list misses (9,7,9); "11 further vertices" is not reproducible (I get 12 with U ≥ 8, 14 over all U, 6 after removing duplicate maps) |
| S1 | **CONFIRMED** | own exhaustive enumeration (different method): 1, 2, 5, 39; all 47 PL-spheres (flip-reduced to ∂Δ⁴); identical to `spheres.json` as sets of canonical forms; vertex counts 5,6,7,8 all occur for Gale polytopes, never < 5 |
| S2 | **CONFIRMED** | own coherent orientation, own ι; geometric ι = ±combinatorial ι (one sign per path) on 400 random + 117 stored vertices; Theorem C = 9 at all 9 vertices |
| S3 | **CONFIRMED** | own run over all 1,821,120 labellings: max 9, only on C(8,4), 48 labellings, 3 labelled facet sets, U = 9 there; 864 labellings with U ≥ 10, max 8, identical histogram; per-sphere agreement with `runF9all.jsonl` 47/47 |
| S4 | **CONFIRMED** | every link holds (details in §4); hence **R1\* at V = 9 is proved** (given the batch-4 reformulation) |
| P352 | **CONFIRMED** | reruns and my own probe/climbs consistent with T7: U ≤ 5, unique U = 5 type, Φ = 3 there, Φ ≤ 4 |

Nothing is refuted. One sentence needs rewording (D4(ii) "codimension-2"), two small counts in record 2 §4 are off (below).

---

## 1. The dictionary (record 2 §1) — own derivations and checks

Setting as in CLAIMS §0: g_0..g_{N−1} ∈ S², N = 2k+2, generic (all 3×3 minors ≠ 0); G = 3×N; Ḡ = N×(N−3) with columns a basis of
ker G (I used the SVD basis, which is *not* the authors'; everything below is basis-independent except the constant c).

**D1.** Four vectors in ℝ³ in general position have a one-dimensional space of dependences with all coefficients ≠ 0; "all of one sign"
⟺ 0 ∈ int conv(g_S) ⟺ ∃ λ ∈ ker G with λ > 0 on S, λ = 0 off S. Since ker G = col Ḡ, λ = Ḡx, i.e. ⟨ḡ_l, x⟩ = 0 (l ∈ F) and > 0 (l ∈ S).
By the Plücker identity (D3) and c ≠ 0, genericity of g ⟺ every (N−3)-subset of the ḡ_l is a basis; so the N−4 rows ḡ_F are independent,
span the hyperplane x^⊥, and no other ḡ_l lies on it: F is a facet of the cone K = cone(ḡ), x its inner normal — and conversely. If one
pair crosses then 0 ∈ int conv(g_S) ⊂ int conv(all g), so a strictly positive dependence exists, i.e. an x with ⟨ḡ_l, x⟩ > 0 ∀l: K is
pointed, and full-dimensional because rank Ḡ = N−3. Every facet of K contains exactly N−4 generators (genericity), so the cross-section
P is simplicial of dimension N−4 = 2k−2, with vertices the extreme ḡ_l (interior ones drop out). Count of H-sets: Σ_{i=1}^{n−2}(n−1−i) =
(2k−1)k = 2k²−k; even gap: Σ_{m=1}^{k}(2k+1−2m) = k². ✓ Numerically: 0 failures on 1,000 paths each at V = 7, 9, 11 (both the ⟺ and
pointed/full-dimensional whenever a pair crosses; worst identity residual 9·10⁻¹³).

**D2.** The shear h ↦ h + Gᵀν adds the row space of G = (ker G)^⊥ = ker Ḡᵀ, so Ḡᵀ: ℝ^N → ℝ^{N−3} (onto) identifies heights mod shear
with ℝ^{2k−1}. The positive dependence on S is unique up to positive scale, so Ḡx_F|_S = t·α with t > 0, and ℓ_ij(h) = t⁻¹⟨Ḡx_F, h⟩ =
t⁻¹⟨x_F, Ḡᵀh⟩ = t⁻¹⟨x_F, y⟩. ✓ Numerically: λ/α constant on S to 6·10⁻¹³, λ = 0 off S, 1,000 paths at each V.

**D3.** *Identity.* Let A = G (3×N, row space W) and B = Ḡᵀ ((N−3)×N, row space W^⊥). ω(v_1,v_2,v_3) := det[v_1; v_2; v_3; B] and
ψ(v_1,v_2,v_3) := det(⟨v_a, G_row_b⟩) are alternating 3-forms on ℝ^N that vanish when an argument lies in W^⊥, hence are forms on the
3-dimensional quotient and proportional. Evaluating on v = e_T (T = {t_1<t_2<t_3}) and Laplace-expanding ω along its first three rows
gives det G_T = c·(−1)^{ΣT}·det Ḡ_{T^c} with a constant c (0-indexed ΣT; the fixed signs (−1)^{3·4/2 + 3} are absorbed in c). ✓ (Checked for
all T on every path, residual ≤ 10⁻¹².)
*Sorting.* T = {i, j−1, j} (increasing since i+1 < j), ΣT = i+2j−1, T^c = F ∪ {i−1}. Moving the row ḡ_{i−1} from the last position of
(ḡ_F sorted, ḡ_{i−1}) to its sorted place crosses the rows with index > i−1, i.e. {i+1,…,N−1} ∖ {j−1, j}: N−3−i of them. ✓
*Normal.* For r ∉ F write ḡ_r = a·x_F + w, w ∈ x_F^⊥ = span ḡ_F, a = ⟨ḡ_r, x_F⟩/|x_F|² > 0; so sign det(ḡ_F, ḡ_r) = sign det(ḡ_F, x_F) = o(F).
*Total.* σ_ij = sign(c)(−1)^{i+2j−1}(−1)^{N−3−i} o(F) = sign(c)(−1)^{N−4} o(F) = sign(c)·o(F) (N even), ι = −σ = −sign(c)·o(F). ✓
Side product: the quantity χ in `galelib` equals (−1)^i ι, which explains the empirical "ι·χ = (−1)^i". Numerically: 0 failures on all
crossing pairs of 1,000 paths at each of V = 7, 9, 11 (my own basis, my own c).

**D3′.** For adjacent facets F = R∪{u}, F′ = R∪{u′} one does not even need the interior point: o(F) = sign det(ḡ_F, ḡ_{u′}) and
o(F′) = sign det(ḡ_{F′}, ḡ_u) (normal step above); un-sorting u resp. u′ to the last position and swapping the last two rows gives
o(F)o(F′) = −(−1)^{#{r∈R: r>u} + #{r∈R: r>u′}}. Adjacency of H-sets: S′ = S − a + b must again be two disjoint dominoes; removing
each of the four elements of S = {i−1,i,j−1,j} in turn leaves exactly one admissible b (details in my log): (a) same i, j′ = j±1;
(b) same j, i′ = i±1; (c) only when j = i+2 (one block of four), the block shifted by one (i′ = i±1, j′ = j±1). In each case the two
removed/added labels are consecutive-ish (u, u′ ∈ {j−1,j+1}, {i−2,i}, or {i−1,i+3}) and R has no element between them, so the two counts
are equal and ι_F ι_{F′} = −1. Brute force over all pairs of H-sets sharing N−5 labels, N = 6..16: only the three types occur, type (c)
only for adjacent dominoes, parity counts always equal (0 violations). Numerically on paths: 97 / 294 / 619 adjacent crossing pairs at
N = 6 / 8 / 10 (all three types present), product −1 throughout.

**D4 and consequence (ii) — the referee question.** Realisability ⟺ ∃y: η_F⟨x_F, y⟩ > 0 on the crossing F is immediate from D2 (Ḡᵀ
onto). For (ii): let E be a face of P with |E| = N−6 labels (dimension N−7 = dim P − 3; at V = 9 an edge, at V = 7 the empty face).
L_E = span ḡ_E has dimension N−6, so L_E^⊥ ⊂ ℝ^{N−3} is **3-dimensional**. The facet normals x_F with F ⊇ E are exactly the extreme
rays of the dual cone K* = {y : ⟨ḡ_l, y⟩ ≥ 0 ∀l} lying in L_E^⊥, i.e. the extreme rays of the face K* ∩ L_E^⊥ of K* (dual to the face
cone(ḡ_E) of K), a pointed 3-dimensional cone. Its cross-section is a convex polygon with vertices the x_F (F ⊇ E) in cyclic order, and
consecutive vertices = 2-faces of that 3-cone = ridges of K containing cone(ḡ_E) = adjacent facets of P; so the polygon order *is* the
link order. For **any** y ∈ ℝ^{2k−1}, ⟨x_F, y⟩ = ⟨x_F, π_E y⟩ with π_E the projection to L_E^⊥, a linear functional on that 3-space; on
the affine plane of the polygon it is affine, its zero set a line, and a line cuts a convex polygon into ≤ 2 arcs. So the pattern
η_F = sign⟨x_F, y⟩ changes sign at most twice around the link of E, **for every y** (points of aff P, points at infinity, and their
negatives all included) — it is a statement about the cone K*, not about points outside the cross-section polytope. If some ⟨x_F, y⟩ = 0,
perturb y: the set of y realising η on the crossing facets is open, so a generic y exists, and its full pattern on all facets satisfies
the rule on **all** such faces E. This is exactly what Φ_LP ≤ Φ_face needs (S4). Consequence (i) (both colour classes connected) is the
monotone-path argument on the vertex set of Q = cross-section of K* where a linear functional is positive; correct, but N1 shows it is
useless as a bound. Numerically: 960 / 1,760 / 2,285 random full visibility patterns at V = 7 / 9 / 11 over 192 / 6,339 / 50,412 link
cycles, 0 patterns with > 2 changes; all links are cycles.

**Fix (wording).** Record 2 D4(ii), §3 and §5, and CLAIMS §1 say "around every codimension-2 face of P". The faces around which the
facets form a cycle are those of **codimension 2 in the boundary sphere ∂P, i.e. codimension 3 in P**: label sets E with 2k−4 = N−6
elements. The V = 9 parenthetical ("edges of the 4-polytope") and the F9 statement ("every edge of K") are correct, and so is the V = 7
reading (E = ∅, the whole polygon). Corrected statement: *for every face E of P with 2k−4 vertices, the facets containing E form a cycle
and sign⟨x_F, y⟩ changes at most twice around it, for every y ∈ ℝ^{2k−1}.*

Exact hypotheses needed for D1–D4: the planar path generic (all 3×3 minors ≠ 0 — for a vertex map this is the general position of the
4×4 minors containing C_v), and at least one crossing pair (otherwise Φ = 0 and there is no polytope; nothing is lost).

## 2. Theorem T7 (record 2 §2)

(a) H-edges in label pairs: 45 ↔ (1,3), 25 ↔ (1,4), 23 ↔ (1,5), 05 ↔ (2,4), 03 ↔ (2,5), 01 ↔ (3,5) (checked). E(P) is a cycle on the
extreme labels (D1, P a polygon; an interior label has no edge). Vertex 0 carries 01, 03, 05; a cycle uses ≤ 2 of them, so U ≤ 5; if
U = 5 the unused edge is at 0 and (same count with 05, 25, 45) at 5, so it is 05, and the five used edges 01, 03, 23, 25, 45 form the
path 1-0-3-2-5-4 through all six labels; P is that hexagon. Complete. Exhaustive check: over all cycles on subsets of {0..5} (3..6
vertices) the maximum of |E ∩ H| is 5, attained only by the hexagon (0,1,4,5,2,3) = 1-0-3-2-5-4, crossing set {13,14,15,25,35}, and the
five H-edges are consecutive on it.
(b) consecutive hexagon edges share a vertex = ridge, so D3′ gives alternation of ι along 01-03-32-25-54; D4(ii) with E = ∅ says a
realisable η extends to a pattern with ≤ 2 changes around the hexagon; η = ι on the five consecutive edges would already have 4
changes; so Σιη ≤ 3. Uses D1, D3′, D4(ii) only. ✓
(c) trivial. ✓ Hence Φ ≤ 4 and x_v ≤ 4 at every vertex of every vertex map on ∂C(7,4) (my own 4D x_v agrees with the 2D sum on
960 random vertices, and Theorem C at V = 7 gives (U, Φ, x_v) = (4,4,4) at all seven vertices).

Numerics (own): 6,000 random paths: (U,Φ) ∈ {(0,0),(1,1),(2,2),(3,3),(4,2),(4,4)}, Φ = 4 only at U = 4; two-arc ⟺ LP-realisable on
all 1,616 patterns of paths with U ≥ 3 (1,550 both true, 66 both false, no mixed case). Own climbs: 400 climbs, max U = 5 (never 6),
278 U = 5 paths, all with crossing set {13,14,15,25,35}, ι alternating along the five consecutive edges (278/278, both signs occur:
145 / 133), Φ_LP = 3 on all; Farkas certificates for η = ι supported on {14,15,25,35} (189) or {13,14,15,25} (89) — as in remark (2).
The 13 stored P352 U = 5 paths give the same values with my code.

## 3. V = 9 tests (record 2 §4)

Own loader of the stored maps (data files only), own projection, own Φ_LP (LP over patterns), Φ_conn (brute force over 2¹⁹ colourings
sorted by score, connectivity by bitmask BFS), Φ_face (vectorised over 2^{f−1} patterns and all edge cycles).
- The package's "117 stored vertices" are 13 maps × 9, but 4 of the 13 maps are byte-identical copies of others (s1 = s1_or =
  selected 9:2; p343_nearext = selected 9:0; referee own_flat = selected 9:1): **9 distinct maps, 81 distinct vertices**; the "56 with
  U ≥ 8" are 40 distinct ones.
- **N1 reproduced**: at p343_V9_nearext v5 (= selected 9:0 v5): U = 13, Φ_LP = 7, Φ_face = 7, **Φ_conn = 11**, f = 20, x_v(4D) = 7.
- **N2 reproduced**: (U, Φ_LP, Φ_face) over the 56 vertices with U ≥ 8: (8,6,6)×23, (8,8,8)×4, (9,7,7)×4, (9,9,9)×19, (10,6,6)×4,
  (13,7,7)×2 — identical to `logs/p353_run_face.log`; Φ_face = Φ_LP at all 117 vertices (also for U < 8); max Φ_LP = 9 = max |x_v|.
- Φ_conn > Φ_LP: with U ≥ 8 at 14 of the 117 (= 12 further besides the two U = 13 copies: (8,6,8)×8, (10,6,8)×4), plus 2 with U < 8
  (p350redo v2: (6,4,6), v4: (4,2,4)); after removing duplicate maps: 7 vertices, i.e. 6 further. The record's "11 further vertices"
  matches none of these counts — **replace by "12 further vertices with U ≥ 8 (14 over all U; 6 among distinct maps)"**.
- Climbed data (the authors' json files, data only): 1,189 entries, 1,127 with U ≥ 9 and both values computed; Φ_face ≤ 9 throughout;
  Φ_LP ≠ Φ_face in **38** entries, but their types are (9,5,7)×34, (10,6,8)×1, (8,6,8)×2 **and (9,7,9)×1** — the record's list
  "{(9,5,7), (10,6,8), (8,6,8)}" misses (9,7,9). The 24 stored `neq` examples recompute identically with my code. "Φ = 9 only at U = 9"
  and "U ≥ 11 ⇒ Φ_LP = Φ_face ≤ 7" hold in that data. The record's 26,620 / 1,500 path counts and the 750/54/191 adjacency counts
  are session numbers; the shipped reruns show 10,995 paths (V = 9) and 571/6/43 adjacent pairs — consistent, not identical.

## 4. P354 (record 3)

**(a) Sphere enumeration — own method.** Backtracking: WLOG the facet 0123 is present; repeatedly close the lexicographically smallest
open triangle with every admissible vertex (no triangle in > 2 facets, f ≤ C(n,2) − n = f_1 − f_0 for a manifold); a closed strongly
connected pseudomanifold containing 0123 is reached exactly once (a proper closed subcomplex would contradict strong connectivity).
Keep those using all n vertices whose edge links are single cycles and whose vertex links are connected closed surfaces of χ = 2
(⟹ closed 3-manifold). Isomorphism classes by orbits under S_n (all n! relabellings). Then **each class is reduced to ∂Δ⁴ by bistellar
flips** (own best-first search, ≤ 9 vertices), which certifies it is a PL 3-sphere without appeal to the literature.
Result: labelled closed pseudomanifolds containing 0123: 1 / 16 / 807 / 362,272 (n = 5..8); of these, 3-manifolds on all n vertices:
1 / 14 / 762 / 131,376; **isomorphism classes 1 / 2 / 5 / 39**, all 47 flip-reducible to ∂Δ⁴; facet counts at n = 8: f = 14:3, 15:5, 16:8,
17:8, 18:6, 19:5, 20:4 (four neighbourly ones = 3 polytopal + the Brückner sphere); |Aut| = 8!/orbit as listed in `out/spheres_own.json`.
The 47 canonical forms coincide exactly with those of the package's `spheres.json` (no duplicates there). So the literature counts
(1, 2, 5, 39 — Barnette; Grünbaum–Sreedharan 37 polytopal + Barnette's and Brückner's non-polytopal spheres) are reproduced by an
exhaustive method; note the package's flip walk by itself has no completeness guarantee (a cap of 9 vertices on a random walk is not a
certificate) — its "certificate" is the match with the known counts, now independently established. Vertex counts: Gale polytopes of
random V = 9 paths with a crossing have 5, 6, 7, 8 vertices in 36 / 95 / 132 / 89 of 352 cases (second sample 41/130/138/91), never
fewer than 5 (impossible: P is 4-dimensional), so every n ∈ {5,…,8} is needed and n = 4 does not arise.

**(b) Own Φ_face for every labelling.** Own coherent orientation (ridge rule o(F′) = −o(F)(−1)^{#(R<u)+#(R<u′)}, verified on every
ridge of all 47 spheres), ι_F(L) = o(F)·parity of the label sequence in vertex order, H-facets by label set, feasible patterns = all
2^{f−1} colourings with ≤ 2 changes around every edge cycle, Φ_face = max |pattern·w|. Over all **1,821,120** labellings:
**max Φ_face = 9, attained only on the sphere ≅ C(8,4) (|Aut| = 16), by 48 labellings forming 3 labelled facet sets, all with U = 9**;
every other sphere has max ≤ 8 (the other three neighbourly spheres: 8, 8, 8). Labellings with U ≥ 10: **864**, (U, Φ_face) =
(10,6)×672, (10,8)×56, (11,5)×50, (11,7)×50, (12,6)×20, (13,7)×16, **max 8**; max U = 13. The full (U, Φ_face) histogram is in
`out/f9_own.log`; per sphere, (max Φ_face, max U, #Φ = 9, f, #labellings) agree with `runF9all.jsonl` for all 47 spheres (matched by
canonical form, since my numbering differs). Φ_face ≤ U always (checked). **F9 holds.**

**(c) Extremal types.** The three extremal labelled facet sets are printed in `out/f9_own.log`; one of them is the standard Gale-evenness
C(8,4) on labels 0..7. Theorem C at V = 9 (closed form, my own 4D → 2D projection → Gale polytope) gives a labelled facet set that is one of
the three **at every vertex v = 0..8** (U = 9, 20 facets each). ✓

**(d) The chain S4, link by link.**
1. Vertex map in general position, vertex v ⟹ generic planar path g_0..g_7 (batch 4, assumed; convention re-checked: my 2D sum equals my
   4D x_v on 960 random vertices at V = 7, 9) and x_v = Σ_{crossing} ι·sign ℓ(h) ≤ Φ_LP.
2. If no pair crosses, x_v = 0. Otherwise (D1) P is a simplicial 4-polytope with 5..8 vertices labelled injectively by Gale indices
   ⊂ {0..7}; ∂P is a polytopal, hence PL, 3-sphere, so it is one of the 47 (my enumeration is exhaustive over all simplicial 3-spheres,
   a superset). Checked on 400 random + 117 stored vertices: the facet complex is always one of the 47 (canonical form).
3. Crossing pairs = H-facets (D1), and U = number of H-facets of the labelled sphere (checked 400/400).
4. ι_F = −sign(c)·o(F) (D3) and o is a coherent orientation of ∂P (the D3′ identity is exactly the coherence condition), so ι equals
   the combinatorial "orientation of the sorted facet" up to one global sign per path (checked 400/400 random, 117/117 stored). F9
   maximises |·|, so the global sign is immaterial.
5. A realisable η on the crossing facets comes from a y (D4); a generic such y exists; its full pattern on all facets obeys the ≤ 2 rule
   around every edge of P (D4(ii), valid for every y, all edges, all facets). Hence Φ_LP ≤ Φ_face(labelled sphere) ≤ 9 (F9). Checked
   Φ_LP ≤ Φ_face on 400 random + 117 stored vertices, and geometric Φ_face (from normals) = combinatorial Φ_face (from the sphere) on all.
6. Therefore x_v ≤ 9 = k² for every vertex of every vertex map on ∂C(9,4) in general position: **R1\* at V = 9**. Equality forces
   Φ_face = 9, i.e. P ≅ C(8,4) with one of the three labellings and U = 9 (as record 3 says).
No link uses anything beyond D1–D4, F9 and the batch-4 reformulation; the enumeration over all 3-spheres (not only polytopal) and all
labellings is a harmless superset.

## 5. P352-prep (record 1)

Shipped scripts rerun as oracles (30 s each, seeds 4242/4243): 29,606 paths, (U,Φ) = (0,0) 21,585, (1,1) 3,791, (2,2) 3,328, (3,3) 754,
(4,2) 143, (4,4) 2, (5,3) 3; U = 5 type unique with both ι signs; 102 climbs, max U = 5, Φ = 3 there, certificate support
{14,15,25,35} in the printed example. `v7probe_s3521.json` contains n = 191,622 with exactly the histogram quoted. "319 climbs" is not
recorded in the json (only exemplars) — unverifiable, not contradicted. Consistent with T7 in every respect.

## 6. Logic and scope — what is proved, what is evidence

**Proved (this batch, given the batch-4 reformulation and lemmas L1, L2):**
- The Gale-dual dictionary D1, D2, D3, D3′, D4 (with (i) and (ii)) for every odd V, generic path, ≥ 1 crossing pair — with the
  "codimension" wording fixed as above.
- **R1\* at V = 7** (hand proof T7) and **R1\* at V = 9** (F9 by exhaustive computation, independently reproduced here with own sphere
  enumeration and own Φ_face), hence x_v ≤ k² at every vertex for V = 7 and V = 9, and (with L1, L2, as CLAIMS §0 states) whatever the
  project derives from R1\* at those V.
- F9 as a combinatorial theorem about all labelled simplicial 3-spheres on ≤ 8 vertices (max exactly 9, extremal case ≅ C(8,4)).

**Evidence only (scope stated):**
- Φ_face = Φ_LP on the 9 distinct stored maps and Φ_face ≤ 9 on ~1,190 climbed paths; Φ_face is a strict relaxation (38 cases).
- Anything about V ≥ 11 (per-codim-2 rule as a bound; Φ_face ≤ k²): untested.

**Overstatements / corrections (small):** record 2 §4 "11 further vertices" and the mismatch type list (missing (9,7,9)); "117 stored
vertices" are 81 distinct; "codimension-2 face of P" wording; record 3 §1 calls the count match a "completeness certificate" — it is a
consistency check, the certificate is now this review's exhaustive enumeration. Record 3's headline "R1\* holds at V = 9 (modulo the
unreviewed P353 dictionary)" is correctly hedged and the hedge can now be removed.

---

## Requested explicit statements (CLAIMS §5)

**(a) Wrong numbers.** Record 2 §4: "Φ_conn > Φ_LP at 11 further vertices" → 12 further vertices with U ≥ 8 among the 117 as stored
(14 over all U; 6 further among the 81 distinct vertices). Record 2 §4: the 38 mismatches are of types (9,5,7)×34, (8,6,8)×2,
(10,6,8)×1, (9,7,9)×1 — add (9,7,9). Record 2 §4 / CLAIMS §3: "117 stored vertices" = 13 maps of which 4 are duplicates (9 distinct
maps, 81 distinct vertices; 40 distinct with U ≥ 8). All other numbers I could reproduce are correct: 4,013; 307; 26,620 (session,
rerun 10,995); 191,622 and its histogram; 1,821,120; 864 and its histogram; 48 / 3 / U = 9; 1, 2, 5, 39; 20 facets; 15 H-sets; 2k²−k, k².

**(b) D1–D4.** All correct as stated, with own derivations in §1. D4(ii) needs the wording fix ("faces of P with 2k−4 vertices", not
"codimension-2 faces of P"); its content holds for every y ∈ ℝ^{2k−1} (facets of the cone), not only for points outside P. Hypotheses:
generic path (all 3×3 minors ≠ 0) and at least one crossing pair; Ḡ any basis of ker G (c is basis-dependent, ι is not).

**(c) T7** is complete and correct; (a) is also verified exhaustively; (b) uses only D1, D3′, D4(ii).

**(d) P354.** The enumeration is complete and correct: my independent exhaustive enumeration (backtracking over closed pseudomanifolds,
manifold test, flip-reduction to ∂Δ⁴) gives the same 47 spheres (1, 2, 5, 39), and my own Φ_face over all 1,821,120 labellings gives max 9
only on C(8,4) (48 labellings, 3 labelled types, U = 9), max 8 for U ≥ 10. With the chain S4 verified link by link, **R1\* at V = 9 is
proved** (given the batch-4 reformulation).

**(e) Quotable.**
- PROVED: D1–D4 (all odd V); T7 = R1\* at V = 7; F9 and hence R1\* at V = 9; "equality at V = 9 only for P ≅ C(8,4) with one of three
  labellings, U = 9"; Φ_face ≤ k² is exact-or-relaxation statement at V = 7 (exact) and V = 9 (relaxation that still gives k²).
- EVIDENCE: Φ_face = Φ_LP on the stored V = 9 vertices (9 distinct maps); 38 strict relaxations in ~1,190 climbed paths; U ≤ 13 at V = 9
  (this one is actually proved by the enumeration: max U over all labelled spheres is 13).
- MUST NOT be quoted: Φ_conn ≤ k² or "connectivity suffices" (false, N1); the per-codim-2 rule as a bound for any V ≥ 11; F9's general-V
  analogue; the flip walk as a completeness proof on its own.

Suggested next step: the V = 11 test of the rule (P a 6-polytope on ≤ 10 vertices; Φ_face needs an ILP/backtracking maximiser, and the
simplicial 5-spheres on ≤ 10 vertices are not enumerable the same way — go through Gale polytopes of climbed paths first, as record 2 §6
suggests), and in the write-up adopt the corrected wording of D4(ii).
