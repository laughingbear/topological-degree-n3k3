# Cold review of the twentieth addendum write-up (`n4-same-sign/README.md`, 2026-12-07)

Referee: Claude Fable 5.1, fresh session, no sight of how the material was produced. Package `addendum20-review-2026-12-07.zip`
(SHA256SUMS verified, all 14 files OK). Environment: Linux, Python 3.13.18, python-sat 1.9.dev26 (CaDiCaL 1.5.3),
networkx 3.7, numpy 2.5.3, mpmath 1.4.1 (installed for 40-digit checks). My scripts and their outputs are in
`referee-addendum20-2026-12-07.zip` (`ref_common.py`, `check_*.py`, `out/`, `rerun/`).

## Verdict table

| Item | Verdict | One line |
|---|---|---|
| A1 Lemma 20.1 (fold lemma) | **CONFIRMED WITH FIXES** | Proof correct, orientation claim checked against the coherence rule (by hand and on 2,000+ adjacent pairs). The "general position" clause in section 2 is vacuous for maps as defined (all 4×4 minors nonzero), and the perturbation sentence is unnecessary; reword. |
| A2 Lemma 20.2 (edge lemma) | **WRONG as stated, proof CONFIRMED for the intended case** | "not cyclically adjacent, so that the link of xy is the 4-cycle" is false at cyclic distance 2: the link is a triangle (3 facets), for every V. Fix: "at cyclic distance at least 3". Turning-sign claim, winding argument, chirotope remark and k-wedge lemma all correct. The king-graph application is unaffected (the distance-2 diagonals are the triangle-sharing boundary pairs). |
| A3 King's graph | **CONFIRMED** | All adjacency facts checked by my own code for V = 5..30, every boundary case; the only triangle-sharing "diagonal" pairs are (i, i+2)–(i+1, i+3). |
| A4 Lemma 20.3a | **CONFIRMED** (one wording nit) | Clique cover and independent set both verified to have size T(b) for V = 5..30; α by my own branch-and-bound = T(b) for V ≤ 15. Say what happens to the last (unpaired) row at odd V. |
| A5 Proposition 20.5 | **CONFIRMED WITH FIXES** | Steps 1–5 correct. Two fixes: (i) the rotation reduction rests on a finite check (V = 6..15) but is used for all even V — it follows in one line from the facet-sign convention (or Lemma B of n4-linking), or can be dropped altogether, because with s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}) the wrap-around position needs no special treatment; (ii) the proof uses that the Theorem C map has *all* 4×4 minors nonzero (steps 3, 5), which Theorem C as published only states for facet minors; a one-line proof is available (below) and should be added. |
| A6 Theorem 20.4 | **CONFIRMED** | = Theorem 20.3 + Theorem C + Proposition 20.5. deg = M_4(v) holds for every map, no general-position hypothesis needed. |
| B Faithfulness | **CONFIRMED** with three small attributions/wordings to fix | Every claim traces to a proof, a shipped log or a cited document; see list. |
| C Novelty / arithmetic | **CONFIRMED** | ⌊(V²−5V+2)/8⌋ = D(V) + ⌊(V−6)/8⌋ at even V (checked 5 ≤ V ≤ 60); excess 1 for 14 ≤ V ≤ 20, 2 for 22 ≤ V ≤ 28. V ≤ 15 known / V ≥ 16 open is what the cited READMEs say. |
| D Reproduction | **CONFIRMED** | All four commands reproduce the shipped logs byte for byte (modulo timing lines). |
| E Presentation | fixes listed in section 6 | including the AI-disclosure paragraph. |

Nothing in the mathematics is wrong beyond the hypothesis of Lemma 20.2; the theorem stands. Details follow.

---

## 1. A1 — Lemma 20.1

**Statement and degree identity.** Section 2 says: "For a map in general position (−C_v on no hyperplane spanned by three
other vectors), u = −C_v is a regular value", and adds "(Every map with all 4×4 minors nonzero can be perturbed into general
position without changing its degree.)". With the seventh addendum's definition of a map (all 4×4 minors nonzero, which the
README adopts), −C_v lies on the hyperplane span(C_a, C_b, C_c) iff det(C_a, C_b, C_c, C_v) = 0, which never happens. So
the "general position" condition is automatic, and the perturbation remark fixes a problem that does not exist. What the
degree formula actually needs is that −C_v is not in the *cone* of any triangle of K: for triangles avoiding v this is the
minor condition; for triangles containing v it is the "coordinate −1" argument already in the text. (The king-bound
reviewer's remark about perturbation concerned maps where only facet minors are assumed nonzero, as in n4-bounds; that is
not the README's setting.) My check: M_4(v) equals the regular-value count at a random y for every v on C(6..10,4) and on
23 neighbourly 10-spheres, random integer maps, exact arithmetic (`check_fold_and_arith.py`, 0 mismatches).

**Orientation claim.** "s_G = s_{G′} exactly when ℓ(C_p) and ℓ(C_q) have opposite signs." Checked against the coherence
rule o_{G′} = −(−1)^{a+b} o_G of the published addenda (n4-neighbourly §1, n4-linking Lemma B): write the oriented facet
as ε′_G[t₁,t₂,t₃,p]; then s_G = ε′_G · sign det(C_T, C_p), T receives −ε′_G[T] from G and −ε′_{G′}[T] from G′, coherence
forces ε′_G = −ε′_{G′}, and det(C_T, ·) is a nonzero multiple of ℓ. Hence s_G s_{G′} = −sign ℓ(C_p) · sign ℓ(C_q), as
claimed. Verified on every adjacent pair of every sphere tested (2,000+ pairs, 0 failures).

**Rest of the proof.** ℓ(−C_v) = a_p ℓ(C_p) = b_q ℓ(C_q) with a_p, b_q > 0, and ℓ(C_p) ≠ 0 since det C_G ≠ 0. Correct.
Conclusion |deg| ≤ min_v α correct (positive sinks pairwise non-adjacent gives deg ≤ α; negative ones give −deg ≤ α).
The attribution "the argument of Lemma W ... applied to K − st(v)" is fair. "3-ball" is true (complement of an open star in
a PL 3-sphere) but unused; harmless.

**Consequences paragraph.** α(C(V,4) − st(0)) = 3, 4, 7, 9, 13, 16, 21 for V = 7..13 reproduced with my own
branch-and-bound (`check_alpha_cyclic.py`); min_v α = 8 on 73 and 9 on 74, 943 and the distribution 3,157 / 383
reproduced by the shipped script; 3157/3540 = 89.2 %. "about F/3" is loose (α/F runs from 0.21 at V = 7 to 0.32 at V = 13);
consider "between F/5 and F/3".

Verdict: CONFIRMED WITH FIXES (wording, section 6 items 2–3).

## 2. A2 — Lemma 20.2

**The hypothesis is wrong at distance 2.** For x, y at cyclic distance 2 (y = x+2) the facets containing {x, y} are
{x−1, x, x+1, x+2}, {x−1, x, x+2, x+3}, {x, x+1, x+2, x+3}: three facets, link = the triangle {x−1, x+1, x+3}; the fourth
facet in the README's list, {x, x+1, y−1, y}, degenerates because y−1 = x+1. The seventh addendum §1 says this itself
("a triangle at cyclic distance 2, a 4-gon at distance ≥ 3"). My enumeration for V = 5..13 (`check_edge_lemma.py` (1)):
distance 1 → V−2 facets, distance 2 → 3 facets, distance ≥ 3 → 4 facets, no exceptions. So

> old: "Let x, y be vertices that are not cyclically adjacent, so that the link of the edge xy is the 4-cycle on x−1, x+1, y−1, y+1"
> new: "Let x, y be vertices at cyclic distance at least 3, so that the link of the edge xy is the 4-cycle on x−1, x+1, y−1, y+1"

The *conclusion* also holds at distance 2 (three positive facets, total turning in (0, 3π), winding number 1 — the k = 3 case
of the k-wedge lemma), but the text as written claims a 4-cycle that is not there. **The king bound is unaffected**: the
only diagonal pairs around a distance-2 edge are (i, i+2), (i+1, i+3), which share a triangle and are handled by Lemma 20.1
(the "staircase boundary" sentence). Every diagonal pair that is sent to Lemma 20.2 is around an edge of distance ≥ 3
(verified for V = 5..30, see A3).

**Turning-sign claim.** "the four facet signs are (up to one common sign) the signs det(w_p, w_q) of the four consecutive
steps of the closed link polygon (x−1, y−1, x+1, y+1)". By hand, with s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}) and the
quotient basis normalised by det(C_x, C_y, e_a, e_b) > 0: s(A−B−) = −det(w_{x−1}, w_{y−1}), s(A+B−) = −det(w_{y−1}, w_{x+1}),
s(A+B+) = −det(w_{x+1}, w_{y+1}), s(A−B+) = −det(w_{y+1}, w_{x−1}) (the permutations moving x, y to the front are a 4-cycle,
a 3-cycle, a 3-cycle and a transposition). All four carry the same sign −1 relative to the steps, so the claim is right;
the common sign depends on the basis of ℝ⁴/span(C_x, C_y), which is why "up to one common sign" is the correct phrasing.
Numerically: 2,100 edges on random exact integer maps, 0 exceptions, common sign always −1 (`check_edge_lemma.py` (2)).
The same local computation shows the general fact behind it: around any edge of any oriented simplicial 3-sphere the
facets (x, y, p_m, p_{m+1}) have a common ε′, because coherence across {x, y, p_{m+1}} gives ε′_G = ε′_{G′} (p_m at slot 3,
p_{m+2} at slot 4). That is what makes the k-wedge lemma valid on every 3-sphere, not only on C(V,4).

**Winding argument.** Correct: four consecutive sectors of angles in (0, π) summing to 2π·(winding number) ∈ (0, 4π),
hence 2π; the open sectors are pairwise disjoint; −w_v ≠ 0 since −C_v ∉ span(C_x, C_y) (a minor). The sink condition gives
−w_v in the open sector (coefficients of C_p, C_q positive). "Only −C_v ∉ span(C_x, C_y) is used" — plus the facet minors
being nonzero (consecutive w's independent); say "besides the facet minors".

**Edge lemma on real maps** (not in the shipped code, which tests the relaxation): 11,100 (edge, v) pairs on exact integer
maps, V = 7..10: with all four facets positive, never two sinks; double sinks occur with 1, 2 and 3 negative facets
(73 / 494 / 75 cases). **k-wedge lemma**: 2,180 (all-positive edge, v) pairs, k = 3, 4: never more than ⌊(k−1)/2⌋ = 1.

**Chirotope remark.** Correct: the 3-term GP relations with σ = {x, y} are exactly the rank-2 3-term relations of
χ′(p, q) := χ(x, y, p, q); for a uniform χ′ these imply all chirotope axioms (Björner et al., Thm 3.6.2), and rank-2 uniform
chirotopes are realisable (a cyclic order of signed vectors). Exhaustive solver-free check on 5 elements
(`check_rank2.py`): 384 of 1,024 sign functions satisfy rank-2 GP; two opposite sinks with equal-sign sink facets occur
only with other-two patterns (−,−): 16, (−,+): 4, (+,−): 4, never (+,+) — identical to the king-bound reviewer's count.
The remark "with one or two negative facets around the edge, two opposite sinks occur, already for real 7-point
configurations (reviewer)" is correctly attributed (king-bound report R2(b)).

Verdict: proof CONFIRMED for distance ≥ 3; statement WRONG at distance 2 → fix the hypothesis (one phrase).

## 3. A3 — The king's graph

`check_king.py`, V = 5..30, own code, no networkx: cells of D_0 are exactly {(i, j) : 1 ≤ i, i+2 ≤ j ≤ V−2}, rows of
length V−3−i ending at j = V−2. Every horizontal and vertical pair shares a triangle. Every diagonal pair (i, j), (i+1, j+1)
and anti-diagonal pair (i, j), (i+1, j−1) either shares a triangle — this happens exactly for (i, i+2), (i+1, i+3) — or
meets in the edge {i+1, j+1} resp. {i+1, j}, of cyclic distance ≥ 3 (both ways round: j − i ≤ V−3 so V − (j−i) ≥ 3),
whose four facets are all cells of D_0. Boundary cases: j = V−2 has no diagonal partner; i = 1 is unremarkable;
anti-diagonal pairs exist only for j ≥ i+3 and then the full 2×2 block exists. Counts per V in `out/check_king.txt`.
One remark on the text: "Two diagonal neighbours (i, j), (i+1, j+1), or (i, j+1), (i+1, j), are opposite facets around
the edge {i+1, j+1}" is right for both types as written (for the anti-diagonal pair written (i, j+1), (i+1, j) the common
edge is indeed {i+1, j+1}). CONFIRMED.

## 4. A4 — Lemma 20.3a

Upper bound: rows (1, 2), (3, 4), … have lengths (L, L−1) with L = V−4, V−6, …; the column pairs from the right are
2×2 squares (cliques), truncated to 2×1 or 1×1 at the left end; ⌈L/2⌉ cliques per row pair; Σ ⌈L/2⌉ = b + (b−1) + … + 1
= T(b) for both parities (odd V: L odd, ⌈L/2⌉ = (L+1)/2 from b down to 1, the last "pair" being the single row of length 1;
even V: L even from 2b down to 2). Lower bound: every other cell of every other row, Σ ⌈L/2⌉ again, pairwise
non-adjacent. Both verified for V = 5..30 (cover is a clique cover of all cells with T(b) members, the set is independent
of size T(b)); exact α by branch-and-bound = T(b) for V ≤ 15 (3, 3, 6, 6, 10, 10, 15, 15, 21, 21, 28 for V = 5..15).
Nit: at odd V the row V−4 (length 1) has no partner; "rows i and i+1 (i = 1, 3, 5, …)" should say "(the last row alone
when V is odd)". CONFIRMED.

## 5. A5 — Proposition 20.5

**Rotation invariance.** C_i = (−1)^i (cos t_i, sin t_i, cos 3t_i, sin 3t_i), t_i = πi/V′, V′ = 2m+1. Then
C_{i+1} = −R C_i with R the rotation by π/V′ and 3π/V′, also for i = V′−1 (C_{V′} = (−1)^{V′}(−1, 0, −1, 0) = C_0 since
V′ is odd), det(−R) = +1; checked to 10⁻⁴⁰ for V′ = 5..29 (`check_theoremC_and_insertion.py` (1)). Correct.

**Wrap-around reduction.** The text justifies "the label rotation i ↦ i+1 is an orientation-preserving automorphism of the
boundary of C(V,4)" by "(checked V = 6..15, check 5)". Proposition 20.5 is claimed for every even V, so as written its
proof for V ≥ 16 rests on an unproved finite check. The fact is however immediate and needs no check: with the convention
the README adopts (seventh addendum §1 = n4-linking Lemma B), s_{F_ij}(C) = sign det(C_i, C_{i+1}, C_j, C_{j+1}) with the
cycle edges in cyclic order, so s_{F_ij}(C∘rot) = sign det(C_{i+1}, C_{i+2}, C_{j+1}, C_{j+2}) = s_{F_{i+1,j+1}}(C), no sign at
all (also when an edge is (V−1, 0): the two edges may be listed in either order, Lemma B). Verified on 5,600 facets of
random maps, V = 5..20, both parities (part (2)). The reduction itself is right: applying S = (−R)^{−1} to all vectors
(det S = +1) and shifting the labels of C(V,4) turns the insertion between V′−1 and 0 into the insertion between V′−2 and
V′−1, with g ↦ Sg.

Better: **the reduction is not needed.** With s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}) nothing in steps 1–3 depends on
sorted labels: step 1 is literally the same determinant; step 2 reads det(C_j, C_N, C_k, C_{k+1}) = ½ det(C_j, C_{j+1}, C_k,
C_{k+1}) + O(δ) and det(C_N, C_{j+1}, C_k, C_{k+1}) likewise; step 3 reads det(C_{j−1}, C_j, C_N, C_{j+1}) = δ f_1(g) and
det(C_j, C_N, C_{j+1}, C_{j+2}) = δ f_2(g), exactly as displayed. These hold verbatim for j = V′−1 (j+1 = 0). The
reviewer's wrap-around concern (samesign report, step 2) was about the sorted-determinant-times-ε convention of the
code, not about the published convention. I ran the proof's construction for every j including the wrap-around, with g
taken from the open cone {f_1 > 0, f_2 > 0} (not at random) and δ = min|old minor|/100, in 40-digit arithmetic, V′ = 5..29:
all facets +1, all 4×4 minors nonzero, M_4(v) = D(V) at every vertex, regular-value degree at a random y = D(V), and
the two step-3 determinants equal δf_1(g), δf_2(g) to 10⁻³⁰ (part (3); 0 failures in 221 insertions — V′ = 29 included,
see `out/`). Control: g with f_1 > 0 > f_2 gives exactly one negative facet, {j, N, j+1, j+2} (part (4)), so the cone is
exactly what is needed.

Recommended wording: either delete the sentence "and rotation-invariant: … check 5). So it is enough to insert between
j and j+1 with 1 ≤ j ≤ V′−2." and let j run over all of 0..V′−1 (indices mod V′), noting "(with the facet-sign
convention of §1, nothing below depends on the position of the inserted label, so the wrap-around position j = V′−1 is
not special)"; or keep the reduction and replace "(checked V = 6..15, …)" by "(immediate from s_G = sign det(C_i, C_{i+1},
C_j, C_{j+1}): the rotation sends the tuple (i, i+1, j, j+1) to the tuple of F_{i+1,j+1}; n4-linking Lemma B)". The
step-1 parenthetical "(Orientation: the facets common to both boundaries share their triangle adjacencies, …)" can then
go too: with this convention the sign of a common facet is literally the same determinant. If it is kept, note that
"fixed by the old map having s = +1" only fixes the global sign up to a reflection of ℝ⁴, which is harmless because a
reflection sends (all s = −1, deg = −D) to (all s = +1, deg = +D).

**General position of the Theorem C map (gap to close in one line).** Steps 3 and 5 use that the old map has all 4×4
minors nonzero ("{j−1, j, j+1, j+2} is a facet" is fine, but step 5's "all minors involving C_N" tacitly needs the old
minors too, and the definition of a map requires it). Theorem C in n4-bounds only asserts same sign and the degree, and
the n4-bounds definition of a vertex map asks only for facet minors; the same-sign reviewer checked min |det| > 0 for
V′ ≤ 29 and called it "the only input". It is true for every odd V′, by a formula worth putting in the README:
C_i is the point of the symmetric moment curve at angle s_i = πi(V′+1)/V′ = 2πi(m+1)/V′ (since (−1)^i cos kt = cos(kt + πi)
for odd k), i.e. the V′ points at the V′-th roots of unity, and for four points at angles s_a, s_b, s_c, s_d

  det(C_a, C_b, C_c, C_d) = 16 · Π_{p<q} sin(s_q − s_p)

(write cos, sin through z = e^{is}, z̄ = 1/z: the real determinant is −¼ det[z, z̄, z³, z̄³] = −¼ Π z_k^{−3} · det[1, z², z⁴, z⁶]
= −¼ Π z_k^{−3} Π_{p<q}(z_q² − z_p²), and z_q² − z_p² = 2i z_p z_q sin(s_q − s_p)). The constant 16 was confirmed numerically on
every 4-set for V′ = 5..29 (part (1), ratio 16.000000000000). A minor vanishes iff two of the angles differ by a
multiple of π, impossible for distinct V′-th roots of unity with V′ odd. So the Theorem C map is in general position
for every odd V′, and min |det| = 16 · Π sin over the four closest points ≈ 16 (2π/V′)⁶ · … explains the margins in
check 2 (0.78 at V′ = 7, 3.0·10⁻⁴ at V′ = 29).

**Steps 1–5 otherwise.** Step 1 correct. Step 2: the expansions are right and the list of facets through N is complete
(every facet through N pairs the edge (j, N) or (N, j+1) with a disjoint old edge, or is one of the two step-3 facets).
Step 3: exact (not first order), kernels differ by the facet minor, surjectivity onto ℝ², open cone; the order "fix g,
then δ" is stated. Step 4: the insertion lemma applies; the direct argument is right (y off finitely many hyperplanes,
the two sub-cones tile the old cone at δ = 0 with y in exactly one of them when it is in the old one, the step-3 cones are
closed 3-dimensional sets not containing y, all memberships are open conditions in δ; and the new facet signs equal the
old ones by steps 1–2, which the argument needs and has). Step 5: for the minors whose zeroth-order term vanishes
(those of the form {N, j, j+1, c}, or accidental cancellations) generic g off finitely many hyperplanes suffices for every
δ > 0; the others need δ small — consistent with "fix g first". D(V′) = D(V) for even V = V′+1. V = 6 covered (V′ = 5,
j = 1..3 interior; all j in my run). CONFIRMED WITH FIXES.

## 6. A6 — Theorem 20.4

Upper bound: Theorem 20.3 gives, for a same-sign map and any v, deg = M_4(v) = #sinks of v ≤ α(king's graph) = T(b) =
D(V) (Lemma 20.1 for h/v pairs, Lemma 20.2 for diagonal pairs, both at the chirotope level, so the relaxation version
holds). Lower bound: Theorem C at odd V (if its map had all s = −1 and deg = −D(V) under the convention, a reflection of
ℝ⁴ fixes that; my run shows s = +1 and M_4 = +D(V′) directly for V′ ≤ 29), Proposition 20.5 at even V. "deg = M_4(v) for
real maps in general position": as in A1, every map is in general position in the README's sense; drop the qualifier.
V = 5, 6 work (D_0 has 1 resp. 3 cells, α = 1 = T(1) = D). CONFIRMED.

## 7. B — Faithfulness and scope

Every claim traced:
- §1 "Theorem S gives ⌊(V²−5V+2)/8⌋": n4-depth-law §3 ✓. "SAT computation … V ≤ 19": n4-depth-law §3 ✓ (that addendum
  says the referee's programs are not included; so this is cited, not reproducible — fine for a "what was known" line).
- §1 "known for V ≤ 15": n4-sparse-and-V14 §4 (Theorem M14 and "D(V) is the exact maximum on C(V,4) for every V ≤ 15") ✓.
  "open for V ≥ 16": that README §7 lists V = 16, 17 as "computed but not reviewed: 21, 28" (= D(16), D(17)). Suggest
  "(computed but not reviewed at V = 16, 17: n4-sparse-and-V14 §7)".
- §2 numbers: `logs/fold_alpha.log` ✓ (reproduced); 89 % ✓. Reviewer remarks: fold report §1 remarks 1–2 and Literature ✓.
- §3 "the reviewer checked every case": king report R3 ✓. "real 7-point configurations (reviewer)": R2(b) ✓.
  "Two independent computations … V = 7..15": script (V = 7..14) + reviewer's branch-and-bound (V = 7..15) ✓; now a
  third (mine, V = 5..30). "attained in the relaxation … V = 9..12; reviewer": R4 ✓ (not in any shipped script — the
  README says so by citing the report; fine).
- §4 Checks: 216 = Σ_{V′=7,9,…,29} V′ ✓; log ✓. "checks steps 1–2 exactly at δ = 0": the script uses floating-point
  determinants with tolerance 10⁻⁹; "exactly" refers to δ = 0, not to the arithmetic — write "at δ = 0 exactly (floating
  point)". "within a factor about 5": smallest zeroth-order facet |det| 1.49·10⁻⁴ at V = 30 vs perturbation ≤ δ·(√2)³ ≈
  2.8·10⁻⁵, factor 5.3 ✓.
- §5(a) "(logs/p229_edge_king.log)": the log shows the relaxation SAT counts (228 each for the three mixed patterns); the
  *real* witnesses are the reviewer's (R2(b)) — cite both.
- §6 table: 228 = 2·3·(5+8+11+14) ✓; timings ✓ (8 s, 7.5 s, 0.4 s, 19 s here; "~30 s" for fold_alpha is fine).
- §7: "the proof of Lemma 20.2 given here and the elementary degree argument in step 4 … are the reviewers'" ✓ (R2(c);
  samesign report step 4). Not mentioned there but in `referee/README.md`: the wrap-around-via-rotation fix is the
  samesign reviewer's; the chirotope-level remark on Lemma 20.1 (credited in §2) is the fold reviewer's; the
  "general position / per-vertex" remarks and the R4 relaxation tightness are the king-bound reviewer's.
- Nothing in the README is claimed that is neither proved, logged, nor cited. One thing proved only by citation to a
  finite check: the rotation automorphism for all V (A5) — fix as above.

## 8. C — Novelty statements and arithmetic

Arithmetic (`check_fold_and_arith.py` (C)): for 5 ≤ V ≤ 60, ⌊((V+1)b − (V−3))/4⌋ = ⌊(V²−5V+2)/8⌋ = D(V) + ⌊(V−6)/8⌋ at even V
and = D(V) at odd V; the excess is 0 for even V ≤ 12, 1 for 14 ≤ V ≤ 20, 2 for 22 ≤ V ≤ 28, 3 for 30 ≤ V ≤ 36. So the
README's "(by one for 14 ≤ V ≤ 20, and by more for larger V)" is exact, and it silently corrects the seventh addendum's
"S2 is one too high at even V ≥ 14" (which is only right up to V = 20) — worth a footnote there.
"What was known" is accurate: Theorem S (odd V upper bound), Theorem C (odd V lower bound), the V ≤ 19 relaxation
result, the insertion lemma (degree only, no sign control). "New": the even-V upper bound D(V) for V ≥ 14 (at even V ≤ 12
Theorem S already gave D(V), as the README's own formula shows — say so explicitly: "better than Theorem S for every even
V ≥ 14, equal to it for V ≤ 12"), the per-vertex / GP-only proof for all V, and same-sign maps of degree D(V) at every even
V (the seventh addendum's inserted maps were not claimed same-sign). CONFIRMED.

## 9. D — Reproduction

`pip install python-sat networkx numpy`, then the four commands from `n4-same-sign/`
(`fold_alpha.py` given `../context/neighbourly_10.json`). Diffs against `logs/` ignoring `real/user/sys` lines:
`p229_edge_king.log` identical (5.6 s), `insertion_check.log` identical (7.5 s), `referee_checks_samesign.log` identical
(0.4 s), `fold_alpha.log` identical (19.0 s). My copies are in `rerun/`. The default data path in `fold_alpha.py`
(`../../n4-neighbourly/data/neighbourly_10.json` relative to `code/`) matches the repository layout. CONFIRMED.

## 10. E — Presentation: recommended wording fixes (old → new)

1. **Lemma 20.2, statement** (error): "Let x, y be vertices that are not cyclically adjacent, so that the link of the
   edge xy is the 4-cycle" → "Let x, y be vertices at cyclic distance at least 3, so that the link of the edge xy is the
   4-cycle". Optionally add after the proof: "At cyclic distance 2 the link is a triangle and the same count (k = 3 below)
   gives the same conclusion; in §3 those pairs are handled by Lemma 20.1."
2. **§2, general position**: "For a map in general position (−C_v on no hyperplane spanned by three other vectors), u = −C_v
   is a regular value, so" → "Since all 4×4 minors are nonzero, −C_v lies on no hyperplane spanned by three other vectors
   and in no cone spanned by three vectors (for a triangle containing v this is the coordinate −1 below), so u = −C_v is a
   regular value and". Delete "(Every map with all 4×4 minors nonzero can be perturbed into general position without
   changing its degree.)". In Theorem 20.3's proof and in A6: "deg = M_4(v) for real maps" (drop "in general position"
   wherever it occurs).
3. **Lemma 20.2, proof, last sentence**: "Only −C_v ∉ span(C_x, C_y) is used." → "Besides the facet minors, only
   −C_v ∉ span(C_x, C_y) is used."
4. **Lemma 20.3a**: "rows i and i+1 (i = 1, 3, 5, …) have lengths L and L−1" → "rows i and i+1 (i = 1, 3, 5, …; at odd V
   the last row, of length 1, stands alone) have lengths L and L−1".
5. **Proposition 20.5, rotation**: replace "(checked V = 6..15, `code/referee_checks_samesign.py` check 5)" by
   "(immediate from s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}): the rotation sends the tuple (i, i+1, j, j+1) to the tuple
   of F_{i+1,j+1}; cf. n4-linking Lemma B; check 5 of `code/referee_checks_samesign.py` confirms it for V = 6..15)" — or
   drop the reduction altogether, see section 5 above. The checks paragraph then reads "… and the rotation automorphism
   (a check of a fact that follows from the sign convention)".
6. **Proposition 20.5, general position of the old map**: add after "the map of Theorem C on C(V′,4): same-sign, degree
   D(V′) = D(V)," the words "with all 4×4 minors nonzero (det(C_a, C_b, C_c, C_d) = 16 Π_{p<q} sin(s_q − s_p) for the
   curve angles s_i = 2πi(m+1)/V′, nonzero since V′ is odd),".
7. **Step 1 parenthetical**: either delete (same determinant under the §1 convention) or add "up to a reflection of
   ℝ⁴, which changes nothing in the statement".
8. **§4 Checks**: "checks steps 1–2 exactly at δ = 0" → "checks steps 1–2 at δ = 0 exactly (floating-point
   determinants, tolerance 10⁻⁹)".
9. **§1**: "(better than Theorem S for every even V ≥ 14)" → "(better than Theorem S for every even V ≥ 14; for even
   V ≤ 12 Theorem S already gives D(V))". "it is known for V ≤ 15: [n4-sparse-and-V14]" → "it is known for V ≤ 15
   ([n4-sparse-and-V14]) and computed but not reviewed at V = 16, 17 (ibid. §7)".
10. **§2 Consequences**: "about F/3" → "between F/5 and F/3" (or give α/F).
11. **§5 Remark (a)**: "(`logs/p229_edge_king.log`)" → "(in the relaxation: `logs/p229_edge_king.log`; by real 7-point
    configurations: `referee/king-bound-REPORT.md` R2(b))".
12. **§7 (AI disclosure)**: "checked in a cold review by a separate AI session (Claude Fable 5.1)" → "checked in three
    cold reviews, each by a separate fresh AI session (Claude Fable 5.1)". Add to the attribution sentence: "the
    reduction of the wrap-around insertion by the rotation automorphism (samesign review) and the remark that Lemma 20.1
    needs no relation between the signs (fold review) are also the reviewers'". The paragraph is otherwise accurate
    about what the reviews did (re-implemented or re-ran through the original encodings; the king-bound reviewer's
    "re-implementation" was partly running the original `fold.py` with unit clauses plus an own solver-free script —
    "re-implemented or independently re-ran the computations" is the safer phrase). The statement that the author
    "checked the results and takes responsibility" is the right one for a repository README.
13. **referee/README.md**: the king-bound row says "one wording error corrected ('strictly below the cap' is false at
    V = 7, 9)" — that phrase does not occur in this README, so the row is about the reviewed draft, not this text; say
    "(in the reviewed draft)". Same for "sections 4–8 of our same-sign record".

## 11. What I could not check

- Theorem C's same-sign and degree claims for odd V beyond 29 (cited to n4-bounds, reviewed there); the degree identity
  deg = n_0(u) (Bihan / third addendum Lemma 1–2); Lemma B of n4-linking beyond re-deriving the facts I needed.
- The V ≤ 19 relaxation result of the seventh addendum (no code shipped there).
- No proof certificates are involved in this addendum's claims except the relaxation tightness remark (SAT answers,
  attributed to the reviewer, not load-bearing).

## 12. Files in `referee-addendum20-2026-12-07.zip`

```
ref_common.py                      facets of C(V,4), exact dets, sinks, M_4, regular-value degree (own conventions)
check_edge_lemma.py / out/          A2: link sizes by distance; facet signs vs turning signs; edge lemma and k-wedge on real maps
check_rank2.py / out/               A2: exhaustive rank-2 GP check on 5 elements (384; 16/4/4; 0)
check_king.py / out/                A3, A4: king adjacency facts, clique cover, independent set, alpha (B&B to V = 15), V = 5..30
check_theoremC_and_insertion.py     A5: curve angles, det = 16 prod sin, rotation, Theorem C signs/degree; insertion from the cone,
   / out/                             every j incl. wrap-around, V' = 5..29, 40 digits (22 min); control with a wrong cone
check_fold_and_arith.py / out/      A1: orientation claim, fold lemma, M_4 = degree on C(V,4) and neighbourly spheres; C: arithmetic
check_alpha_cyclic.py / out/        §2 consequences: alpha(C(V,4) - st(0)), min_v alpha on 23 spheres
rerun/*.log                         D: the four shipped commands, my outputs
```
