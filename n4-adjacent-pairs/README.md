# n = 4: neighbouring vertices — the slot model, an adjacent pair at odd V, and one pair among spread-out vertices (2026-12-01)

Ninth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3); definitions and the depth law as in
[n4-depth-law/](../n4-depth-law/README.md) and [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md).
Found with Claude. Everything below was checked in an independent cold review before publication (`referee/`); where
the review corrected our text, the corrected text is used. Not peer-reviewed.

**In one paragraph.** The eighth addendum proved the depth law (a half-space set of size h ≤ b forces
|deg| ≤ hb − h(h−1)/2, b = ⌊(V−3)/2⌋) at odd V for every *sparse* set — no two of its vertices neighbours on the cycle.
Here we treat sets with neighbours. **(1)** A fan slot covers exactly when four signs agree, two facet signs and two
determinant signs (Lemma M); so neighbouring vertices share a family of facet signs. **(2)** For an adjacent pair at odd
V ≥ 7, |deg C − deg C^{(pair)}| ≤ 2b − 2 for every map, one below what the depth law asks, and tight (Theorem A).
**(3)** For one adjacent pair together with further vertices that are spread out and at cyclic distance ≥ 3 from the
pair, the bound h(V−2−h)/2 of the eighth addendum holds for every map and every h (Theorem Q); at odd V this is the depth
law for half-space sets of that shape. **(4)** Arguments that use only sign patterns cannot go much further: they fail
for a pair with a gap of 2 beside it and for pairs spaced exactly 3 apart (section 5), and a natural conjecture in
between was refuted by the referee.

## 0. Setting

- C(V,4): vertices 0, …, V−1 in cyclic order, indices mod V; facets all {i, i+1, j, j+1} with disjoint cyclic edges,
  including the blocks {i, …, i+3}. A **map**: C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero.
  s{i, i+1, j, j+1} := sign det(C_i, C_{i+1}, C_j, C_{j+1}) (rows in this order, the closing edge written (V−1, 0); the two
  edges may be listed in either order). For generic u, **deg C** := Σ_G s_G [u in the open cone of the vectors of G];
  the link degree of a vertex is w_y := Σ_{G ∋ y} s_G [the coordinates of u in the basis C_G are positive except possibly
  at C_y]; both are independent of u, and deg C − deg C^{(y)} = w_y. C^{(N)}: the vectors of N negated.
  **S(U) := deg C − deg C^{(U)}.**
- **(A1)** (twist cost, [n4-depth-law/](../n4-depth-law/README.md) §2, used in this form only): for every ordering
  (u_1, …, u_h) of U, S(U) = Σ_i w_{u_i}(C^{(u_1, …, u_{i−1})}).
- **(A2)** if U is a half-space set of C (ℓ > 0 on U, ℓ ≤ 0 on the other vectors) then deg C = S(U).
- **(W), the fan** ([n4-depth-law/h2-proof.md](../n4-depth-law/h2-proof.md) §0). The *slots* of y are the cycle edges
  (j, j+1), j = y+2, …, y−3 (V − 4 slots on the path of the V − 3 vertices y+2, …, y−2). Slot j *covers* if the
  coordinates of −C_{y+1} in the basis (C_{y−1}, C_j, C_{j+1}, C_y) are positive at C_{y−1}, C_j, C_{j+1}. Then
  w_y = Σ_j s{y−1, y, j, j+1} [slot j covers].
- **Depth law** (conjecture): a half-space set of size 1 ≤ h ≤ b forces |deg C| ≤ f_b(h) := hb − h(h−1)/2.
- **Theorem P** and **Lemma X** of [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md) §2 (sparse U: |S(U)| ≤ h(V−2−h)/2).

## 1. Lemma M (the slot model)

Fix y. For a slot j put p_j := s{y−1, y, j, j+1}, q_j := s{y, y+1, j, j+1}, and for k ∉ {y−1, y, y+1}
τ_k := sign det(C_{y−1}, C_y, C_k, C_{y+1}).
**Slot j covers ⟺ p_j = q_j = τ_{j+1} = −τ_j. Its contribution to w_y is then p_j.**

*Proof.* Write −C_{y+1} = A·C_{y−1} + B·C_j + Γ·C_{j+1} + Δ·C_y. Substituting this for C_{y+1} in the determinants:
det(C_{y−1}, C_y, C_j, C_{y+1}) = −Γ det(C_{y−1}, C_y, C_j, C_{j+1}), so sign Γ = −τ_j p_j;
det(C_{y−1}, C_y, C_{j+1}, C_{y+1}) = +B det(C_{y−1}, C_y, C_j, C_{j+1}), so sign B = τ_{j+1} p_j;
det(C_y, C_{y+1}, C_j, C_{j+1}) = −A det(C_y, C_{y−1}, C_j, C_{j+1}) = +A det(C_{y−1}, C_y, C_j, C_{j+1}), so sign A = p_j q_j.
The slot covers iff A, B, Γ > 0. ∎

(Lemma M is Cramer's rule with sign bookkeeping — in oriented-matroid language the usual cone-membership test by basis
exchange signs; the referee calls it a useful reformulation, not a new result. What is used below is its consequence
for neighbouring fans.)

So a fan is described by the facet signs p_j, q_j of the two edges at y and by one sign τ_k per path vertex. The signs
q_j of the fan of y are the signs p_j of the fan of y+1: **neighbouring vertices share a family of facet signs.** In
a twisted map C^(N) (y ∉ N), with ε_k := −1 for k ∈ N and +1 otherwise:
 p_j ↦ p_j ε_{y−1} ε_j ε_{j+1},  q_j ↦ q_j ε_{y+1} ε_j ε_{j+1},  τ_k ↦ τ_k ε_{y−1} ε_{y+1} ε_k.

## 2. Lemma B (blocks) and the general one-fan bound

**Lemma B.** Let X be ANY set of vertices with X ∩ {y−1, y, y+1} = ∅ (neighbours inside X allowed), V ≥ 6. Then
 **|w_y(C) + w_y(C^(X))| ≤ V − 3 − (number of blocks of X),**
a block being a maximal run of cyclically consecutive vertices of X. (For sparse X this is Lemma X of [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md).)

*Proof.* By Lemma M, in either map a covering slot (j, j+1) has sign τ_{j+1} = −τ_j (twisted values), and τ_k changes
between C and C′ := C^(X) exactly for k ∈ X.
- A slot with no vertex of X is the same in both maps.
- A slot with exactly one vertex of X does not cover in both maps (p changes sign, the τ of its other endpoint does
  not), and if it covers in one of them its sign is ±τ_v, v the endpoint not in X, as in Lemma X.
- A slot with both vertices in X does not cover in both maps either: p is the same, but covering needs p = τ_{j+1} in
  C and p = −τ_{j+1} in C′. So its total contribution is 0 or ±1.
Cut the path at the vertices of X into segments of consecutive vertices outside X (total length V − 3 − |X|) and give
each slot with one X vertex to the segment of its other endpoint. The slots of a segment of length L contribute at most L in absolute value: charge every active
slot to its endpoints outside X (a slot inside the segment has weight 2, one unit per endpoint; a slot with one X
vertex has weight 1 on its outside endpoint); two active slots sharing a vertex v outside X have opposite signs
(τ_v and −τ_v, in whichever maps they cover), so every outside vertex carries at most 1 in absolute value. The slots inside the blocks are |X| − (number of blocks) in number and contribute at most 1 each. ∎

**The general bound β.** For an arbitrary X ∌ y (the neighbours y ± 1 may belong to X) let β(y, X) be the maximum of
w_y(C) + w_y(C^(X)) over all choices of the signs p_j, q_j, τ_k in the model of Lemma M (a maximum over a path, computed
by `solver/model.py: beta`). By Lemma M, |w_y(C) + w_y(C^(X))| ≤ β(y, X) for every map (the model is symmetric under changing all
signs). β(y, X) = V − 3 − blocks(X) when y ± 1 ∉ X and X ≠ ∅ (for X = ∅ it is 2b, i.e. V − 4 at even V).

**Theorem P′ (every vertex set).** For every map and EVERY vertex set U: **2|S(U)| ≤ Σ_{y ∈ U} β(y, U ∖ y).**
*Proof.* Take any ordering of U and its reverse. In the first, the term of y is w_y(C^(P)) with P the set of
predecessors of y; in the second it is w_y(C^(U∖y∖P)). The two maps differ by negating X = U ∖ y. Add the two instances
of (A1). ∎
Theorem P′ contains Theorem P, but for sets with neighbours it is usually not sharp (section 5): the fans of neighbouring
vertices are coupled through the shared facet signs, and the theorems below use that coupling.

## 3. Theorem A (an adjacent pair at odd V)

**Theorem A.** V odd, **V ≥ 7**, x = y + 1. For every map, **|S({y, x})| ≤ 2b − 2.** (The depth law asks only 2b − 1; at
even V the bound 2b − 1 is Theorem 5 of [h2-proof.md](../n4-depth-law/h2-proof.md).) This answers the side question of [n4-depth-law/h2-proof.md](../n4-depth-law/h2-proof.md) §8.
The bound is attained (referee: V = 7, 9, 11). At V = 5 the statement is false (referee: C = (e1, e2, e3, e4,
−e1−e2−e3−e4) has S({0,1}) = 1 against 2b − 2 = 0): each fan has a single slot and the last step below needs 2b − 1 ≥ 2.

*Proof.* Put σ_j := s{y, y+1, j, j+1} for j = y+2, …, y−2 (2b values). In the fan of y, q_j = σ_j (j = y+2, …, y−3).
Negating x changes q_j to −σ_j and every τ_k to −τ_k and leaves p_j. By Lemma M slot j covers in C iff
p_j = σ_j = τ_{j+1} = −τ_j, and in C^(x) iff p_j = −σ_j = −τ_{j+1} = τ_j; the contribution is p_j both times. Hence, with
J_y := {j : σ_j = τ_{j+1} = −τ_j} (τ of the fan of y),
 B_y := w_y(C) + w_y(C^(x)) = Σ_{j ∈ J_y} p_j,  w_y(C) − w_y(C^(x)) = Σ_{j ∈ J_y} σ_j,
and for j, j+1 ∈ J_y: σ_{j+1} = −τ_{j+1} = −σ_j. So B_y ≤ 2b − 1 (the number of slots), with equality only if J_y is
all of y+2, …, y−3, σ alternates on it, and then w_y(C) − w_y(C^(x)) = σ_{y+2} (an alternating sum of 2b − 1 terms).
In the fan of x = y + 1 (y plays the role of the apex vertex "x − 1"; slots j = y+3, …, y−2) the sign p_j is σ_j; negating y changes p_j to −σ_j and τ to −τ.
In the same way B_x := w_x(C) + w_x(C^(y)) = Σ_{j ∈ J_x} q_j (q of the fan of x), w_x(C) − w_x(C^(y)) = Σ_{j ∈ J_x} σ_j, and
B_x = 2b − 1 only if σ alternates on y+3, …, y−2 and w_x(C) − w_x(C^(y)) = σ_{y+3}.
By (A1) for the two orderings, S = w_y(C) + w_x(C^(y)) = w_x(C) + w_y(C^(x)); so 2S = B_y + B_x and
w_y(C) − w_y(C^(x)) = w_x(C) − w_x(C^(y)). If both B_y and B_x equal 2b − 1, σ alternates on all of y+2, …, y−2 (the two
ranges overlap in at least two consecutive values because 2b − 1 ≥ 2; this is where V ≥ 7 is used), so
σ_{y+3} = −σ_{y+2}, while the last identity gives σ_{y+2} = σ_{y+3}. Hence B_y + B_x ≤ 4b − 3; it is even; so S ≤ 2b − 2.
The lower bound is the mirror image. Odd V is used only in "an alternating sum of 2b − 1 terms equals its first
term"; at even V both differences are 0 and the argument gives only 2b. ∎

## 4. Theorem Q (one neighbouring pair, the other vertices far and spread out)

**Theorem Q.** Let x = y + 1 and let Z be a set of k ≥ 0 vertices, no two cyclically adjacent, each in
{y+4, …, y−3} (cyclic distance ≥ 3 from the pair). Put U := {y, x} ∪ Z, h := k + 2. Then for every map
 **|S(U)| ≤ h(V − 2 − h)/2**  (the bound of Theorem P of the eighth addendum).

**Corollary.** V odd: if a half-space set of C has this shape, |deg C| ≤ hb − h(h−1)/2 = f_b(h): the depth law.
(V even: f_b(h) + ⌊h/2⌋.)

*Proof.* σ_j := s{y, y+1, j, j+1}. Order Z as z_1, …, z_k and apply (A1) to the four orderings
(y, x, z_1, …, z_k), (x, y, z_1, …, z_k) and their reverses. Adding:
 4·S(U) = Q_y + Q_x + 2 Σ_{z ∈ Z} B_z,
 Q_y := Σ_{a, c ∈ {0,1}} w_y(C^(x^a Z^c))  (x negated iff a = 1, all of Z negated iff c = 1), Q_x likewise with y,
 B_z := w_z(M) + w_z(M^(U∖z)), M := C^(the z_i after z).
*Step (i):* Q_y ≤ 2(V−4−2k) + 2k − #{z ∈ Z : σ_{z−1} = σ_z}, and the same for Q_x.
In the map C^(x^a Z^c) the signs of the fan of y are p_j ε, σ_j (−1)^a ε, τ_k (−1)^a ε_k with ε := (−1)^c if the slot
contains a vertex of Z and 1 otherwise, ε_k := (−1)^c if k ∈ Z and 1 otherwise (no slot contains two vertices of Z).
- A slot without a vertex of Z covers iff p_j = σ_j(−1)^a = τ_{j+1}(−1)^a = −τ_j(−1)^a: for at most one a, and then for both
  c. It contributes at most 2 to Q_y. There are V − 4 − 2k such slots.
- The slot (z−1, z) covers iff p(−1)^c = σ_{z−1}(−1)^{a+c} = τ_z(−1)^{a+c} = −τ_{z−1}(−1)^a: this needs **σ_{z−1} = τ_z** and
  determines a and c. It contributes at most 1.
- The slot (z, z+1) covers iff p(−1)^c = σ_z(−1)^{a+c} = τ_{z+1}(−1)^a = −τ_z(−1)^{a+c}: this needs **σ_z = −τ_z** and determines
  a and c. It contributes at most 1.
So the two slots at z contribute at most 2, and at most 1 if σ_{z−1} = σ_z. For Q_x use the fan of x (y in the place of its apex vertex; its p_j
is σ_j, changed by negating y): the slot (z−1, z) needs σ_{z−1} = τ′_z and the slot (z, z+1) needs σ_z = −τ′_z (τ′ of the
fan of x), with the same conclusion. (Both slots at z belong to both fans because z ∈ {y+4, …, y−3}.)
*Step (ii):* B_z ≤ V − 3 − k − [σ_{z−1} ≠ σ_z].
X := U ∖ z is disjoint from {z−1, z, z+1} and has k blocks: the pair {y, x} and the k − 1 other vertices of Z. By the
proof of Lemma B, B_z ≤ V − 3 − k, where the slot (y, x) of the fan of z was counted with 1. In both maps of B_z the
vertices y, x are negated together or not at all, so there p = s{z−1, z, y, x} = σ_{z−1} and q = s{z, z+1, y, x} = σ_z;
by Lemma M the slot covers in neither map if σ_{z−1} ≠ σ_z.
*Conclusion.* For each z either σ_{z−1} = σ_z, and Q_y, Q_x each lose 1, or σ_{z−1} ≠ σ_z, and B_z loses 1; in both cases
4S loses 2. So 4S ≤ 2[2(V−4−2k) + 2k] + 2k(V−3−k) − 2k = 2h(V−2−h). The lower bound is the mirror image (which
changes all signs p, q, τ, σ and keeps the conditions). ∎

**The hypothesis is what the proof needs** (referee). With a vertex of Z at distance 2 from the pair the bound fails on
real maps (V = 7, U = {0,1,3,5}: |S| = 3 > 2; V = 9, {0,1,3,5,7}: 6 > 5; both with h > b) and, for h ≤ b, at the level
of sign patterns in 32 of 141 classes (first {0,1,3,9} at V = 11: 11 > 10). With two vertices of Z adjacent (two pairs)
no real-map violation was found (V = 8..12), but 2 of 52 pattern classes with h ≤ b exceed the bound by half a unit
at even V. Equality in Theorem Q is reached on real maps at V = 7 (k = 1) and V = 9 (k = 2).

## 5. Where sign-pattern arguments end

Lemmas M, B and Theorems P′, A, Q use only signs. How far can such arguments go? The survey of the eighth addendum
(`../n4-sparse-and-V14/logs/survey/`: for every class of U, the exact maximum of |S(U)| over all sign patterns of the
4-subsets, an upper bound over all maps) answers this for small V.

Classes of U at V = 15, by (number of adjacent pairs, number of gaps equal to 2); "true"/"false": the depth law at the
level of sign patterns (`solver/cls.py 15`, `logs/cls_15.txt`; classes whose survey entry hit the search cap are counted
as true here: the cap is on the deficit, so they satisfy the law with room to spare — the log puts them in neither
column).

| h | (adjacent pairs, gaps 2) | classes | law true for patterns | law false for patterns |
|---|---|---|---|---|
| 4 | (0, ·) sparse | 20 | 20 | 0 |
| 4 | (1, 0), (1, 1) | 23 | 23 | 0 |
| 4 | (1, 2) | 2 | 1 | 1: {−2, 0, 1, 3} |
| 4 | (2, ·), (3, 0) | 11 | 11 | 0 |
| 5 | (0, ·) sparse | 16 | 16 | 0 |
| 5 | (1, 0), (1, 1) | 26 | 26 | 0 |
| 5 | (1, 2), (1, 3) | 18 | 14 | 4 |
| 5 | (2, 0) | 18 | 18 | 0 |
| 5 | (2, 1), (2, 2) | 22 | 19 | 3 |
| 5 | (3, ·), (4, 0) | 11 | 11 | 0 |

- **A gap of 2 beside a pair.** For V = 13, 15 and h ≤ 5, the classes where the law fails for patterns all have a
  neighbouring pair with a gap of 2 beside it; the first is {−2, 0, 1, 3} (by one unit).
- **Pairs spaced 3 apart** (referee): at V = 15, h = 6 = b, the classes {0,1,4,5,8,9} and {0,1,4,5,8,12} have pattern
  maximum 22 > f = 21 with no gap of 2; {0,1,4,5,8,9} also at V = 17 (28 > 27). ({0,1,4,5,9,10}, {0,1,4,5,8,11} stay at 21.)
- In both families the law must use the half-space hypothesis together with the Grassmann–Plücker relations; real maps
  do satisfy it there for V ≤ 14 (eighth addendum, by computer with checked proofs).
- For one pair and no gap of 2 the pattern maximum is usually f − 1 (40 of 47 classes at odd V; 7 reach f).
- **A refuted guess** (in the submitted claims as "Conjecture R"): "if all blocks of U are at mutual cyclic distance
  ≥ 3, then |S(U)| ≤ h(V−2−h)/2". False on real maps for large h (referee: V = 6, U = {0,1,2}: |S| = 2 > 1.5; the bound is
  not symmetric under U ↦ complement, while S is), and false for sign patterns with h ≤ b ({0,1,4,5,8} at V = 14:
  18 > 17.5; the V = 15 classes above; 33 classes of the survey in all). Whether it holds for real maps with h ≤ b is
  open; no violation was found (searches weak for V ≥ 11). So Theorem Q does not extend to several pairs in general.
- Combining bounds for small subsets does not reach the law either: with Φ(N) := |N|b − S(N), the integer minimum of
  Φ(U) under all two-map constraints of section 2, Theorem A and the exact pattern bounds of every 3- and 4-subset stays
  below h(h−1)/2 for most classes with neighbours (`solver/phi.py`, `solver/phi3.py`; not checked by the referee).

## 6. Checks

- **Exact, stdlib only** (`verify/check_adjacent.py`, log `logs/check_adjacent.txt` = `check_adjacent.py 120 1`):
  720 random integer maps V = 7..12 (half of them twisted moment-curve maps): Lemma M on every slot of every vertex
  (39,720 slots); Theorem A (and the published 2b − 1 at even V) for every adjacent pair (6,840, equality in 14);
  Theorem Q for every admissible (y, Z) (66,960 sets); no failure; and the referee's three witness maps (Theorem A fails at V = 5; the bound fails for {0,1,2} at V = 6 and for {0,1,3,5} at
  V = 7).
- **Sign-pattern level:** the one-fan bound β is the exact pattern maximum for every X at V = 7..10, both fans
  (`solver/beta_sat.py`, `logs/beta_sat.txt`); Lemma M on 24,765 slots (`solver/model.py`, `logs/model.txt`); the 169
  classes of the survey with the shape of Theorem Q (V ≤ 16): none above ⌊h(V−2−h)/2⌋, 50 equal
  (`logs/theoremQ_survey.txt`).
- **Our real-map runs at submission** (all 2^V twists of each map; scripts in `referee/adjacent/submitted-code/`): the
  bound β for every y and every X, 2.45 M cases; Theorem P′ for every U, 537,020; adjacent pairs, 11,021; Theorem Q and its
  steps (i), (ii), 55,020 / 110,040 / 190,477; no failure (`logs/realchk.txt`, `logs/pairfar.txt`).
- **Referee** (own exact code): Lemma M 14,520 slots (V = 5..14; 3,667 with the coefficients solved exactly); Lemma B
  2.47 M cases; β 11.8 M (9.3 M with y ± 1 in X); Theorem P′ 6.0 M; Theorem A all pairs V = 7..14, equality at V = 7, 9, 11;
  Theorem Q 752,094 cases, steps (i), (ii) 1.36 M and 1.30 M, equality at V = 7, 9; hill-climbing; no failure
  (`referee/adjacent/referee-code/out/`).

## 7. What is open

- The depth law at odd V for sets with neighbours other than those of Theorem Q. For a gap of 2 beside a pair and for
  pairs spaced 3 apart it is not a statement about sign patterns: the half-space and the Grassmann–Plücker relations
  must enter. The smallest case is U = {−2, 0, 1, 3}, h = 4: exclude |deg| = 4b − 5 for a half-space set of this shape.
- Hence still not the maximal degree on C(V,4) at odd V (the constant 1/8 for cyclic polytopes). By the reduction of
  [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md) §7 it would suffice to treat half-space sets of size b + 1.
- Theorem A's extra unit for larger sets with one pair (pattern maximum usually f − 1) is not proved.

## 8. Files

- `verify/` — exact integer checks, stdlib only, run with `python3 -I <script>` from any folder: `exact.py` (copy of the
  eighth addendum's), `check_adjacent.py [maps per V] [seed]`. Output in `logs/`.
- `solver/` — `model.py` (Lemma M check; the one-fan bound β), `beta_sat.py V …` (β against the pattern encoder; needs
  python-sat), `cls.py V` (the table of section 5), `gtab.py`, `phi.py`, `phi3.py` (section 5; scipy). They use the
  encoder `../n4-sparse-and-V14/solver/pat.py` and the survey logs `../n4-sparse-and-V14/logs/survey/`.
- `logs/` — outputs quoted above; `probes.txt`: twelve pattern-level probes behind the refuted guess.
- `referee/` — the cold review: the claims as submitted, the report, the referee's code and outputs, and our real-map
  scripts as submitted.
