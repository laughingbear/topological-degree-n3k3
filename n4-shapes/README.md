# n = 4: the depth law for a pair with a gap of 2 beside it, and for a block among far vertices (2026-12-01)

Tenth addendum to the n = 4 results of this repository. Setting: F. Bihan, *Descartes' rule of signs for the
topological degree*, arXiv:2611.34336 (merged into arXiv:2610.29808 v3); definitions, the depth law and the tools as in
[n4-depth-law/](../n4-depth-law/README.md), [n4-sparse-and-V14/](../n4-sparse-and-V14/README.md) and
[n4-adjacent-pairs/](../n4-adjacent-pairs/README.md).
Found with Claude. Everything below was checked in an independent cold review before publication (`referee/`); where
the review corrected our text, the corrected text is used. Not peer-reviewed.

**In one paragraph.** The ninth addendum proved the depth law (a half-space set of size h ≤ b forces
|deg| ≤ f_b(h) = hb − h(h−1)/2, b = ⌊(V−3)/2⌋) at odd V for one adjacent pair among far vertices, and found that
sign-pattern arguments fail one unit short for the smallest shape with a gap of 2 beside a pair, U = {−2, 0, 1, 3}.
**(1)** For that shape the depth law holds at odd V ≥ 9 (Theorem G). Sign patterns give |S(U)| ≤ 4b − 5. In the equality
case, five consecutive vectors around the pair — the pair and the next three vertices on one side — are *totally
cyclic* (they satisfy a linear relation with all coefficients positive), which a half-space set forbids. So the unit is gained from the geometry of one Radon relation. The bound is attained at V = 9. **(2)** For a block
of ℓ ≥ 3 consecutive vertices together with k vertices far from it and from each other, the bound h(V−2−h)/2 of the
eighth addendum holds whenever V ≥ 3k + ℓ + 8 (more precisely, whenever a quantity E ≤ 3); at odd V this is the depth law
for half-space sets of that shape (Theorem B). It does not yet reach h near b when k ≥ 1. **(3)** A computer scoping of
which shapes a proof of the maximal degree would need is in [scoping/](scoping/README.md) (exploratory, no theorem).

## 0. Setting

As in [n4-adjacent-pairs/](../n4-adjacent-pairs/README.md) §0–§2; briefly:
- C(V,4): vertices 0, …, V−1 in cyclic order, indices mod V. A **map**: C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero.
  **[a, b, c, d] := sign det(C_a, C_b, C_c, C_d)** (rows in this order; every sign below is written this way), and
  s{i, i+1, j, j+1} := [i, i+1, j, j+1]. deg C, the link degree w_y, C^(N) (the vectors of N negated),
  **S(U) := deg C − deg C^(U)**, and n := V − 4.
- **(A1)** For every ordering (u_1, …, u_h) of U: S(U) = Σ_i w_{u_i}(C^(u_1, …, u_{i−1})).
- **(A2)** If U is a half-space set of C (a linear ℓ with ℓ(C_u) > 0 on U and ℓ(C_k) ≤ 0 off U), then deg C = S(U).
- **Lemma M** (the fan of y: apex y − 1, direction −C_{y+1}, slots (j, j+1) for j = y+2, …, y−3 on the path
  y+2, …, y−2). Put p_j := s{y−1, y, j, j+1}, q_j := s{y, y+1, j, j+1}, τ_k := [y−1, y, k, y+1]. **Slot j covers ⟺
  p_j = q_j = τ_{j+1} = −τ_j; it then contributes p_j to w_y.** In C^(N) with y ∉ N and ε_k := −1 for k ∈ N, +1 otherwise:
  p_j ↦ p_j ε_{y−1} ε_j ε_{j+1}, q_j ↦ q_j ε_{y+1} ε_j ε_{j+1}, τ_k ↦ τ_k ε_{y−1} ε_{y+1} ε_k.
- **Lemma B.** If X ∩ {y−1, y, y+1} = ∅, then |w_y(M) + w_y(M^(X))| ≤ V − 3 − (number of blocks of X) for every map M.
  Its proof adds up bounds for a partition of the slots: each segment of path vertices outside X (slots with one vertex
  in X attached to the segment of their other endpoint) contributes at most its length, and each slot with both vertices
  in X at most 1 (it never covers in both maps). Below we use this proof: a slot with both vertices in X that covers in
  neither map lowers the bound by 1, and equality forces every part of the partition to its signed maximum (the referee
  checked that both uses are legitimate).
- **Depth law** (conjecture): a half-space set of size 1 ≤ h ≤ b forces |deg C| ≤ f_b(h). At h = b + 1 the value is the
  same as at h = b. Theorem Q of the ninth addendum: for an adjacent pair plus k vertices spread out and at distance ≥ 3
  from the pair, |S(U)| ≤ h(V−2−h)/2.

## 1. Theorem G: the shape {−2, 0, 1, 3}

Fix U := {y, x, z₁, z₂} with **y = 0, x = 1, z₁ = 3, z₂ = −2**, and Z := {3, −2}. Further:
- σ_j := s{0, 1, j, j+1} (j = 2, …, V−2), ρ_j := s{1, 2, j, j+1};
- e₃ := [σ₂ = σ₃] and e₋₂ := [σ₋₃ = σ₋₂] (Iverson brackets);
- the two **windows** W₁ := (0, 1, 2, 3, 4) and W₂ := (−3, −2, −1, 0, 1): the pair and the next three vertices on each side.
- Five vectors v_0, …, v_4 in general position satisfy Σ_i λ_i v_i = 0 with λ_i := (−1)^i det(v_0, …, v̂_i, …, v_4)
  (Cramer). They are **totally cyclic** if all λ_i have the same sign.

**Theorem G (every map).** V odd, U = {−2, 0, 1, 3}. For every map C:
 **(a)** (odd V ≥ 7) 4·S(U) ≤ 16b − 22 + e₃ + e₋₂, so S(U) ≤ 4b − 5;
 **(b)** (odd V ≥ 9) if S(U) = 4b − 5, then the vectors of W₁ or the vectors of W₂ are totally cyclic, with every λ_i = +1.
The mirror image gives S(U) ≥ −(4b − 5), and if S(U) = −(4b − 5) one window is totally cyclic with every λ_i = −1 (a
mirror image changes every sign and keeps e₃, e₋₂).

**Corollary G.** V odd, V ≥ 9. If a half-space set of C has the shape {−2, 0, 1, 3} (up to rotation of the cycle; the
shape is its own reflection), then **|deg C| ≤ 4b − 6 = f_b(4)**: the depth law for this shape.

*Proof of the corollary.* Rotate so that U = {−2, 0, 1, 3}, and let L := C^(U). By (A2), deg C = S_C(U). Also
S_L(U) = deg L − deg C, and deg L = 0: every vector of L has ℓ ≤ 0 and ℓ < 0 on U, so for generic u with ℓ(u) > 0 no
open cone of four vectors of L contains u. Hence |deg C| = |S_L(U)|. Suppose |S_L(U)| ≥ 4b − 5. By Theorem G applied to L
(or to its mirror image) some window W of L has Σ λ_i L_{w_i} = 0 with all λ_i of one sign. Apply ℓ:
Σ λ_i ℓ(L_{w_i}) = 0. But every ℓ(L_{w_i}) ≤ 0, and W contains 0 ∈ U with ℓ(L_0) < 0, a contradiction. ∎

### 1.1 Proof of (a)

**Step 0 (identity, as in Theorem Q).** Apply (A1) to the orderings (y, x, z₁, z₂), (x, y, z₁, z₂), (z₂, z₁, x, y) and
(z₂, z₁, y, x), and add:
 **4S = Q_y + Q_x + 2B₃ + 2B₋₂**, where
 Q_y := Σ_{a,c ∈ {0,1}} w_y(C^(x^a Z^c)) (x negated iff a = 1; both vertices of Z negated iff c = 1),
 Q_x := Σ_{a,c} w_x(C^(y^a Z^c)),
 B₃ := w₃(C^(−2)) + w₃(C^(0,1)) and B₋₂ := w₋₂(C) + w₋₂(C^(0,1,3)).
(The y-terms of the four orderings are w_y(C), w_y(C^(x)), w_y(C^(Z∪x)), w_y(C^(Z)), and similarly for x. The term of
z₁ = 3 is w₃(C^(0,1)) twice and w₃(C^(−2)) twice; that of z₂ = −2 is w₋₂(C^(0,1,3)) twice and w₋₂(C) twice.)

**Step 1: Q_y ≤ 2V − 11 − e₃.** Fan of y = 0: apex −1, direction −C₁, path 2, …, −2, with V − 4 slots.
p_j = s{−1, 0, j, j+1}, q_j = σ_j and τ_k = [−1, 0, k, 1]. In C^(x^a Z^c) put A := (−1)^a and Γ := (−1)^c. Since −1 ∉ U and
1 = x:
 p_j ↦ p_j ε_j ε_{j+1}, q_j ↦ σ_j A ε_j ε_{j+1}, τ_k ↦ τ_k A ε_k, with ε_k = Γ for k ∈ Z and 1 otherwise.
The **Z-slots** of y are (2,3), (3,4) and (−3,−2); the other V − 7 slots (j = 4, …, −4) are **free**.
- A free slot covers iff p_j = σ_j A = τ_{j+1} A = −τ_j A. That happens for at most one a, and then for both c, so it
  contributes **2p_j·[σ_j = τ_{j+1} = −τ_j]** ≤ 2.
- Slot (2,3) covers iff p₂Γ = σ₂AΓ = τ₃AΓ = −τ₂A. This needs **σ₂ = τ₃** and fixes a and c: at most 1.
- Slot (3,4) covers iff p₃Γ = σ₃AΓ = τ₄A = −τ₃AΓ. This needs **σ₃ = −τ₃** and fixes a and c: at most 1. Both slots
  covering would need σ₂ = −σ₃, so **slots (2,3) and (3,4) together contribute at most 2 − e₃**.
- Slot (−3,−2) covers iff p₋₃Γ = σ₋₃AΓ = τ₋₂AΓ = −τ₋₃A. This fixes a and c: at most 1. Solving: σ₋₃ = τ₋₂,
  A = p₋₃σ₋₃, Γ = −τ₋₃σ₋₃, and the **contribution is p₋₃Γ = −p₋₃ τ₋₃ σ₋₃**.
Total: Q_y ≤ 2(V − 7) + (2 − e₃) + 1 = 2V − 11 − e₃. (At V = 7 there are no free slots; the count still holds.)

**Step 2: Q_x ≤ 2V − 11 − e₋₂.** Fan of x = 1: apex 0 = y, direction −C₂, path 3, …, −1.
p′_j = σ_j, q′_j = ρ_j and τ′_k = [0, 1, k, 2]. In C^(y^a Z^c) (2 ∉ U):
 p′_j ↦ σ_j A ε_j ε_{j+1}, q′_j ↦ ρ_j ε_j ε_{j+1}, τ′_k ↦ τ′_k A ε_k.
The Z-slots of x are (3,4), (−3,−2) and (−2,−1); the free slots are again j = 4, …, −4.
- A free slot covers iff σ_j A = ρ_j = τ′_{j+1} A = −τ′_j A: for at most one a and then both c; it contributes
  **2ρ_j·[σ_j = τ′_{j+1} = −τ′_j]**.
- Slot (3,4) covers iff σ₃AΓ = ρ₃Γ = τ′₄A = −τ′₃AΓ. This needs σ₃ = −τ′₃. Since **τ′₃ = [0,1,3,2] = −σ₂**, that is
  σ₃ = σ₂. It fixes A = ρ₃σ₃ and Γ = τ′₄σ₃, and the **contribution is σ₃AΓ = ρ₃ τ′₄ σ₃** (at most 1).
- Slot (−3,−2) needs σ₋₃ = τ′₋₂ and slot (−2,−1) needs σ₋₂ = −τ′₋₂. Each fixes a and c, so each contributes at most 1,
  and **together they contribute at most 2 − e₋₂**.
Total: Q_x ≤ 2(V − 7) + 1 + (2 − e₋₂) = 2V − 11 − e₋₂.

**Step 3: B₃ ≤ V − 6 + e₃ and B₋₂ ≤ V − 6 + e₋₂.**
- *B₃.* Fan of 3: apex 2, direction −C₄, path 5, …, 1. Take X := U ∖ 3 = {−2, 0, 1}; it avoids {2, 3, 4} and has two
  blocks, {−2} and {0, 1}. The two maps C^(−2) and C^(0,1) differ by negating X, so Lemma B gives B₃ ≤ V − 5. The only slot
  with both vertices in X is (0,1). In both maps its p = s{2,3,0,1} = σ₂ and its q = s{3,4,0,1} = σ₃, because 0 and 1 are
  negated together or not at all. By Lemma M it covers in neither map if σ₂ ≠ σ₃. So B₃ ≤ V − 5 − (1 − e₃).
- *B₋₂.* Fan of −2: apex −3, direction −C₋₁, path 0, …, −4. Take X := {0, 1, 3} (blocks {0, 1} and {3}). The maps are
  C and C^(0,1,3), and the slot (0,1) has p = σ₋₃, q = σ₋₂. The same argument gives B₋₂ ≤ V − 5 − (1 − e₋₂).

**Conclusion.** 4S ≤ (2V − 11 − e₃) + (2V − 11 − e₋₂) + 2(V − 6 + e₃) + 2(V − 6 + e₋₂) = 8V − 46 + e₃ + e₋₂. At odd
V = 2b + 3 this is 16b − 22 + e₃ + e₋₂ ≤ 16b − 20, so S ≤ 4b − 5. ∎

Compared with Theorem Q: there, both slots at a far vertex z lie in both fans, and σ_{z−1} = σ_z costs Q_y and Q_x one unit
each. Here z₁ = 3 is the first vertex of x's path and z₂ = −2 is the last vertex of y's path, so each coupling costs only
one of Q_y, Q_x. That is the unit by which sign patterns reach 4b − 5.

### 1.2 Proof of (b): the equality case

Let S = 4b − 5, so 4S = 16b − 20. Then **e₃ = e₋₂ = 1, Q_y = Q_x = 2V − 12, B₃ = B₋₂ = V − 5**, and every bound in
Steps 1–3 holds with equality, piece by piece.

**L4 (B₃ tight).** Every piece of Lemma B's bound is at its maximum, so the slot (0,1) of the fan of 3 contributes +1:
it covers in exactly one of C^(−2), C^(0,1), with p = σ₂ = +1. In the fan of 3, τ^(3)_k := [2, 3, k, 4]; for k ∈ {0, 1}
this sign is unchanged in C^(−2) and negated in C^(0,1). Hence **σ₂ = σ₃ = +1** and either
 **(A)** [2,3,1,4] = +1 and [2,3,0,4] = −1 (covers in C^(−2)), or **(B)** [2,3,1,4] = −1 and [2,3,0,4] = +1 (covers in C^(0,1)).

**L4′ (B₋₂ tight).** In the same way **σ₋₃ = σ₋₂ = +1**, and with τ^(−2)_k := [−3, −2, k, −1] either
 **(A′)** [−3,−2,1,−1] = +1 and [−3,−2,0,−1] = −1 (covers in C), or **(B′)** [−3,−2,1,−1] = −1 and [−3,−2,0,−1] = +1 (covers in C^(0,1,3)).

**L5 (Q_x tight).** Slot (3,4) of the fan of x contributes +1, so **ρ₃ τ′₄ σ₃ = +1**, i.e. τ′₄ = ρ₃ = [1,2,3,4] (σ₃ = +1).
The free slot (4,5) contributes +2, so **σ₄ = τ′₅ = −τ′₄**. This uses V ≥ 9 (then 5 ∉ Z).

**L5′ (Q_y tight).** Slot (−3,−2) of the fan of y contributes +1, so −p₋₃ τ₋₃ σ₋₃ = +1, i.e. **τ₋₃ = −p₋₃** (σ₋₃ = +1,
from L4′). Every free slot j = 4, …, −4 contributes +2, so **σ_j = τ_{j+1} = −τ_j**. For two consecutive free slots,
σ_{j+1} = −τ_{j+1} = −σ_j, so **σ alternates on 4, 5, …, −4**, and **σ₋₄ = τ₋₃** (free slot (−4,−3)). The list 4, …, −4 has
V − 7 entries, an even number at odd V, so **σ₋₄ = −σ₄**.

**Signs of the windows.** For W₁ = (0,1,2,3,4) the Cramer coefficients are
 λ₀ = [1,2,3,4] = ρ₃ = [2,3,1,4], λ₁ = −[0,2,3,4] = −[2,3,0,4], λ₂ = [0,1,3,4] = σ₃, λ₃ = −[0,1,2,4] = τ′₄, λ₄ = [0,1,2,3] = σ₂.
For W₂ = (−3,−2,−1,0,1):
 λ′₀ = [−2,−1,0,1] = σ₋₂, λ′₁ = −[−3,−1,0,1] = −τ₋₃, λ′₂ = [−3,−2,0,1] = σ₋₃, λ′₃ = −[−3,−2,−1,1] = [−3,−2,1,−1],
 λ′₄ = [−3,−2,−1,0] = −[−3,−2,0,−1] = p₋₃.
(Each identity is one permutation of the rows: e.g. [2,3,0,4] = [0,2,3,4] by an even permutation, and
τ₋₃ = [−1,0,−3,1] = [−3,−1,0,1].)

**Case (A).** [2,3,1,4] = +1, so ρ₃ = +1, so τ′₄ = +1 by L5; also −[2,3,0,4] = +1 and σ₂ = σ₃ = +1. So
**λ = (+,+,+,+,+): W₁ is totally cyclic.**
**Case (A′).** [−3,−2,0,−1] = −1, so p₋₃ = +1, so τ₋₃ = −1 by L5′. Then λ′ = (σ₋₂, −τ₋₃, σ₋₃, [−3,−2,1,−1], p₋₃) =
(+,+,+,+,+): **W₂ is totally cyclic.**
**(B) and (B′) together are impossible.** (B) gives ρ₃ = −1, so τ′₄ = −1 (L5), so σ₄ = +1. (B′) gives p₋₃ = −1, so
τ₋₃ = +1 (L5′), so σ₋₄ = +1. But σ₋₄ = −σ₄ (L5′, odd V).
So (A) or (A′) holds, and one window is totally cyclic with all λ_i = +1. ∎

### 1.3 Remarks

- **Where each hypothesis is used.** Odd V: only in σ₋₄ = −σ₄ and in 8V − 46 = 16b − 22. V ≥ 9: only in (b), so that the
  free slots (4,5) and (−4,−3) exist and avoid Z. The half-space: only in the corollary, through "five vectors with
  ℓ ≤ 0, one with ℓ < 0, are never totally cyclic". Beyond sign patterns, exactly the two windows' "not totally cyclic"
  conditions are used; in the exploration that found the proof, the two extremal sign patterns of the four-ordering sum
  at V = 11 each make one window totally cyclic (`logs/explore.txt`).
- **Sharpness.** At V = 9 the bound is attained: a hill climb found nine integer points (`data/sharp_V9.json`). With
  C_k = (P_k, 1) off U and −(P_k, 1) on U, the set U is a half-space set and deg C = −6 = −(4b − 6), computed exactly (the
  map has depth 3). At V = 11 the climb reached 8 (seed 14 in `logs/climb2.txt`; corrected by the referee from 7).
  In the full relaxation of the eighth addendum ((R) on all 5-sets, GP on all 6-sets, all orderings, both fans) the
  maximum of S for this U is 6, 9, 12, 16 at V = 9, 11, 13, 15, i.e. 4b − 6, 4b − 7, 4b − 8, 4b − 8 (`logs/sharp.txt`).
  The relaxation is valid for lifted maps, so at V = 11, 13, 15 the depth-law value is **not** attained on this shape (a
  computer answer without proof certificate).
- **V = 7.** Part (a) holds (S ≤ 3 = 4b − 5); only (b) breaks, because the slots (4,5) and (−4,−3) contain vertices of Z.
  The four-ordering bound with both windows' conditions is SAT at 4b − 5 = 3, and the full relaxation also allows S = 3
  (`logs/final.txt`, `logs/sharp.txt`). Whether |deg| = 3 is attained by a half-space set of this shape at V = 7 is not
  known (the referee's climb found 2). At V = 7, h = 4 > b + 1, so the depth law does not claim this case.
- **Even V:** not covered; part (a) gives only 4b − 3 there.

## 2. Theorem B: a block among far vertices

**The shape.** K = (y_1, …, y_ℓ) with y_{i+1} = y_i + 1, **ℓ ≥ 3**. Z = {z_1, …, z_k}, k ≥ 0, pairwise non-adjacent, each in
{y_ℓ+3, …, y_1−3} (cyclic distance ≥ 3 from K). U := K ∪ Z, h := ℓ + k. Write y_0 := y_1 − 1 and y_{ℓ+1} := y_ℓ + 1 (both
outside U). For a block edge (y_i, y_{i+1}): **σ^i_s := s{y_i, y_{i+1}, s, s+1}**. L_j := {y_1, …, y_{j−1}},
R_j := {y_{j+1}, …, y_ℓ}, c := ⌈(ℓ−2)/2⌉, inner_j := (ℓ−j−2)⁺ + (j−3)⁺. A **fold sequence** is a sequence of slot values in
which any two consecutive nonzero values have opposite signs.

**Theorem B.** Let **E := 4c + 3k(ℓ−2) + ℓ² − (ℓ−2)n − 6**. If 4⌊h(V−2−h)/2⌋ ≥ 2h(V−2−h) − 3 + E (at odd V this reads
**E ≤ 3**), then for every map **|S(U)| ≤ h(V−2−h)/2**. A sufficient condition is **V ≥ 3k + ℓ + 8** (then
E = 4c − 2ℓ + 2 ≤ 0 at equality, as 4c ≤ 2ℓ − 2, and E decreases in V).

**Corollary B.** V odd, E ≤ 3: if a half-space set of C has this shape, then |deg C| ≤ f_b(h), the depth law.

Theorem Q of the ninth addendum is the case ℓ = 2. Precisely, the proof gives
**4S ≤ 4n + 4c + 8 − 4ℓ − 4k + Σ_{j=2}^{ℓ−1} I_j + 2k(n+1−k) − 2k =: F**, where I_j = n + 1 − k − inner_j if k ≥ 1 and
I_j = 2⌈(n − inner_j)/2⌉ if k = 0; E is F − 2h(V−2−h) with I_j replaced by n + 1 − k − inner_j (an upper bound also for
k = 0), using Σ_j inner_j = (ℓ−3)(ℓ−4). (Algebra by hand; checked by the referee by hand and numerically.)

### 2.1 Proof

**Step 0 (identity).** Apply (A1) to (K↑, Z), (K↓, Z) and their reverses, where K↑ = (y_1, …, y_ℓ), K↓ = (y_ℓ, …, y_1) and Z
is in the order z_1, …, z_k. The predecessors of y_j are L_j, R_j, Z ∪ R_j and Z ∪ L_j; those of z_i are
K ∪ {z_1..z_{i−1}} (twice) and {z_{i+1}..z_k} (twice). So
 **4S = Σ_j Q_j + 2 Σ_z B_z**, Q_j := Σ_{c∈{0,1}} [w_{y_j}(C^(Z^c ∪ L_j)) + w_{y_j}(C^(Z^c ∪ R_j))],
 B_{z_i} := w_{z_i}(M) + w_{z_i}(M^(U∖z_i)), M := C^(z_{i+1}..z_k).

**L1 (end vertex y_1).** Q_1 ≤ 2c + 2(n − ℓ + 2 − 2k) + 2k − e_1, with e_1 := #{z : σ^1_{z−1} = σ^1_z}.
The fan of y_1 has apex y_0 ∉ U and direction −C_{y_2}; p_s = s{y_0, y_1, s, s+1}, q_s = σ^1_s, τ_k = [y_0, y_1, k, y_2];
path y_3, …, y_ℓ, y_ℓ+1, …, y_1−2. The two maps per c are N = Z^c (A = +1) and N = Z^c ∪ R_1 (A = −1); in the second, y_2
(the direction vertex) and y_3..y_ℓ (path vertices) are negated. Put Γ := (−1)^c. Slots:
- (a) s = y_i, 3 ≤ i ≤ ℓ−1 (both ends in R_1): p ↦ p, q ↦ qA, τ_{s+1}, τ_s unchanged. It covers iff
  p = qA = τ_{s+1} = −τ_s, for the one A = pq and both c, so it contributes **2τ_{s+1}·[p = τ_{s+1} = −τ_s]**.
- (b) s = y_ℓ: p ↦ pA, q ↦ q, τ_{s+1} ↦ τ_{s+1}A, τ_s unchanged. It covers iff pA = q = τ_{s+1}A = −τ_s, and contributes
  **−2τ_s·[q = −τ_s, p = τ_{s+1}]**.
  Consecutive covering slots among (a), (b) have opposite values: (a) at s gives 2τ_{s+1}; the next slot (a) gives
  2τ_{s+2} = −2τ_{s+1}, and (b) at s+1 gives −2τ_{s+1}. So these ℓ − 2 slots form a fold sequence with values in
  {0, ±2}: their sum is ≤ 2c (maximal runs sum to 0 or ±2, and there are ≤ ⌈m/2⌉ runs among m slots).
- (c) Free slots (no vertex in U), n − (ℓ−2) − 2k of them: they cover iff p = qA = τ_{s+1}A = −τ_sA, for at most one A and
  then both c: ≤ 2 each.
- (d) At each z both slots are on the path, exactly as in Theorem Q. (z−1, z): pΓ = σ^1_{z−1}AΓ = τ_zAΓ = −τ_{z−1}A needs
  σ^1_{z−1} = τ_z and fixes (A, Γ): ≤ 1. (z, z+1): pΓ = σ^1_zAΓ = τ_{z+1}A = −τ_zAΓ needs σ^1_z = −τ_z: ≤ 1. Both covering
  needs σ^1_{z−1} = −σ^1_z, so together ≤ 2 − [σ^1_{z−1} = σ^1_z].
Adding up gives L1. ∎

**L1′ (end vertex y_ℓ).** Q_ℓ ≤ 2c + 2(n − ℓ + 2 − 2k) + 2k − e_ℓ, with e_ℓ := #{z : σ^{ℓ−1}_{z−1} = σ^{ℓ−1}_z}.
This fan is not the mirror image of y_1's: its apex is y_{ℓ−1} ∈ K and its direction is −C_{y_ℓ+1} with y_ℓ+1 ∉ U.
p_s = σ^{ℓ−1}_s, q_s = ρ_s := s{y_ℓ, y_ℓ+1, s, s+1}, τ′_k = [y_{ℓ−1}, y_ℓ, k, y_ℓ+1]; path y_ℓ+2, …, y_1−1, y_1, …, y_{ℓ−2}.
The maps are N = Z^c ∪ L_ℓ (A = −1: the apex and y_1..y_{ℓ−2} negated) and N = Z^c (A = +1). Twists:
p ↦ pAε_sε_{s+1}, q ↦ qε_sε_{s+1}, τ′_k ↦ τ′_kAε_k.
- (a′) s = y_i, 1 ≤ i ≤ ℓ−3: covers iff pA = q = τ′_{s+1} = −τ′_s; contributes **2τ′_{s+1}·[q = τ′_{s+1} = −τ′_s]**.
- (b′) s = y_0 (ε_{y_0} = 1, ε_{y_1} = A): p ↦ p·A·1·A = p, q ↦ qA, τ′_{y_1} ↦ τ′_{y_1}, τ′_{y_0} ↦ τ′_{y_0}A. It covers iff
  p = qA = τ′_{y_1} = −τ′_{y_0}A, i.e. **p = τ′_{y_1}, q = −τ′_{y_0}**, for the one A = pq and both c, and contributes
  **2τ′_{y_1}**. (Corrected in review; the submitted text stated a wrong covering condition with the right value.)
  The next slot (a′) at y_1 needs τ′_{y_1} = −τ′_{y_2} and gives 2τ′_{y_2}; consecutive (a′) slots alternate likewise. So
  these ℓ − 2 slots form a fold sequence: ≤ 2c.
- (c′) Free slots: ≤ 2 each.
- (d′) (z−1, z) needs σ^{ℓ−1}_{z−1} = τ′_z; (z, z+1) needs σ^{ℓ−1}_z = −τ′_z. Each is ≤ 1, together ≤ 2 − [σ^{ℓ−1}_{z−1} = σ^{ℓ−1}_z].
Adding up gives L1′. ∎

**L2 (interior vertex y_j, 2 ≤ j ≤ ℓ−1).** Q_j ≤ n + 1 − k − inner_j if k ≥ 1; Q_j ≤ 2⌈(n − inner_j)/2⌉ if k = 0.
The apex is y_{j−1} and the direction is −C_{y_{j+1}}, both in K. p_s = σ^{j−1}_s, q_s = σ^j_s, τ_k = [y_{j−1}, y_j, k, y_{j+1}];
path y_{j+2}, …, y_ℓ, y_ℓ+1, …, y_1−1, y_1, …, y_{j−2}.
- L-type maps (N = Z^c ∪ L_j): ε_apex = −1, ε_dir = +1, y_1..y_{j−2} negated.
- R-type maps (N = Z^c ∪ R_j): ε_apex = +1, ε_dir = −1, y_{j+2}..y_ℓ negated.
In both, ε_apex·ε_dir = −1, so the covering condition reads p ε_a ε_s ε_{s+1} = q ε_d ε_s ε_{s+1} = −τ_{s+1} ε_{s+1} = τ_s ε_s.
It forces **p_s = −q_s (σ^{j−1}_s = −σ^j_s)**, and the contribution is −τ_{s+1}ε_{s+1}. Slot by slot:
- free: covers (one type, both c) iff p = −q and τ_s = −τ_{s+1}; total **−2τ_{s+1}**;
- right boundary (y_ℓ, y_ℓ+1), j ≤ ℓ−2: both types need p = τ_{s+1}; L needs τ_s = −τ_{s+1}, R needs τ_s = τ_{s+1}; total
  **−2τ_{s+1}**;
- left boundary (y_0, y_1), j ≥ 3: both types need p = τ_s; exactly one covers; total **2τ_s**;
- right inner (both ends in {y_{j+2}..y_ℓ}) and left inner (both in {y_1..y_{j−2}}): L and R cover under the same
  conditions with opposite contributions: **net 0**;
- Z slots: (z−1, z) covers in exactly one (type, c) iff p = −q, contributing **τ_{z−1}**; (z, z+1) likewise contributes
  **−τ_{z+1}**.
Consecutive covering non-inner slots have opposite values, except across the two slots of the same z: free→free
(−2τ_{s+1}, then −2τ_{s+2} = 2τ_{s+1}); right boundary→free (the same); free→(z−1, z) (−2τ_{z−1}, then τ_{z−1});
(z, z+1)→free (−τ_{z+1}, then 2τ_{z+1}); free→left boundary (−2τ_{y_0}, then 2τ_{y_0}); (z, z+1)→(z′−1, z′) for z′ = z + 2
(−τ_{z+1}, then τ_{z+1}). Cut the n − inner_j non-inner slots between (z−1, z) and (z, z+1) for every z; this gives k + 1
segments. Within a segment every run of covering slots has |sum| ≤ its largest weight (weight-1 slots occur only at
segment ends), so a segment contributes at most the maximum weight of an independent set of its slots: 2⌈m/2⌉ for
weights [2, …, 2]; m for [2, …, 2, 1] or [1, 2, …, 2]; m − 1 for [1, 2, …, 2, 1] (also for [1, 1]). The first segment
starts with a free or boundary slot (z ≥ y_ℓ+3). Summing gives (n − inner_j) − (k − 1) for k ≥ 1 and 2⌈(n − inner_j)/2⌉
for k = 0. ∎

**L3 (far vertex z).** B_z ≤ V − 3 − k − d_z, with d_z := #{i : σ^i_{z−1} ≠ σ^i_z}.
X := U ∖ z avoids {z−1, z, z+1} and has k blocks (K and the other k − 1 vertices of Z), so Lemma B gives ≤ V − 3 − k. Its
only slots with both vertices in X are the ℓ − 1 block edges (y_i, y_{i+1}), all on z's path. In both maps of B_z, y_i and
y_{i+1} are negated together or not at all, so for that slot p = σ^i_{z−1} and q = σ^i_z, and by Lemma M it covers in
neither map if they differ. ∎

**Coupling at each z.** Let E_z be the set of block edges i with σ^i_{z−1} = σ^i_z. Relative to the bounds without the
e's and d's, the loss in 4S at z is [1 ∈ E_z] (from Q_1) + [ℓ−1 ∈ E_z] (from Q_ℓ) + 2(ℓ − 1 − |E_z|) (from 2B_z). This is
≥ 2: if E_z contains all edges, the first two terms give 2 (edges 1 and ℓ−1 are distinct since ℓ ≥ 3); otherwise the last
term is ≥ 2. (For ℓ = 2 this is Theorem Q's "4S loses 2 per z".)

**Conclusion.** 4S ≤ 2[2c + 2(n−ℓ+2−2k) + 2k] + Σ_{j=2}^{ℓ−1} I_j + 2k(n+1−k) − 2k = F. Under the hypothesis
F ≤ 4⌊h(V−2−h)/2⌋ + 3, so S ≤ ⌊h(V−2−h)/2⌋ as S is an integer. The lower bound is the mirror image. Parity of V is not
used; the corollary uses (A2) at odd V, where h(V−2−h)/2 = f_b(h) is an integer. ∎

### 2.2 Reach

Cases at odd V with h ≤ b + 1 (`logs/reach.txt`; the counts include ℓ = 2, i.e. Theorem Q): Theorem B and Theorem Q leave
unproved 1 of 4 shapes (ℓ, k) at V = 9, 2 of 8 at V = 11, 3 of 13 at V = 13 and 5 of 19 at V = 15:
V = 9: (4,0); V = 11: (4,1), (5,0); V = 13: (3,2), (4,2), (5,1); V = 15: (3,3), (4,2), (4,3), (5,2), (6,1).
They have h near b with k ≥ 1, or are long pure blocks at V ≤ 11. For all of them the four-ordering sum still gives the
bound at pattern level (`logs/grid.txt`, V ≤ 13 complete, V = 15 partial), but the proof would need the coupling between
consecutive block vertices that the lemmas above do not use: for a pure block of 3, the joint pattern maximum of
Q_1 + Q_2 + Q_3 is 4n, against 5n + 1 for the sum of the separate maxima (V = 9, 11, 13; `logs/blockmax.txt`,
`logs/pieces.txt`). The block of 4 plus one far vertex at V = 13, (ℓ, k) = (4, 1), which the scoping found to be needed
there, is proved.

## 3. Checks

- **Theorem G at pattern level** (the encoder `../n4-sparse-and-V14/solver/pat.py`, fans `pat.Enc.fan`, side +1):
  - each step (`solver/lemmas.py`, `logs/lemmas.txt`, V = 9, 11, …, 17; 19 checks per V, all OK): the four piece bounds by
    the value of e, each attained (SAT at the bound, UNSAT one above); L4, L4′, L5, L5′ (the negation of each conclusion
    is UNSAT under its hypothesis); controls: both branches (A)/(B) and (A′)/(B′) are SAT with tightness;
  - the four orderings alone (`solver/final.py`, `logs/final.txt`, V = 7, 9, …, 19): 4S ≥ 16b − 20 is SAT without the
    window conditions and 4S ≥ 16b − 19 is UNSAT; with the conditions on W₁ and W₂, 4S ≥ 16b − 20 is UNSAT for every
    V ≥ 9 and SAT at V = 7; each window alone is not enough;
  - the last step is sign logic (`solver/logic.py`, `logs/logic.txt`): of the assignments of the signs involved, exactly
    2 satisfy L4–L5′, one with W₁ totally cyclic, the other with W₂.
- **Theorem G on real maps, exact integer arithmetic, independent of the encoder** (`verify/realchk.py`,
  `logs/realchk.txt`): 300 random general maps and 300 random lifted configurations at each of V = 9, 11, 13; on each,
  S by the twist-cost formula equals deg C − deg C^(U), the identity of Step 0, the four piece bounds in absolute value,
  and |S| ≤ 4b − 6 on lifted maps; no failure. Random maps are far from equality; the hill climbs (`verify/climb.py`,
  `logs/climb1.txt`, `logs/climb2.txt`) re-check every improvement, reach S = ±(4b − 6) at V = 9, 11 on general maps
  with pieces at their bounds, and found the V = 9 example.
- **Theorem B at pattern level** (`solver/lemB.py`, `logs/lemB.txt`, `logs/lemB15.txt`): V = 9, 11, 13, 15, all ℓ = 3..5
  and k ≤ 2 with h ≤ b + 1, two random admissible placements of Z each; L1 and L1′ for every subset of Z with σ-equality
  imposed, L2 for every interior j, L3 for every equality pattern of the block edges. 583 checks, 0 violations; all 263
  L1/L2 bounds are attained. The four-ordering sum (`solver/grid.py`, `logs/grid.txt`): pattern maximum ≤ the target on
  the whole grid (V ≤ 13 complete, V = 15 partial), including the cases Theorem B does not prove.
- **Theorem B on real maps, exact** (`verify/realB.py`, `logs/realB.txt`): 320 random maps (half of them lifted point
  configurations), 8 shapes, V = 9..13: the identity of Step 0 and L1, L1′, L2, L3 in absolute value; no failure.
- **Referee** (own code from the definitions, `referee/G-B-scope/referee-code/out/`): exhaustive brute force of every piece
  of Theorem G in the slot model at V = 9, 11 (maxima equal to the bounds; every tight assignment satisfies L4–L5′, both
  branches occur); own SAT encoder: Theorem G (a) and (b) at pattern level, V = 7..17; the window identities on random
  maps; the V = 9 witness recomputed (U is a half-space set, deg = −6); real maps and climbs. Theorem B: brute force of
  L1, L1′, L2, L3 (exact maxima equal to the bounds, including L3 for every d), the corrected (b′) condition (agrees with
  the slot's actual total in all cases), SAT maxima of the four-ordering sum (agree with `logs/grid.txt`), coupling loss
  exactly 2k in all 14 cases with k ≥ 1, real maps and climbs; no failure. All our logs were rerun identically.

## 4. What is open

- **Theorem B near h = b with far vertices.** It needs the coupling between consecutive block vertices (§2.2); a
  parity argument of the kind used for Theorem A of the ninth addendum is the natural candidate.
- **Several blocks.** The family B\* (blocks pairwise at distance ≥ 4, far vertices at distance ≥ 3) satisfies the law
  at pattern level in the survey and is the next shape the scoping asks for; then a block and a pair with a gap of 2
  between them (needed at V = 17 in the scoping). Gaps of 2 need geometry, as in Theorem G.
- **The exact maximum for the shape {−2, 0, 1, 3}** at V ≥ 11 (relaxation: 9, 12, 16 at V = 11, 13, 15) is not
  explained; supersets of this shape (h = 5 needs the Grassmann–Plücker relations), pairs spaced 3 apart, even V.
- Hence still not the maximal degree on C(V,4) at odd V (the constant 1/8 for cyclic polytopes). [scoping/](scoping/README.md)
  reformulates it as a covering statement: every map has a half-space set of size ≤ b + 1 whose shape has a proved bound.
  At V = 9 and 11 Theorems P and Q already cover every configuration and labeling tested; at V = 13, 15, 17 the shapes
  needed grow with V.

## 5. Files

- `solver/` — pattern-level scripts (need python-sat; `sharp2.py`, `proj.py`, `enc4.py` also numpy). They use the encoder
  `../n4-sparse-and-V14/solver/pat.py`, found automatically. Theorem G: `lemmas.py V`, `final.py V`, `logic.py`,
  `sharp2.py V` (full relaxation; `enc4.py` adds the Radon and GP groups to `pat.py`), and the exploration `q4.py`,
  `eqcase.py`, `q4forced.py`, `proj.py`. Theorem B: `lemB.py V …`, `grid.py V`, `pieces.py`, `couple.py`, `blockmax.py V`,
  `reach.py V`, with `lin.py`, `ords.py` (helpers) and `probe.py` (exploration).
- `verify/` — exact integer checks, stdlib only: `exact.py` (copy of the ninth addendum's), `realchk.py [maps]`,
  `climb.py V lifted|general steps seed ±1` (Theorem G), `realB.py [maps per shape]` (Theorem B).
- `logs/` — outputs quoted above; `COMMANDS.txt` gives the command for each. `data/sharp_V9.json` — the V = 9 map with
  |deg| = 4b − 6 on this shape.
- `scoping/` — the exploratory covering computation, with its own README, code and logs.
- `referee/` — the cold review: the claims as submitted, the report, and the referee's code and outputs.
- Every script runs with `python3 -I <script>` from any folder.
