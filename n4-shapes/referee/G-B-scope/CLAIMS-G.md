# CLAIMS for cold review: the depth law for the shape {−2, 0, 1, 3} at odd V ≥ 9 (2026-12-01, 13:10–14:00 PT, Opus)

**Status: hand proof plus computer checks of every step, from one session. NOT cold-reviewed, NOT published.**
Asked by Bear: the start-doc plan for the shape {−2, 0, 1, 3}. Code and logs are in the review bundle
(`code/`, `logs/`), and the command for each log is in `logs/COMMANDS.txt`.

In one sentence: **if a half-space set of C at odd V ≥ 9 has the shape {−2, 0, 1, 3}, then |deg C| ≤ 4b − 6 = f_b(4).**
The proof is Theorem Q's four-ordering identity with steps (i) and (ii) redone for vertices at distance 2 from the pair.
That bounds 4S by 16b − 22 + e₃ + e₋₂. In the one remaining case, the equality case, either the five vectors 0..4 or the
five vectors −3..1 of C^(U) are *totally cyclic*, and five vectors in a closed half-space with one of them strictly
inside never are.

## 0. Setting (published addenda 7–9; what may be assumed)

- C(V,4): vertices 0, …, V−1 in cyclic order, indices mod V. Facets: all {i, i+1, j, j+1} with the two cyclic edges
  disjoint (blocks {i, …, i+3} included). A **map**: C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero.
  **[a, b, c, d] := sign det(C_a, C_b, C_c, C_d)**, with rows in this order (every sign below is written this way).
  s{i, i+1, j, j+1} := [i, i+1, j, j+1] (the two edges may be listed in either order, since swapping two pairs is an even permutation).
  deg C, the link degree w_y, C^(N) (the vectors of N negated), b := ⌊(V−3)/2⌋ and S(U) := deg C − deg C^(U) are as in
  addendum 9 §0.
- **(A1)** For every ordering (u_1, …, u_h) of U: S(U) = Σ_i w_{u_i}(C^(u_1, …, u_{i−1})).
- **(A2)** If U is a half-space set of C (a linear ℓ with ℓ(C_u) > 0 on U and ℓ(C_k) ≤ 0 off U), then deg C = S(U).
- **Lemma M (addendum 9, reviewed).** Fan of y: apex y − 1, direction −C_{y+1}. Its slots are the edges (j, j+1) for
  j = y+2, …, y−3, which lie on the path y+2, …, y−2. Put p_j := s{y−1, y, j, j+1}, q_j := s{y, y+1, j, j+1}, and
  τ_k := [y−1, y, k, y+1] for k on the path. **Slot j covers ⟺ p_j = q_j = τ_{j+1} = −τ_j; it then contributes p_j to w_y.**
  In C^(N) with y ∉ N, and ε_k := −1 for k ∈ N, +1 otherwise: p_j ↦ p_j ε_{y−1} ε_j ε_{j+1}, q_j ↦ q_j ε_{y+1} ε_j ε_{j+1},
  τ_k ↦ τ_k ε_{y−1} ε_{y+1} ε_k.
- **Lemma B (addendum 9, reviewed).** If X ∩ {y−1, y, y+1} = ∅, then |w_y(M) + w_y(M^(X))| ≤ V − 3 − (number of blocks of X) for
  every map M. The proof adds up these bounds: each segment of path vertices outside X (slots with one vertex in X
  are attached to the segment of their other endpoint) contributes at most its length, and each slot with both
  vertices in X contributes at most 1 (it never covers in both maps).
- **Depth law** at h = 4: a half-space set of size 4 forces |deg C| ≤ f_b(4) = 4b − 6, for 4 ≤ b + 1. (For h = b + 1 the
  law takes the same value as at h = b.)

**Fixed notation for the whole note:** U := {y, x, z₁, z₂} with **y = 0, x = 1, z₁ = 3, z₂ = −2**, and Z := {3, −2}.
Further:
- σ_j := s{0, 1, j, j+1}, for j = 2, …, V−2;
- e₃ := [σ₂ = σ₃] and e₋₂ := [σ₋₃ = σ₋₂] (Iverson brackets);
- ρ_j := s{1, 2, j, j+1}.
- W₁ := (0, 1, 2, 3, 4) and W₂ := (−3, −2, −1, 0, 1), the two **windows**: the pair plus the next three vertices on
  each side.
- Five vectors v_0, …, v_4 in general position satisfy Σ_i λ_i v_i = 0 with λ_i := (−1)^i det(v_0, …, v̂_i, …, v_4)
  (Cramer). They are **totally cyclic** if all λ_i have the same sign.

## 1. Statements

**Theorem G (every map).** V odd, **V ≥ 9**, U = {−2, 0, 1, 3}. For every map C:
 (a) 4·S(U) ≤ 16b − 22 + e₃ + e₋₂, so S(U) ≤ 4b − 5;
 (b) if S(U) = 4b − 5, then the vectors of W₁ or the vectors of W₂ are totally cyclic, with every λ_i = +1.
The mirror image gives S(U) ≥ −(4b − 5), and if S(U) = −(4b − 5) one of the windows is totally cyclic with every
λ_i = −1. A mirror image changes every sign and keeps e₃, e₋₂.

**Corollary G.** V odd, V ≥ 9. If a half-space set of C has the shape {−2, 0, 1, 3} (up to rotation and reflection of the
cycle; the shape is its own reflection, so a rotation suffices), then **|deg C| ≤ 4b − 6 = f_b(4)**: the depth law.

*Proof of the corollary from the theorem.* Rotate so that U = {−2, 0, 1, 3}. Let L := C^(U). By (A2), deg C = S_C(U).
Also S_L(U) = deg L − deg C, and deg L = 0: every vector of L has ℓ ≤ 0, and ℓ < 0 on U, so for generic u with ℓ(u) > 0
no open cone of four vectors of L contains u. Hence |deg C| = |S_L(U)|. Suppose |S_L(U)| ≥ 4b − 5. By Theorem G
applied to L (or to its mirror image), some window W ∈ {W₁, W₂} of L has Σ λ_i L_{w_i} = 0 with all λ_i of one sign.
Apply ℓ: Σ λ_i ℓ(L_{w_i}) = 0. But every ℓ(L_{w_i}) ≤ 0, and W contains 0 ∈ U with ℓ(L_0) < 0, a contradiction.
(No perturbation and no affine picture are needed.) ∎

**Remarks (computed, not proved).**
- *Sharpness.* In the full relaxation ((R) on all 5-sets, GP on all 6-sets, all orderings, both fans), the maximum of
  S for this U is 6, 9, 12, 16 at V = 9, 11, 13, 15, that is, 4b − 6, 4b − 7, 4b − 8, 4b − 8 (`logs/sharp.txt`). The
  relaxation is valid for lifted maps, so at V = 11, 13, 15 the depth-law value is **not** attained on this shape. This
  is a computer answer with no proof certificate. **At V = 9 the bound is attained:** a
  hill climb found nine integer points (`data/sharp_V9.json`). With C_k = (P_k, 1) off U and −(P_k, 1) on U, the set U
  is a half-space set and deg C = −6 = −(4b − 6), computed exactly. At V = 11 the climb reached 7.
- *V = 7 is excluded.* There the proof breaks (the slots (4,5) and (−4,−3) contain Z vertices). The four-ordering
  bound with both windows' Radon conditions is still SAT at 4b − 5 = 3, and the full relaxation also allows S = 3 > 2
  (`logs/final.txt`, `logs/sharp.txt`). At V = 7, h = 4 > b + 1, so the depth law does not claim this case.
- *Even V:* not covered. Part (a) gives only 4b − 3 there.

## 2. Proof of Theorem G (a)

**Step 0 (identity; as in Theorem Q).** Apply (A1) to the orderings (y, x, z₁, z₂), (x, y, z₁, z₂), (z₂, z₁, x, y) and
(z₂, z₁, y, x), and add:
 **4S = Q_y + Q_x + 2B₃ + 2B₋₂**, where
 Q_y := Σ_{a,c ∈ {0,1}} w_y(C^(x^a Z^c)) (x negated iff a = 1; both vertices of Z negated iff c = 1),
 Q_x := Σ_{a,c} w_x(C^(y^a Z^c)),
 B₃ := w₃(C^(−2)) + w₃(C^(0,1)) and B₋₂ := w₋₂(C) + w₋₂(C^(0,1,3)).
(The y-terms of the four orderings are w_y(C), w_y(C^(x)), w_y(C^(Z∪x)) and w_y(C^(Z)), and similarly for x. The term
of z₁ = 3 is w₃(C^(0,1)) twice and w₃(C^(−2)) twice. The term of z₂ = −2 is w₋₂(C^(0,1,3)) twice and w₋₂(C) twice.)

**Step 1: Q_y ≤ 2V − 11 − e₃.** Fan of y = 0: apex −1, direction −C₁. Its path is 2, …, −2, with V − 4 slots.
p_j = s{−1, 0, j, j+1}, q_j = σ_j and τ_k = [−1, 0, k, 1]. In C^(x^a Z^c), put A := (−1)^a and Γ := (−1)^c. Since
−1 ∉ U and 1 = x:
 p_j ↦ p_j ε_j ε_{j+1}, q_j ↦ σ_j A ε_j ε_{j+1}, τ_k ↦ τ_k A ε_k, with ε_k = Γ for k ∈ Z and 1 otherwise.
The **Z-slots** of y are (2,3), (3,4) and (−3,−2). The other V − 7 slots are **free slots** (j = 4, …, −4); this list
uses V ≥ 9.
- A free slot covers iff p_j = σ_j A = τ_{j+1} A = −τ_j A. That happens for at most one a, and then for both c, so it
  contributes **2p_j·[σ_j = τ_{j+1} = −τ_j]** ≤ 2.
- Slot (2,3) covers iff p₂Γ = σ₂AΓ = τ₃AΓ = −τ₂A. This needs **σ₂ = τ₃** and fixes a and c, so it contributes at most 1.
- Slot (3,4) covers iff p₃Γ = σ₃AΓ = τ₄A = −τ₃AΓ. This needs **σ₃ = −τ₃** and fixes a and c, so it contributes at most 1.
  Both slots covering would need σ₂ = −σ₃, so **slots (2,3) and (3,4) together contribute at most 2 − e₃**.
- Slot (−3,−2) covers iff p₋₃Γ = σ₋₃AΓ = τ₋₂AΓ = −τ₋₃A. This fixes a and c, so it contributes at most 1.
  Solving: σ₋₃ = τ₋₂, A = p₋₃σ₋₃, Γ = −τ₋₃σ₋₃, and the **contribution is p₋₃Γ = −p₋₃ τ₋₃ σ₋₃**.
Total: Q_y ≤ 2(V − 7) + (2 − e₃) + 1 = 2V − 11 − e₃.

**Step 2: Q_x ≤ 2V − 11 − e₋₂.** Fan of x = 1: apex 0 = y, direction −C₂. Its path is 3, …, −1.
p′_j = σ_j, q′_j = ρ_j and τ′_k = [0, 1, k, 2]. In C^(y^a Z^c) (2 ∉ U):
 p′_j ↦ σ_j A ε_j ε_{j+1}, q′_j ↦ ρ_j ε_j ε_{j+1}, τ′_k ↦ τ′_k A ε_k.
The Z-slots of x are (3,4), (−3,−2) and (−2,−1). The free slots are again j = 4, …, −4.
- A free slot covers iff σ_j A = ρ_j = τ′_{j+1} A = −τ′_j A. That happens for at most one a, and then for both c, so it
  contributes **2ρ_j·[σ_j = τ′_{j+1} = −τ′_j]**.
- Slot (3,4) covers iff σ₃AΓ = ρ₃Γ = τ′₄A = −τ′₃AΓ. This needs σ₃ = −τ′₃. Since τ′₃ = [0,1,3,2] = −σ₂, that is
  σ₃ = σ₂. It fixes A = ρ₃σ₃ and Γ = τ′₄σ₃, and the **contribution is σ₃AΓ = ρ₃ τ′₄ σ₃** (at most 1).
- Slot (−3,−2) needs σ₋₃ = τ′₋₂, and slot (−2,−1) needs σ₋₂ = −τ′₋₂. Each fixes a and c, so each contributes at most 1,
  and **together they contribute at most 2 − e₋₂**.
Total: Q_x ≤ 2(V − 7) + 1 + (2 − e₋₂) = 2V − 11 − e₋₂.

**Step 3: B₃ ≤ V − 6 + e₃ and B₋₂ ≤ V − 6 + e₋₂.**
- *B₃.* Fan of 3: apex 2, direction −C₄, path 5, …, 1. Take X := U ∖ 3 = {−2, 0, 1}. X is disjoint from {2, 3, 4} and
  has 2 blocks, {−2} and {0, 1} (they are separate because −1 ∉ X). The two maps M := C^(−2) and M^(X) = C^(0,1) differ by
  negating X. Lemma B gives B₃ ≤ V − 5. The only slot with both vertices in X is (0,1). In both maps its
  p = s{2,3,0,1} = σ₂ and its q = s{3,4,0,1} = σ₃, because 0 and 1 are negated together or not at all. By Lemma M it
  covers in neither map if σ₂ ≠ σ₃. So B₃ ≤ V − 5 − (1 − e₃).
- *B₋₂.* Fan of −2: apex −3, direction −C₋₁, path 0, …, −4. Take X := {0, 1, 3}. X is disjoint from {−3, −2, −1} and has
  2 blocks, {0, 1} and {3}. The maps are C and C^(0,1,3), and the slot (0,1) has p = σ₋₃ and q = σ₋₂. The same
  argument gives B₋₂ ≤ V − 5 − (1 − e₋₂).

**Conclusion of (a).** 4S ≤ (2V − 11 − e₃) + (2V − 11 − e₋₂) + 2(V − 6 + e₃) + 2(V − 6 + e₋₂) = 8V − 46 + e₃ + e₋₂.
At odd V = 2b + 3 this is 16b − 22 + e₃ + e₋₂ ≤ 16b − 20, so S ≤ 4b − 5. ∎

Compared with Theorem Q: there, both slots at z lie in both fans, and σ_{z−1} = σ_z costs Q_y and Q_x one unit each.
Here z₁ = 3 is the first vertex of x's path and z₂ = −2 is the last vertex of y's path, so each coupling costs only
one of Q_y, Q_x. That is the unit by which sign patterns reach 4b − 5.

## 3. Proof of Theorem G (b): the equality case

Let S = 4b − 5, so 4S = 16b − 20. By Steps 1–3 and the conclusion of (a), **e₃ = e₋₂ = 1, Q_y = Q_x = 2V − 12,
B₃ = B₋₂ = V − 5**, and every bound in Steps 1–3 holds with equality, piece by piece.

**L4 (B₃ tight).** In Lemma B's bound, every piece is at its maximum. So the slot (0,1) of the fan of 3 contributes +1:
it covers in exactly one of M = C^(−2), M^(X) = C^(0,1), with p = σ₂ = +1. In the fan of 3, τ^(3)_k := [2, 3, k, 4].
For k ∈ {0, 1} this sign is unchanged in C^(−2) and negated in C^(0,1). Hence **σ₂ = σ₃ = +1** and either
 **(A)** [2,3,1,4] = +1 and [2,3,0,4] = −1 (covers in C^(−2)), or **(B)** [2,3,1,4] = −1 and [2,3,0,4] = +1 (covers in C^(0,1)).

**L4′ (B₋₂ tight).** In the same way the slot (0,1) of the fan of −2 contributes +1, so **σ₋₃ = σ₋₂ = +1**. With
τ^(−2)_k := [−3, −2, k, −1], either
 **(A′)** [−3,−2,1,−1] = +1 and [−3,−2,0,−1] = −1 (covers in C), or **(B′)** [−3,−2,1,−1] = −1 and [−3,−2,0,−1] = +1 (covers in C^(0,1,3)).

**L5 (Q_x tight).** Slot (3,4) of the fan of x contributes +1, so **ρ₃ τ′₄ σ₃ = +1**, that is τ′₄ = ρ₃ = [1,2,3,4] (σ₃ = +1).
The free slot (4,5) contributes +2, so **σ₄ = τ′₅ = −τ′₄**. This uses V ≥ 9: then 5 ∉ Z.

**L5′ (Q_y tight).** Slot (−3,−2) of the fan of y contributes +1, so −p₋₃ τ₋₃ σ₋₃ = +1, that is **τ₋₃ = −p₋₃**
(σ₋₃ = +1). Every free slot j = 4, …, −4 contributes +2, so **σ_j = τ_{j+1} = −τ_j**. For two consecutive free slots,
σ_{j+1} = −τ_{j+1} = −σ_j, so **σ alternates on 4, 5, …, −4**, and **σ₋₄ = τ₋₃** (this uses the free slot (−4,−3)).
The list 4, …, −4 has V − 7 entries, an **even number at odd V**, so **σ₋₄ = −σ₄**.

**Signs of the windows.** For W₁ = (0,1,2,3,4) the Cramer coefficients are
 λ₀ = [1,2,3,4] = ρ₃ = [2,3,1,4], λ₁ = −[0,2,3,4] = −[2,3,0,4], λ₂ = [0,1,3,4] = σ₃, λ₃ = −[0,1,2,4] = τ′₄, λ₄ = [0,1,2,3] = σ₂.
For W₂ = (−3,−2,−1,0,1):
 λ′₀ = [−2,−1,0,1] = σ₋₂, λ′₁ = −[−3,−1,0,1] = −τ₋₃, λ′₂ = [−3,−2,0,1] = σ₋₃, λ′₃ = −[−3,−2,−1,1] = [−3,−2,1,−1],
 λ′₄ = [−3,−2,−1,0] = −[−3,−2,0,−1] = p₋₃.
(Each identity is one permutation of the rows: for example [2,3,0,4] = [0,2,3,4] by an even permutation, and
τ₋₃ = [−1,0,−3,1] = [−3,−1,0,1].)

**Case (A).** [2,3,1,4] = +1, so ρ₃ = +1, so τ′₄ = +1 by L5. Also −[2,3,0,4] = +1 and σ₂ = σ₃ = +1. So
**λ = (+,+,+,+,+): W₁ is totally cyclic.**
**Case (A′).** [−3,−2,0,−1] = −1, so p₋₃ = +1, so τ₋₃ = −1 by L5′. Then λ′ = (σ₋₂, −τ₋₃, σ₋₃, [−3,−2,1,−1], p₋₃) =
(+,+,+,+,+): **W₂ is totally cyclic.**
**(B) and (B′) together are impossible.** (B) gives ρ₃ = −1, so τ′₄ = −1 (L5), so **σ₄ = +1**. (B′) gives p₋₃ = −1, so
τ₋₃ = +1 (L5′), so **σ₋₄ = +1**. But σ₋₄ = −σ₄ (L5′, odd V). ∎
So (A) or (A′) holds, and one window is totally cyclic with all λ_i = +1.

## 4. Where each hypothesis is used
- Odd V: only in σ₋₄ = −σ₄ (the alternation over an even number of indices) and in 8V − 46 = 16b − 22.
- V ≥ 9: so that the free slots j = 4, …, −4 exist and avoid Z ((4,5) and (−4,−3) contain no vertex of Z).
- Half-space: only in the corollary, through "five vectors with ℓ ≤ 0, one with ℓ < 0, are never totally cyclic".
- Which relations beyond sign patterns are used: exactly the two windows' "not totally cyclic" conditions. This agrees
  with the minimal-core result of the groundwork record (`topdeg-gap2-windows-2026-12-01.md`).

## 5. Checks (bundle `code/`, `logs/`; all at pattern level use the cold-reviewed encoder `pat.Enc.fan`, side +1)
1. **Each step at pattern level** (`lemmas.py`, `logs/lemmas.txt`, V = 9, 11, 13, 15, 17; 19 checks per V, all OK):
   - the four piece bounds by the value of e, each attained (SAT at the bound, UNSAT one above);
   - L4, L4′, L5, L5′ as stated (the negation of each conclusion is UNSAT under its hypothesis);
   - controls: both branches (A)/(B) and (A′)/(B′) are SAT with tightness.
2. **The theorem with only the four orderings** (`final.py`, `logs/final.txt`, V = 7, 9, …, 19):
   4S ≥ 16b − 20 is SAT without Radon (control) and 4S ≥ 16b − 19 is UNSAT. With the Radon conditions on W₁ and W₂
   it is UNSAT for every V ≥ 9, and SAT at V = 7. Each window alone is not enough. The all-plus circuit on W₁ is
   possible; the all-minus one is not.
3. **The last step is sign logic** (`logic.py`, `logs/logic.txt`): brute force over the 12 signs involved. Exactly 2
   assignments satisfy L4–L5′; one has W₁ totally cyclic, the other W₂. These match the two global pattern
   solutions of the groundwork record.
4. **Real maps, exact integer arithmetic, independent of the encoder** (`realchk.py`, `logs/realchk.txt`; it uses
   `verify/exact.py` of addendum 9). 300 random general maps and 300 random lifted configurations at each of
   V = 9, 11, 13, 1,800 maps in all. Checked on each: S by the twist-cost formula equals deg C − deg C^(U); the identity
   of Step 0; the four piece bounds in absolute value; |S| ≤ 4b − 6 on lifted maps. No failure.
   Hill climbs (`climb.py`, `logs/climb*.txt`) re-check every improvement, and found the V = 9 example above. General maps reach S = ±(4b − 6) at
   V = 9, 11, with pieces at their bounds (e.g. V = 11: Q_y = Q_x = −10 = −(2V − 12), B₃ = −6). No failure.
5. **Relaxation maximum** (`sharp2.py`, `logs/sharp.txt`): see the remarks in §1.

## 6. Not done / open
- Sharpness for this shape at V ≥ 11 (attained at V = 9; the relaxation says it is not attained at V = 11, 13, 15).
  The exact maximum for this shape (relaxation: 6, 9, 12, 16) is not explained.
- Supersets (h = 5 needs GP relations: groundwork §3), pairs spaced 3, even V.
