import Mathlib

/-!
# The question about edge-disjoint triangles, stated exactly

A convex 4-dimensional shape with corners `p₁, …, pₙ` in ordinary 4-space is described here by the
vectors `(p₁, 1), …, (pₙ, 1)` in 5-space.  A triangle of the surface of the shape is then a triple of
these vectors on which some linear function vanishes while it is positive on all the others.
Texts: P672 (definitions, reduction), P652 (edge-disjoint families).
-/
open Finset Filter Asymptotics Topology

namespace Shapes

/-- Vectors in 5-space. -/
abbrev V5 := Fin 5 → ℝ

/-- A CONFIGURATION: a finite set of vectors in 5-space such that
* any at most five of them are linearly independent (general position),
* some linear function is positive on all of them (they lie in an open half-space). -/
structure Config (X : Finset V5) : Prop where
  indep : ∀ S ⊆ X, S.card ≤ 5 → LinearIndepOn ℝ id (S : Set V5)
  half : ∃ f : V5 →ₗ[ℝ] ℝ, ∀ x ∈ X, 0 < f x

/-- A FACE (triangle) of `X`: three vectors of `X` on which some linear function vanishes, while it is
positive on all other vectors of `X`. -/
def IsFace (X t : Finset V5) : Prop :=
  t ⊆ X ∧ t.card = 3 ∧ ∃ y : V5 →ₗ[ℝ] ℝ, (∀ x ∈ t, y x = 0) ∧ ∀ x ∈ X, x ∉ t → 0 < y x

/-- An EDGE-DISJOINT ("linear") FAMILY: a finite set of faces of `X`, no two of which have two corners
in common. -/
structure LinFam (X : Finset V5) (T : Finset (Finset V5)) : Prop where
  face : ∀ t ∈ T, IsFace X t
  lin : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (t ∩ t').card ≤ 1

/-- The possible sizes of edge-disjoint families of configurations with at most `n` vectors. -/
def famSizes (n : ℕ) : Set ℕ :=
  {k | ∃ X T, Config X ∧ X.card ≤ n ∧ LinFam X T ∧ T.card = k}

/-- `L n`: the largest number of pairwise edge-disjoint faces in a configuration of at most `n` vectors. -/
noncomputable def L (n : ℕ) : ℕ := sSup (famSizes n)

/-- **(LOW\*)**: `L n` grows more slowly than `n²`. -/
def LOWstar : Prop := (fun n : ℕ => (L n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ 2

/-- A triangle with two corners in the group `A` and one corner in the group `B`. -/
def TwoOne (A B t : Finset V5) : Prop := ∃ a ∈ A, ∃ a' ∈ A, ∃ b ∈ B, t = {a, a', b}

/-- The possible sizes of edge-disjoint families of faces with two corners in `A` and one in `B`, for
configurations `A ∪ B` of at most `n` vectors with `A` inside `O₁` and `B` inside `O₂`. -/
def famSizes2 (O₁ O₂ : Set V5) (n : ℕ) : Set ℕ :=
  {k | ∃ A B T, Config (A ∪ B) ∧ (A ∪ B).card ≤ n ∧ (A : Set V5) ⊆ O₁ ∧ (B : Set V5) ⊆ O₂ ∧
    LinFam (A ∪ B) T ∧ (∀ t ∈ T, TwoOne A B t) ∧ T.card = k}

/-- `lam2 O₁ O₂ n`: the largest such number (`λ2_O(n)` in P672). -/
noncomputable def lam2 (O₁ O₂ : Set V5) (n : ℕ) : ℕ := sSup (famSizes2 O₁ O₂ n)

/-- The first two unit vectors of 5-space, the centres of the two groups. -/
def e1 : V5 := ![1, 0, 0, 0, 0]
def e2 : V5 := ![0, 1, 0, 0, 0]

/-- **(2C)**, the two-groups statement: for SOME neighbourhoods `O₁` of `e1` and `O₂` of `e2` (for
example two small balls), `lam2 O₁ O₂ n` grows more slowly than `n²`. -/
def TwoC : Prop := ∃ O₁ ∈ 𝓝 e1, ∃ O₂ ∈ 𝓝 e2,
  (fun n : ℕ => (lam2 O₁ O₂ n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ 2

/-! ## Deleting points keeps configurations and faces (F2) -/

lemma Config.mono {X Y : Finset V5} (h : Config X) (hY : Y ⊆ X) : Config Y :=
  ⟨fun S hS => h.indep S (hS.trans hY), let ⟨f, hf⟩ := h.half; ⟨f, fun x hx => hf x (hY hx)⟩⟩

lemma IsFace.mono {X Y t : Finset V5} (h : IsFace X t) (hY : Y ⊆ X) (ht : t ⊆ Y) : IsFace Y t :=
  let ⟨_, h2, y, h3, h4⟩ := h
  ⟨ht, h2, y, h3, fun x hx => h4 x (hY hx)⟩

lemma LinFam.mono {X Y : Finset V5} {T U : Finset (Finset V5)} (h : LinFam X T) (hY : Y ⊆ X)
    (hU : U ⊆ T) (ht : ∀ t ∈ U, t ⊆ Y) : LinFam Y U :=
  ⟨fun t hU' => (h.face t (hU hU')).mono hY (ht t hU'), fun t h1 t' h2 => h.lin t (hU h1) t' (hU h2)⟩

/-! ## Counting by pairs -/

/-- If every member of an edge-disjoint family contains a pair from the list `P`, there are at most
`|P|` members. -/
lemma LinFam.card_le_pairs {X : Finset V5} {T U : Finset (Finset V5)} (h : LinFam X T) (hU : U ⊆ T)
    (P : Finset (Finset V5)) (hP : ∀ t ∈ U, ∃ p ∈ P, p ⊆ t ∧ p.card = 2) : U.card ≤ P.card := by
  choose! f hf using hP
  refine card_le_card_of_injOn f (fun t ht => (hf t ht).1) fun t ht t' ht' e => ?_
  by_contra hne
  have h1 := h.lin t (hU ht) t' (hU ht') hne
  have h2 : f t ⊆ t ∩ t' := subset_inter (hf t ht).2.1 (e ▸ (hf t' ht').2.1)
  have := card_le_card h2
  rw [(hf t ht).2.2] at this
  omega

/-- Every pair lies in at most one member and every member has three pairs. -/
lemma LinFam.three_mul_card_le {X : Finset V5} {T : Finset (Finset V5)} (h : LinFam X T) :
    3 * T.card ≤ X.card.choose 2 := by
  have h1 : (T.biUnion fun t => t.powersetCard 2) ⊆ X.powersetCard 2 := by
    intro p hp
    obtain ⟨t, ht, hp⟩ := mem_biUnion.mp hp
    rw [mem_powersetCard] at hp ⊢
    exact ⟨hp.1.trans (h.face t ht).1, hp.2⟩
  have h2 := card_le_card h1
  rw [card_powersetCard, card_biUnion] at h2
  · rw [sum_congr rfl (fun t ht => by rw [card_powersetCard, (h.face t ht).2.1]; rfl : ∀ t ∈ T, _ = 3)] at h2
    simpa [mul_comm] using h2
  · intro t ht t' ht' hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    rw [mem_powersetCard] at hp hp'
    have := card_le_card (subset_inter hp.1 hp'.1)
    have := h.lin t ht t' ht' hne
    omega

lemma famSizes_le {n k : ℕ} (hk : k ∈ famSizes n) : 6 * k ≤ n * (n - 1) := by
  obtain ⟨X, T, _, hX, hT, rfl⟩ := hk
  have h1 := hT.three_mul_card_le.trans (Nat.choose_le_choose 2 hX)
  have h2 : n.choose 2 * 2 ≤ n * (n - 1) := by rw [Nat.choose_two_right]; exact Nat.div_mul_le_self _ _
  omega

lemma config_empty : Config ∅ := ⟨fun S hS _ => by simp [subset_empty.mp hS], 0, by simp⟩

lemma zero_mem_famSizes (n : ℕ) : 0 ∈ famSizes n :=
  ⟨∅, ∅, config_empty, by simp, ⟨by simp, by simp⟩, rfl⟩

lemma bddAbove_famSizes (n : ℕ) : BddAbove (famSizes n) :=
  ⟨n * (n - 1), fun k hk => by have := famSizes_le hk; omega⟩

/-- The maximum in the definition of `L n` is attained. -/
lemma L_mem (n : ℕ) : L n ∈ famSizes n := Nat.sSup_mem ⟨0, zero_mem_famSizes n⟩ (bddAbove_famSizes n)

/-- Sanity check: `L n ≤ n(n-1)/6`. -/
theorem L_le (n : ℕ) : (L n : ℝ) ≤ n * (n - 1) / 6 := by
  have h := famSizes_le (L_mem n)
  rcases n with _ | n
  · simp at h ⊢; exact h
  · have : (6 * L (n + 1) : ℝ) ≤ (n + 1 : ℕ) * n := by exact_mod_cast h
    push_cast at this ⊢; linarith

/-- Every edge-disjoint family of a configuration of at most `n` vectors has at most `L n` members. -/
lemma LinFam.card_le_L {X : Finset V5} {T : Finset (Finset V5)} (h : LinFam X T) (hX : Config X) {n : ℕ}
    (hn : X.card ≤ n) : T.card ≤ L n :=
  le_csSup (bddAbove_famSizes n) ⟨X, T, hX, hn, h, rfl⟩

lemma L_mono : Monotone L := fun m n h => by
  obtain ⟨X, T, h1, h2, h3, h4⟩ := L_mem m
  rw [← h4]; exact h3.card_le_L h1 (h2.trans h)

lemma famSizes2_subset (O₁ O₂ : Set V5) (n : ℕ) : famSizes2 O₁ O₂ n ⊆ famSizes n := by
  rintro k ⟨A, B, T, h1, h2, _, _, h3, _, h4⟩
  exact ⟨_, T, h1, h2, h3, h4⟩

lemma zero_mem_famSizes2 (O₁ O₂ : Set V5) (n : ℕ) : 0 ∈ famSizes2 O₁ O₂ n :=
  ⟨∅, ∅, ∅, by simpa using config_empty, by simp, by simp, by simp, ⟨by simp, by simp⟩, by simp, rfl⟩

lemma bddAbove_famSizes2 (O₁ O₂ : Set V5) (n : ℕ) : BddAbove (famSizes2 O₁ O₂ n) :=
  (bddAbove_famSizes n).mono (famSizes2_subset O₁ O₂ n)

lemma lam2_mem (O₁ O₂ : Set V5) (n : ℕ) : lam2 O₁ O₂ n ∈ famSizes2 O₁ O₂ n :=
  Nat.sSup_mem ⟨0, zero_mem_famSizes2 O₁ O₂ n⟩ (bddAbove_famSizes2 O₁ O₂ n)

/-- The two-groups count never exceeds the full count. -/
lemma lam2_le_L (O₁ O₂ : Set V5) (n : ℕ) : lam2 O₁ O₂ n ≤ L n :=
  le_csSup (bddAbove_famSizes n) (famSizes2_subset O₁ O₂ n (lam2_mem O₁ O₂ n))

/-- Larger neighbourhoods allow at least as many triangles. -/
lemma lam2_mono_sets {O₁ O₂ P₁ P₂ : Set V5} (h1 : O₁ ⊆ P₁) (h2 : O₂ ⊆ P₂) (n : ℕ) :
    lam2 O₁ O₂ n ≤ lam2 P₁ P₂ n := by
  obtain ⟨A, B, T, a1, a2, a3, a4, a5⟩ := lam2_mem O₁ O₂ n
  exact le_csSup (bddAbove_famSizes2 _ _ n) ⟨A, B, T, a1, a2, a3.trans h1, a4.trans h2, a5⟩

end Shapes
