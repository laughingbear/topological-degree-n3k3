import LeanShapes.Defs

/-!
# Linear maps and positive scalings (F1 of P672)
An invertible linear map of all of 5-space, followed by multiplication of every single vector by its own
positive number, keeps configurations, faces and edge-disjoint families.
-/
open Finset Filter Topology

namespace Shapes

lemma Config.indepOn_scaled {X : Finset V5} (h : Config X) (g : V5 ≃ₗ[ℝ] V5) (c : V5 → ℝ)
    (hc : ∀ x ∈ X, 0 < c x) {S : Finset V5} (hS : S ⊆ X) (h5 : S.card ≤ 5) :
    LinearIndepOn ℝ (fun x => c x • g x) (S : Set V5) := by
  have h1 : LinearIndependent ℝ (fun x : (S : Set V5) => g x) :=
    (h.indep S hS h5).map' g.toLinearMap g.ker
  exact h1.units_smul fun x => Units.mk0 (c x) (hc x (hS x.2)).ne'

lemma Config.injOn_scaled {X : Finset V5} (h : Config X) (g : V5 ≃ₗ[ℝ] V5) (c : V5 → ℝ)
    (hc : ∀ x ∈ X, 0 < c x) : Set.InjOn (fun x => c x • g x) (X : Set V5) := by
  intro x hx y hy e
  have h2 : ({x, y} : Finset V5).card ≤ 5 := (card_le_two).trans (by norm_num)
  have := h.indepOn_scaled g c hc (S := {x, y}) (by
    intro z hz; rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [mem_singleton.mp hz]; exact hy) h2
  exact this.injOn (by simp) (by simp) e

section
variable {X : Finset V5} (h : Config X) (g : V5 ≃ₗ[ℝ] V5) (c : V5 → ℝ) (hc : ∀ x ∈ X, 0 < c x)
include h hc

lemma Config.image : Config (X.image fun x => c x • g x) := by
  have inj := h.injOn_scaled g c hc
  constructor
  · intro S hS h5
    obtain ⟨S', hS', rfl⟩ := Finset.subset_image_iff.mp hS
    rw [card_image_of_injOn (inj.mono hS')] at h5
    have := (h.indepOn_scaled g c hc (by exact_mod_cast hS') h5).id_image
    simpa using this
  · obtain ⟨f, hf⟩ := h.half
    refine ⟨f ∘ₗ g.symm.toLinearMap, fun x hx => ?_⟩
    revert hx; rw [mem_image]; rintro ⟨x, hx, rfl⟩
    simpa using mul_pos (hc x hx) (hf x hx)

lemma IsFace.image {t : Finset V5} (ht : IsFace X t) :
    IsFace (X.image fun x => c x • g x) (t.image fun x => c x • g x) := by
  have inj := h.injOn_scaled g c hc
  obtain ⟨h1, h2, y, h3, h4⟩ := ht
  refine ⟨image_subset_image h1, by rw [card_image_of_injOn (inj.mono h1), h2], y ∘ₗ g.symm.toLinearMap, ?_, ?_⟩
  · intro x hx
    revert hx; rw [mem_image]; rintro ⟨x, hx, rfl⟩
    simp [h3 x hx]
  · intro x hx hx'
    revert hx; rw [mem_image]; rintro ⟨x, hx, rfl⟩
    have := h4 x hx fun k => hx' (mem_image_of_mem _ k)
    simpa using mul_pos (hc x hx) this

lemma image_injOn_faces {T : Finset (Finset V5)} (hT : ∀ t ∈ T, t ⊆ X) :
    Set.InjOn (fun t : Finset V5 => t.image fun x => c x • g x) (T : Set (Finset V5)) := by
  intro t ht t' ht' e
  have inj := h.injOn_scaled g c hc
  have : (fun x => c x • g x) '' (t : Set V5) = (fun x => c x • g x) '' (t' : Set V5) := by
    have := congrArg (fun s : Finset V5 => (s : Set V5)) e
    simpa using this
  exact_mod_cast (inj.image_eq_image_iff (by exact_mod_cast hT t ht) (by exact_mod_cast hT t' ht')).mp this

lemma LinFam.image {T : Finset (Finset V5)} (hT : LinFam X T) :
    LinFam (X.image fun x => c x • g x) (T.image fun t => t.image fun x => c x • g x) := by
  have inj := h.injOn_scaled g c hc
  constructor
  · intro t ht
    revert ht; rw [mem_image]; rintro ⟨t, ht, rfl⟩
    exact (hT.face t ht).image h g c hc
  · intro t ht t' ht' hne
    revert ht; rw [mem_image]; rintro ⟨t, ht, rfl⟩
    revert ht'; rw [mem_image]; rintro ⟨t', ht', rfl⟩
    have a1 := (hT.face t ht).1
    have a2 := (hT.face t' ht').1
    have : (t.image fun x => c x • g x) ∩ (t'.image fun x => c x • g x) = (t ∩ t').image fun x => c x • g x := by
      rw [image_inter_of_injOn]
      exact inj.mono (by intro x hx; rcases hx with hx | hx; exacts [a1 hx, a2 hx])
    rw [this]
    exact card_image_le.trans (hT.lin t ht t' ht' fun k => hne (by rw [k]))

end

/-- If an invertible linear map `g` and positive scalings `c` bring `A` into `O₁` and `B` into `O₂`, then an
edge-disjoint family of faces with two corners in `A` and one in `B` has at most `lam2 O₁ O₂ n` members. -/
lemma card_le_lam2 {O₁ O₂ : Set V5} {n : ℕ} {X A B : Finset V5} {T : Finset (Finset V5)} (hX : Config X)
    (hn : X.card ≤ n) (hA : A ⊆ X) (hB : B ⊆ X) (hT : LinFam X T) (h21 : ∀ t ∈ T, TwoOne A B t)
    (g : V5 ≃ₗ[ℝ] V5) (c : V5 → ℝ) (hcA : ∀ x ∈ A, 0 < c x) (hcB : ∀ x ∈ B, 0 < c x)
    (h1 : ∀ x ∈ A, c x • g x ∈ O₁) (h2 : ∀ x ∈ B, c x • g x ∈ O₂) : T.card ≤ lam2 O₁ O₂ n := by
  have hAB : A ∪ B ⊆ X := union_subset hA hB
  have hY := hX.mono hAB
  have hc : ∀ x ∈ A ∪ B, 0 < c x := fun x hx => (mem_union.mp hx).elim (hcA x) (hcB x)
  have hT' : LinFam (A ∪ B) T := hT.mono hAB subset_rfl fun t ht => by
    obtain ⟨a, ha, a', ha', b, hb, rfl⟩ := h21 t ht
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [mem_union_left _ ha, mem_union_left _ ha', mem_union_right _ hb]
  refine le_csSup (bddAbove_famSizes2 O₁ O₂ n) ⟨A.image fun x => c x • g x, B.image fun x => c x • g x,
    T.image fun t => t.image fun x => c x • g x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← image_union]; exact hY.image g c hc
  · rw [← image_union]; exact card_image_le.trans ((card_le_card hAB).trans hn)
  · intro x hx; revert hx; rw [mem_coe, mem_image]; rintro ⟨x, hx, rfl⟩; exact h1 x hx
  · intro x hx; revert hx; rw [mem_coe, mem_image]; rintro ⟨x, hx, rfl⟩; exact h2 x hx
  · rw [← image_union]; exact hT'.image hY g c hc
  · intro t ht
    revert ht; rw [mem_image]; rintro ⟨t, ht, rfl⟩
    obtain ⟨a, ha, a', ha', b, hb, rfl⟩ := h21 t ht
    exact ⟨_, mem_image_of_mem _ ha, _, mem_image_of_mem _ ha', _, mem_image_of_mem _ hb, by simp [image_insert]⟩
  · exact card_image_of_injOn (image_injOn_faces hY g c hc fun t ht => (hT'.face t ht).1)

end Shapes
