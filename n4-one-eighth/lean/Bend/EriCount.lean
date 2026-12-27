import Bend.EriPerm
import LeanShapes.Link
/-! # The count -/
open Finset
namespace Shapes.Eri
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- `a, b` is a RICH pair: at least `D` of the sets `P q`, `q ∈ S`, contain both -/
def Rich (S : Finset ι) (P : ι → Finset α) (D : ℕ) (a b : α) : Prop := a ≠ b ∧ D ≤ (S.filter fun q => a ∈ P q ∧ b ∈ P q).card

lemma Rich.symm {S : Finset ι} {P : ι → Finset α} {D : ℕ} {a b : α} (h : Rich S P D a b) : Rich S P D b a :=
  ⟨h.1.symm, by simpa only [and_comm] using h.2⟩

open Classical in
theorem count_core (K : Surface α) (hP : K.PlanarLinks) {Λ : ℕ}
    (hΛ : ∀ L ⊆ K.tris, (∀ t ∈ L, ∀ t' ∈ L, t ≠ t' → (t ∩ t').card ≤ 1) → L.card ≤ Λ) (S B : Finset ι) (hB : B ⊆ S)
    (P : ι → Finset α) {M D : ℕ} (hM : ∀ q ∈ S, (P q).card ≤ M) (t : ι → Finset α) (ht : ∀ q ∈ B, t q ⊆ P q ∧ t q ∈ K.tris)
    (h2 : ∀ s, (B.filter fun q => t q = s).card ≤ 2)
    (hH : ∀ q ∈ B, (∀ a ∈ t q, ∀ b ∈ t q, ¬ Rich S P D a b) ∨ ∃ v ∈ t q, ∀ b ∈ t q, b ≠ v → Rich S P D v b) :
    D * B.card ≤ 6 * M ^ 2 * S.card + 6 * D ^ 2 * Λ := by
  let U := S.biUnion P
  let Hs := (U ×ˢ U).filter fun p => Rich S P D p.1 p.2
  let B0 := B.filter fun q => ∀ a ∈ t q, ∀ b ∈ t q, ¬ Rich S P D a b
  let B2 := B.filter fun q => ¬ ∀ a ∈ t q, ∀ b ∈ t q, ¬ Rich S P D a b
  have hBc : B.card = B0.card + B2.card := (card_filter_add_card_filter_not _).symm
  have two : ∀ C ⊆ B, C.card ≤ 2 * (C.image t).card := fun C hC => by
    refine card_le_mul_card_image C 2 fun s _ => ?_
    exact (card_le_card (filter_subset_filter _ hC)).trans (h2 s)
  have triU : ∀ q ∈ B, t q ⊆ U := fun q hq => (ht q hq).1.trans (subset_biUnion_of_mem P (hB hq))
  -- rich pairs are few
  have r1 : D * Hs.card ≤ M ^ 2 * S.card := by
    calc D * Hs.card = ∑ _p ∈ Hs, D := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Hs, (S.filter fun q => p.1 ∈ P q ∧ p.2 ∈ P q).card := sum_le_sum fun p hp => (mem_filter.mp hp).2.2
      _ = ∑ q ∈ S, (Hs.filter fun p => p.1 ∈ P q ∧ p.2 ∈ P q).card := by
        simp only [card_filter]; exact sum_comm
      _ ≤ ∑ _q ∈ S, M ^ 2 := sum_le_sum fun q hq => by
        have : (Hs.filter fun p => p.1 ∈ P q ∧ p.2 ∈ P q) ⊆ P q ×ˢ P q := fun p hp => mem_product.mpr (mem_filter.mp hp).2
        refine (card_le_card this).trans ?_
        rw [card_product, sq]; exact Nat.mul_le_mul (hM q hq) (hM q hq)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  -- triangles with two rich pairs
  have r2 : (B2.image t).card ≤ 3 * Hs.card := by
    let N : α → Finset α := fun v => U.filter fun b => Rich S P D v b
    have hsub : B2.image t ⊆ U.biUnion fun v => (((N v).powersetCard 2).filter fun p => insert v p ∈ K.tris).image (insert v) := by
      intro s hs
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
      obtain ⟨hq, hn⟩ := mem_filter.mp hq
      obtain ⟨v, hv, hb⟩ := (hH q hq).resolve_left hn
      refine mem_biUnion.mpr ⟨v, triU q hq hv, mem_image.mpr ⟨(t q).erase v, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, insert_erase hv⟩⟩
      · intro b hb'
        obtain ⟨n, hb'⟩ := mem_erase.mp hb'
        exact mem_filter.mpr ⟨triU q hq hb', hb b hb' n⟩
      · rw [card_erase_of_mem hv, Surface.tris_card (ht q hq).2]
      · rw [insert_erase hv]; exact (ht q hq).2
    have hHs : ∑ v ∈ U, (N v).card = Hs.card := by
      simp only [Hs, N, card_filter, sum_product]
    calc (B2.image t).card ≤ _ := card_le_card hsub
      _ ≤ ∑ v ∈ U, _ := card_biUnion_le
      _ ≤ ∑ v ∈ U, 3 * (N v).card := sum_le_sum fun v _ => card_image_le.trans (hP v (N v) fun h => (mem_filter.mp h).2.1 rfl)
      _ = _ := by rw [← mul_sum, hHs]
  -- triangles without a rich pair
  have r3 : (B0.image t).card ≤ 3 * D * Λ := by
    let Z := B0.image t
    have Zc : ∀ s ∈ Z, s.card = 3 ∧ s ∈ K.tris := fun s hs => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
      have := (ht q (mem_filter.mp hq).1).2
      exact ⟨Surface.tris_card this, this⟩
    obtain ⟨L, hL, hmax⟩ := exists_max_image (Z.powerset.filter fun L => ∀ t ∈ L, ∀ t' ∈ L, t ≠ t' → (t ∩ t').card ≤ 1) card
      ⟨∅, by simp⟩
    obtain ⟨hLZ, hLd⟩ := mem_filter.mp hL
    rw [mem_powerset] at hLZ
    have hsub : Z ⊆ L.biUnion fun l => (l.powersetCard 2).biUnion fun p => Z.filter fun s => p ⊆ s := by
      intro s hs
      obtain ⟨l, hl, hls⟩ : ∃ l ∈ L, 2 ≤ (s ∩ l).card := by
        by_contra! hno
        have hsL : s ∉ L := fun h => by have := hno s h; rw [inter_self, (Zc s hs).1] at this; omega
        have := hmax (insert s L) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs hLZ), ?_⟩)
        · rw [card_insert_of_notMem hsL] at this; omega
        · intro a ha b hb hab
          rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
          · exact absurd (h1.trans h2.symm) hab
          · have := hno b h2; rw [h1]; omega
          · have := hno a h1; rw [h2, inter_comm]; omega
          · exact hLd a h1 b h2 hab
      obtain ⟨p, hp, hpc⟩ := exists_subset_card_eq hls
      exact mem_biUnion.mpr ⟨l, hl, mem_biUnion.mpr ⟨p, mem_powersetCard.mpr ⟨hp.trans inter_subset_right, hpc⟩,
        mem_filter.mpr ⟨hs, hp.trans inter_subset_left⟩⟩⟩
    have hc : ∀ l ∈ L, ((l.powersetCard 2).biUnion fun p => Z.filter fun s => p ⊆ s).card ≤ 3 * D := by
      intro l hl
      have hp : ∀ p ∈ l.powersetCard 2, (Z.filter fun s => p ⊆ s).card ≤ D := by
        intro p hp
        obtain ⟨hpl, hpc⟩ := mem_powersetCard.mp hp
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hpc
        obtain ⟨q, hq, rfl⟩ := mem_image.mp (hLZ hl)
        have hn := (mem_filter.mp hq).2 a (hpl (by simp)) b (hpl (by simp))
        have hlt : (S.filter fun q => a ∈ P q ∧ b ∈ P q).card < D := by
          by_contra h; exact hn ⟨hab, not_lt.mp h⟩
        refine le_trans ?_ hlt.le
        have : (Z.filter fun s => {a, b} ⊆ s) ⊆ (S.filter fun q => a ∈ P q ∧ b ∈ P q).image t := by
          intro s hs
          obtain ⟨hs, hab⟩ := mem_filter.mp hs
          obtain ⟨q', hq', rfl⟩ := mem_image.mp hs
          have hB' := (mem_filter.mp hq').1
          exact mem_image.mpr ⟨q', mem_filter.mpr ⟨hB hB', (ht q' hB').1 (hab (by simp)), (ht q' hB').1 (hab (by simp))⟩, rfl⟩
        exact (card_le_card this).trans card_image_le
      calc _ ≤ ∑ p ∈ l.powersetCard 2, _ := card_biUnion_le
        _ ≤ ∑ _p ∈ l.powersetCard 2, D := sum_le_sum hp
        _ = 3 * D := by rw [sum_const, card_powersetCard, (Zc l (hLZ hl)).1, smul_eq_mul]; rfl
    calc Z.card ≤ _ := card_le_card hsub
      _ ≤ ∑ l ∈ L, _ := card_biUnion_le
      _ ≤ ∑ _l ∈ L, 3 * D := sum_le_sum hc
      _ = 3 * D * L.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (hΛ L (fun s hs => (Zc s (hLZ hs)).2) hLd)
  have t0 := two B0 (filter_subset _ _)
  have t2 := two B2 (filter_subset _ _)
  have : B.card ≤ 6 * Hs.card + 6 * D * Λ := by
    have : 6 * D * Λ = 2 * (3 * D * Λ) := by ring
    omega
  calc D * B.card ≤ D * (6 * Hs.card + 6 * D * Λ) := Nat.mul_le_mul_left _ this
    _ = 6 * (D * Hs.card) + 6 * D ^ 2 * Λ := by ring
    _ ≤ 6 * (M ^ 2 * S.card) + 6 * D ^ 2 * Λ := by gcongr
    _ = _ := by ring
end Shapes.Eri
