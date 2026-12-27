import Bend.EriPull2
/-! # An order in which many facets have a prescribed first corner -/
open Finset
namespace Shapes.Eri

/-- in all orders of a finite set, `v ∈ Q` is the first member of `Q` in at least the share `1/|Q|` -/
lemma perm_first {α : Type*} [Fintype α] [DecidableEq α] (i : α → ℕ) (Q : Finset α) {v : α} (hv : v ∈ Q) :
    Fintype.card (Equiv.Perm α) ≤ Q.card * (univ.filter fun σ : Equiv.Perm α => ∀ w ∈ Q, i (σ v) ≤ i (σ w)).card := by
  let A : α → Finset (Equiv.Perm α) := fun u => univ.filter fun σ : Equiv.Perm α => ∀ w ∈ Q, i (σ u) ≤ i (σ w)
  have h1 : (univ : Finset (Equiv.Perm α)) ⊆ Q.biUnion A := fun σ _ => by
    obtain ⟨u, hu, hm⟩ := exists_min_image Q (fun w => i (σ w)) ⟨v, hv⟩
    exact mem_biUnion.mpr ⟨u, hu, by simpa [A] using hm⟩
  have h2 : ∀ u ∈ Q, (A u).card ≤ (A v).card := fun u hu => by
    refine card_le_card_of_injOn (fun σ => σ * Equiv.swap u v) (fun σ hσ => ?_) (fun a _ b _ h => mul_right_cancel h)
    simp only [A, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    intro w hw
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    refine hσ _ ?_
    rcases eq_or_ne w u with rfl | h3
    · rwa [Equiv.swap_apply_left]
    rcases eq_or_ne w v with rfl | h4
    · rwa [Equiv.swap_apply_right]
    · rwa [Equiv.swap_apply_of_ne_of_ne h3 h4]
  calc Fintype.card (Equiv.Perm α) = (univ : Finset (Equiv.Perm α)).card := rfl
    _ ≤ (Q.biUnion A).card := card_le_card h1
    _ ≤ ∑ u ∈ Q, (A u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ Q, (A v).card := sum_le_sum h2
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- **Choice of the order.** -/
theorem exists_order {α : Type*} [DecidableEq α] (X : Finset α) (S : Finset (Finset α)) (hS : ∀ Q ∈ S, Q ⊆ X) (v : Finset α → α)
    (hv : ∀ Q ∈ S, v Q ∈ Q) {M : ℕ} (hM : ∀ Q ∈ S, Q.card ≤ M) :
    ∃ r : α → ℕ, Set.InjOn r X ∧ S.card ≤ M * (S.filter fun Q => ∀ u ∈ Q, r (v Q) ≤ r u).card := by
  obtain ⟨i, hi⟩ := Set.countable_iff_exists_injOn.mp X.finite_toSet.countable
  let i' : X → ℕ := fun x => i x
  let ρ : Equiv.Perm X → α → ℕ := fun σ u => if h : u ∈ X then i' (σ ⟨u, h⟩) else 0
  let G : Equiv.Perm X → Finset (Finset α) := fun σ => S.filter fun Q => ∀ u ∈ Q, ρ σ (v Q) ≤ ρ σ u
  have key : ∀ Q ∈ S, Fintype.card (Equiv.Perm X) ≤ M * (univ.filter fun σ : Equiv.Perm X => ∀ u ∈ Q, ρ σ (v Q) ≤ ρ σ u).card := by
    intro Q hQ
    have h := perm_first i' (Q.subtype (· ∈ X)) (v := ⟨v Q, hS Q hQ (hv Q hQ)⟩) (by simpa using hv Q hQ)
    refine h.trans (Nat.mul_le_mul ?_ (card_le_card fun σ hσ => ?_))
    · rw [card_subtype]; exact (card_filter_le _ _).trans (hM Q hQ)
    · simp only [mem_filter, mem_univ, true_and, mem_subtype, Subtype.forall] at hσ ⊢
      intro u hu
      simp only [ρ, dif_pos (hS Q hQ hu), dif_pos (hS Q hQ (hv Q hQ))]
      exact hσ u (hS Q hQ hu) hu
  have hsum : Fintype.card (Equiv.Perm X) * S.card ≤ M * ∑ σ : Equiv.Perm X, (G σ).card := by
    calc Fintype.card (Equiv.Perm X) * S.card = ∑ _Q ∈ S, Fintype.card (Equiv.Perm X) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Q ∈ S, M * (univ.filter fun σ : Equiv.Perm X => ∀ u ∈ Q, ρ σ (v Q) ≤ ρ σ u).card := sum_le_sum key
      _ = M * ∑ σ : Equiv.Perm X, (G σ).card := by
        rw [← mul_sum]; congr 1
        simp only [G, card_filter]
        exact sum_comm
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm X, S.card ≤ M * (G σ).card := by
    by_contra! h
    have := sum_lt_sum_of_nonempty (univ_nonempty (α := Equiv.Perm X)) fun σ _ => h σ
    rw [← mul_sum, sum_const, smul_eq_mul, card_univ] at this
    omega
  refine ⟨ρ σ, fun a ha b hb h => ?_, hσ⟩
  simp only [ρ, dif_pos (mem_coe.mp ha), dif_pos (mem_coe.mp hb)] at h
  have := σ.injective (Subtype.ext (hi (σ ⟨a, ha⟩).2 (σ ⟨b, hb⟩).2 h))
  exact congrArg Subtype.val this
end Shapes.Eri
