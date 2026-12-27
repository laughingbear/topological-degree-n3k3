import Mathlib

/-!
# Theorem J, Lemma 3 (events in one cell), the count

`bel i k l` means: the point `z_l` is on or below the curve `B_ik`.
-/
open Finset
namespace Shapes.JThm
variable {α : Type} [DecidableEq α] (Z : Finset α) (bel : α → α → α → Prop) [∀ i k l, Decidable (bel i k l)]

/-- events (1): `(i, i', k)`, `z_i'` above `B_ik` and `z_i` above `B_i'k` -/
def ev1 : Finset (α × α × α) := (Z ×ˢ Z ×ˢ Z).filter fun e => ¬ bel e.1 e.2.2 e.2.1 ∧ ¬ bel e.2.1 e.2.2 e.1
/-- events (2): `(i, k, k')`, `z_k'` not above `B_ik` and `z_k` not above `B_ik'` -/
def ev2 : Finset (α × α × α) := (Z ×ˢ Z ×ˢ Z).filter fun e => (bel e.1 e.2.1 e.2.2 ∧ bel e.1 e.2.2 e.2.1) ∧ e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2
/-- events (3): `(i, k, l, h)`, `z_l` above and `z_h` not above `B_ik` -/
def ev3 : Finset (α × α × α × α) := (Z ×ˢ Z ×ˢ Z ×ˢ Z).filter fun e => ¬ bel e.1 e.2.1 e.2.2.1 ∧ bel e.1 e.2.1 e.2.2.2

omit [DecidableEq α] in
lemma pairs (L : Finset α) (hL : L ⊆ Z) (r : α → α → Prop) [∀ i j, Decidable (r i j)] (c : ℝ) (h : ∀ i ∈ L, ((Z.filter fun j => r i j).card : ℝ) ≤ c) :
    (L.card : ℝ) ^ 2 - 2 * c * L.card ≤ (((L ×ˢ L).filter fun e => ¬ r e.1 e.2 ∧ ¬ r e.2 e.1).card : ℝ) := by
  classical
  have a1 : (((L ×ˢ L).filter fun e => r e.1 e.2).card : ℝ) ≤ c * L.card := by
    rw [card_filter, sum_product]
    push_cast
    calc _ = ∑ i ∈ L, ((L.filter fun j => r i j).card : ℝ) := sum_congr rfl fun i _ => by rw [card_filter]; push_cast; rfl
      _ ≤ ∑ i ∈ L, c := sum_le_sum fun i hi => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hL))).trans (h i hi)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have a2 : (((L ×ˢ L).filter fun e => r e.2 e.1).card : ℝ) ≤ c * L.card := by
    rw [card_filter, sum_product_right]
    push_cast
    calc _ = ∑ i ∈ L, ((L.filter fun j => r i j).card : ℝ) := sum_congr rfl fun i _ => by rw [card_filter]; push_cast; rfl
      _ ≤ ∑ i ∈ L, c := sum_le_sum fun i hi => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hL))).trans (h i hi)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have a3 : (L ×ˢ L) ⊆ ((L ×ˢ L).filter fun e => ¬ r e.1 e.2 ∧ ¬ r e.2 e.1) ∪ (((L ×ˢ L).filter fun e => r e.1 e.2) ∪ ((L ×ˢ L).filter fun e => r e.2 e.1)) := by
    intro e he
    by_cases h1 : r e.1 e.2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he, h1⟩))
    by_cases h2 : r e.2 e.1
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨he, h2⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨he, h1, h2⟩)
  have a4 := (card_le_card a3).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_product] at a4
  have a5 := (Nat.cast_le (α := ℝ)).mpr a4
  push_cast at a5
  nlinarith

/-- summing the squares over the rows -/
lemma rows (m : ℝ) (hm : (Z.card : ℝ) = m) (m0 : 0 < m) (l e : α → ℝ) (h : ∀ k ∈ Z, l k ^ 2 - m / 8 * l k ≤ e k) :
    (∑ k ∈ Z, l k) * (∑ k ∈ Z, l k - m ^ 2 / 8) ≤ m * ∑ k ∈ Z, e k := by
  have c := sq_sum_le_card_mul_sum_sq (s := Z) (f := l)
  rw [hm] at c
  have : ∑ k ∈ Z, (l k ^ 2 - m / 8 * l k) ≤ ∑ k ∈ Z, e k := sum_le_sum h
  rw [sum_sub_distrib, ← mul_sum] at this
  have := mul_le_mul_of_nonneg_left this m0.le
  nlinarith

/-- **Lemma 3, count**: many members with one common `b` force many events -/
theorem lemma3 : Z.card ≤ 60 ∨ Z.card ^ 3 ≤ 40 * ((ev1 Z bel).card + (ev2 Z bel).card) ∨ Z.card ^ 4 ≤ 60 * (ev3 Z bel).card := by
  classical
  by_cases big : Z.card ≤ 60
  · exact Or.inl big
  right
  push Not at big
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (Z.card : ℝ) = m := ⟨_, rfl⟩
  have m60 : 60 < m := by rw [← hm]; exact_mod_cast big
  have m0 : 0 < m := by linarith
  let A : α → α → ℝ := fun i k => ((Z.filter fun l => bel i k l).card : ℝ)
  let A' : α → α → ℝ := fun i k => ((Z.filter fun l => ¬ bel i k l).card : ℝ)
  have AA : ∀ i k, A i k + A' i k = m := fun i k => by
    rw [← hm, ← card_filter_add_card_filter_not (s := Z) fun l => bel i k l]; push_cast; rfl
  let Lo : α → Finset α := fun k => Z.filter fun i => A i k ≤ m / 16
  let Hi : α → Finset α := fun i => (Z.filter fun k => A' i k ≤ m / 16).erase i
  -- events (1)
  have E1 : (∑ k ∈ Z, ((Lo k).card : ℝ)) * (∑ k ∈ Z, ((Lo k).card : ℝ) - m ^ 2 / 8) ≤ m * (ev1 Z bel).card := by
    have e : ((ev1 Z bel).card : ℝ) = ∑ k ∈ Z, (((Z ×ˢ Z).filter fun e => ¬ bel e.1 k e.2 ∧ ¬ bel e.2 k e.1).card : ℝ) := by
      have : (ev1 Z bel).card = ∑ k ∈ Z, ((ev1 Z bel).filter fun e => e.2.2 = k).card :=
        card_eq_sum_card_fiberwise fun e he => (mem_product.mp (mem_product.mp (mem_filter.mp he).1).2).2
      rw [this]; push_cast
      refine sum_congr rfl fun k hk => ?_
      congr 1
      refine card_bij' (fun e _ => (e.1, e.2.1)) (fun e _ => (e.1, e.2, k)) ?_ ?_ ?_ ?_
      · rintro ⟨i, j, k'⟩ he
        simp only [ev1, mem_filter, mem_product] at he ⊢
        obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩ := he
        exact ⟨⟨h1, h2⟩, h4⟩
      · rintro ⟨i, j⟩ he
        simp only [ev1, mem_filter, mem_product] at he ⊢
        exact ⟨⟨⟨he.1.1, he.1.2, hk⟩, he.2⟩, trivial⟩
      · rintro ⟨i, j, k'⟩ he
        simp only [mem_filter] at he ⊢
        rw [he.2]
      · rintro ⟨i, j⟩ _; rfl
    rw [e]
    refine rows Z m hm m0 _ _ fun k hk => ?_
    have := pairs Z (Lo k) (filter_subset _ _) (fun i j => bel i k j) (m / 16) fun i hi => (mem_filter.mp hi).2
    refine le_trans (le_of_eq (by ring)) (this.trans ?_)
    exact_mod_cast card_le_card (filter_subset_filter _ (product_subset_product (filter_subset _ _) (filter_subset _ _)))
  -- events (2)
  have E2 : (∑ i ∈ Z, ((Hi i).card : ℝ)) * (∑ i ∈ Z, ((Hi i).card : ℝ) - m ^ 2 / 8) ≤ m * (ev2 Z bel).card := by
    have e : ((ev2 Z bel).card : ℝ) = ∑ i ∈ Z, (((Z ×ˢ Z).filter fun e => (bel i e.1 e.2 ∧ bel i e.2 e.1) ∧ i ≠ e.1 ∧ i ≠ e.2).card : ℝ) := by
      have : (ev2 Z bel).card = ∑ i ∈ Z, ((ev2 Z bel).filter fun e => e.1 = i).card :=
        card_eq_sum_card_fiberwise fun e he => (mem_product.mp (mem_filter.mp he).1).1
      rw [this]; push_cast
      refine sum_congr rfl fun i hi => ?_
      congr 1
      refine card_bij' (fun e _ => e.2) (fun e _ => (i, e)) ?_ ?_ ?_ ?_
      · rintro ⟨i', j, k'⟩ he
        simp only [ev2, mem_filter, mem_product] at he ⊢
        obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩ := he
        exact ⟨⟨h2, h3⟩, h4⟩
      · rintro ⟨j, k⟩ he
        simp only [ev2, mem_filter, mem_product] at he ⊢
        exact ⟨⟨⟨hi, he.1⟩, he.2⟩, trivial⟩
      · rintro ⟨i', j, k'⟩ he
        simp only [mem_filter] at he ⊢
        rw [he.2]
      · rintro ⟨i, j⟩ _; rfl
    rw [e]
    refine rows Z m hm m0 _ _ fun i hi => ?_
    have := pairs Z (Hi i) ((erase_subset _ _).trans (filter_subset _ _)) (fun j k => ¬ bel i j k) (m / 16) fun k hk => (mem_filter.mp (mem_of_mem_erase hk)).2
    refine le_trans (le_of_eq (by ring)) (this.trans ?_)
    refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
    obtain ⟨h4, h5⟩ := mem_product.mp h1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_of_mem_erase h4)).1, (mem_filter.mp (mem_of_mem_erase h5)).1⟩, ⟨not_not.mp h2, not_not.mp h3⟩,
      (ne_of_mem_erase h4).symm, (ne_of_mem_erase h5).symm⟩
  -- events (3)
  have E3 : ((ev3 Z bel).card : ℝ) = ∑ i ∈ Z, ∑ k ∈ Z, A' i k * A i k := by
    have : (ev3 Z bel).card = ∑ e ∈ Z ×ˢ Z, ((Z ×ˢ Z).filter fun f => ¬ bel e.1 e.2 f.1 ∧ bel e.1 e.2 f.2).card := by
      simp only [ev3, card_filter, sum_product]
    rw [this, sum_product]; push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [filter_product (fun l => ¬ bel i k l) (fun l => bel i k l), card_product]; push_cast; rfl
  -- the three kinds of pairs
  let U := ∑ k ∈ Z, ((Lo k).card : ℝ)
  let V := ∑ i ∈ Z, ((Hi i).card : ℝ)
  have hU : U = ∑ i ∈ Z, ∑ k ∈ Z, if A i k ≤ m / 16 then (1 : ℝ) else 0 := by
    rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
    rw [card_filter]; push_cast; rfl
  have hV : (∑ i ∈ Z, ∑ k ∈ Z, if A' i k ≤ m / 16 then (1 : ℝ) else 0) ≤ V + m := by
    rw [show V + m = ∑ i ∈ Z, (((Hi i).card : ℝ) + 1) by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hm]]
    refine sum_le_sum fun i _ => ?_
    have : (Z.filter fun k => A' i k ≤ m / 16).card ≤ (Hi i).card + 1 := by
      have h : (Z.filter fun k => A' i k ≤ m / 16).card - 1 ≤ (Hi i).card := pred_card_le_card_erase
      omega
    have t := (Nat.cast_le (α := ℝ)).mpr this
    rw [card_filter] at t; push_cast at t; exact t
  have tot : m ^ 2 * (15 * m ^ 2 / 256) ≤ (U + (V + m)) * (15 * m ^ 2 / 256) + (ev3 Z bel).card := by
    have : ∀ i ∈ Z, ∀ k ∈ Z, 15 * m ^ 2 / 256 ≤ ((if A i k ≤ m / 16 then (1 : ℝ) else 0) + (if A' i k ≤ m / 16 then (1 : ℝ) else 0)) * (15 * m ^ 2 / 256) + A' i k * A i k := by
      intro i _ k _
      have a0 : 0 ≤ A i k := Nat.cast_nonneg _
      have a0' : 0 ≤ A' i k := Nat.cast_nonneg _
      have p := mul_nonneg a0' a0
      have mm : 0 < 15 * m ^ 2 / 256 := by positivity
      split_ifs with h1 h2 h2
      · nlinarith
      · nlinarith
      · nlinarith
      · push Not at h1 h2
        have := AA i k
        nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
    have := sum_le_sum fun i hi => sum_le_sum fun k hk => this i hi k hk
    simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_mul, hm] at this
    rw [← E3, ← hU] at this
    have := mul_le_mul_of_nonneg_right hV (show 0 ≤ 15 * m ^ 2 / 256 by positivity)
    nlinarith
  have c1 : (0 : ℝ) ≤ (ev1 Z bel).card := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ (ev2 Z bel).card := Nat.cast_nonneg _
  by_cases w3 : m ^ 4 ≤ 60 * (ev3 Z bel).card
  · right; rw [← hm] at w3; exact_mod_cast w3
  left
  push Not at w3
  have m2 : 0 < m ^ 2 := by positivity
  suffices m ^ 3 ≤ 40 * ((ev1 Z bel).card + (ev2 Z bel).card) by rw [← hm] at this; exact_mod_cast this
  have key : 2 * m ^ 2 / 3 ≤ U + V + m := by
    by_contra hh; push Not at hh
    have := mul_lt_mul_of_pos_right hh m2
    nlinarith
  have fin : ∀ W e : ℝ, 0 ≤ e → W * (W - m ^ 2 / 8) ≤ m * e → 3 * m ^ 2 / 10 ≤ W → m ^ 3 ≤ 40 * e := fun W e _ h1 h2 => by
    have h3 : 3 * m ^ 2 / 10 * (3 * m ^ 2 / 10 - m ^ 2 / 8) ≤ W * (W - m ^ 2 / 8) := by
      apply mul_le_mul h2 (by linarith) (by nlinarith) (by nlinarith)
    have : m * m ^ 3 ≤ m * (40 * e) := by nlinarith [sq_nonneg (m ^ 2)]
    exact le_of_mul_le_mul_left this m0
  rcases le_total (3 * m ^ 2 / 10) U with h | h
  · have := fin U _ c1 E1 h; linarith
  · have := fin V _ c2 E2 (by nlinarith); linarith
end Shapes.JThm
#print axioms Shapes.JThm.lemma3
