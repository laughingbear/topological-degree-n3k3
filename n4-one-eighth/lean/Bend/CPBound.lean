import Bend.CPWalk

open Finset
namespace Shapes.CP
open Shapes.Bend

namespace Walk
variable {A B : Type} {M G : ℕ} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (S : Walk A B M G)

def DD (o : Option A × Option B) : Finset (A ⊕ B) := o.1.toFinset.image .inl ∪ o.2.toFinset.image .inr

lemma sub_DD (o : Option A × Option B) (R : Finset (A ⊕ B)) : DD o ⊆ R ↔ inA R o.1 ∧ inB R o.2 := by
  obtain ⟨a, b⟩ := o
  cases a <;> cases b <;> simp [DD, inA, inB, insert_subset_iff]

lemma pow_DD (p : ℝ) (o : Option A × Option B) : p ^ (DD o).card = (if o.1 = none then 1 else p) * (if o.2 = none then 1 else p) := by
  obtain ⟨a, b⟩ := o
  cases a <;> cases b <;> simp [DD, card_pair, sq]

/-- mean of the number of pairs of a sample -/
lemma pairs (p : ℝ) : ∑ R ∈ (univ : Finset (A ⊕ B)).powerset, wt p univ R * (((LA R).card * (LB R).card : ℕ) : ℝ) =
    (1 + Fintype.card A * p) * (1 + Fintype.card B * p) := by
  classical
  have e : ∀ R ∈ (univ : Finset (A ⊕ B)).powerset, wt p univ R * (((LA R).card * (LB R).card : ℕ) : ℝ) =
      ∑ o : Option A × Option B, if DD o ⊆ R then wt p univ R else 0 := fun R _ => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [← card_product]
    congr 1
    ext o
    simp [sub_DD, LA, LB, mem_product]
  rw [sum_congr rfl e, sum_comm]
  have : ∀ o : Option A × Option B, ∑ R ∈ (univ : Finset (A ⊕ B)).powerset, (if DD o ⊆ R then wt p univ R else 0) =
      (if o.1 = none then 1 else p) * (if o.2 = none then 1 else p) := fun o => by
    rw [← sum_filter, wt_sup p (subset_univ _), pow_DD]
  simp only [this]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, Fintype.sum_option]
  simp
  ring

open Classical in
lemma mean {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : ∑ z ∈ S.V, ∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt q univ R ≤
    1 + G + 2 * ((1 + Fintype.card A * q) * (1 + Fintype.card B * q)) := by
  have t := wt_sum q (univ : Finset (A ⊕ B))
  have e : ∑ z ∈ S.V, ∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt q univ R =
      ∑ R ∈ (univ : Finset (A ⊕ B)).powerset, wt q univ R * ((S.V.filter fun z => S.Act z R).card : ℝ) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun R _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [e]
  have b : ∀ R ∈ (univ : Finset (A ⊕ B)).powerset, wt q univ R * ((S.V.filter fun z => S.Act z R).card : ℝ) ≤
      (1 + G) * wt q univ R + 2 * (wt q univ R * (((LA R).card * (LB R).card : ℕ) : ℝ)) := fun R _ => by
    have h : ((S.V.filter fun z => S.Act z R).card : ℝ) ≤ 1 + G + 2 * (((LA R).card * (LB R).card : ℕ) : ℝ) := by exact_mod_cast S.pieces R
    have := mul_le_mul_of_nonneg_left h (wt_nonneg h0 h1 (univ : Finset (A ⊕ B)) R)
    nlinarith
  refine (sum_le_sum b).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, t, pairs]
  linarith

include S in
theorem bound (G1 : 1 ≤ G) : (M : ℝ) ≤ 300 * (Real.sqrt (Fintype.card A * Fintype.card B * G) + Fintype.card A + Fintype.card B) := by
  classical
  have MN : M ≤ Fintype.card A * Fintype.card B := by
    have : (range M).card ≤ (univ : Finset (A × B)).card := card_le_card_of_injOn (fun k => (S.a k, S.b k)) (fun _ _ => mem_coe.mpr (mem_univ _))
      fun k hk l hl e => S.fx k l (mem_range.mp hk) (mem_range.mp hl) (Prod.ext_iff.mp e).1 (Prod.ext_iff.mp e).2
    rwa [card_range, card_univ, Fintype.card_prod] at this
  have me := fun (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) => S.mean h0 h1
  generalize ha : Fintype.card A = α at *
  generalize hb : Fintype.card B = β at *
  have MNr : (M : ℝ) ≤ α * β := by exact_mod_cast MN
  have g1 : (1 : ℝ) ≤ G := by exact_mod_cast G1
  have a0 : (0 : ℝ) ≤ α := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  set s := Real.sqrt (α * β * G) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  by_cases big : (α * β : ℝ) ≤ G
  · have : (α * β : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg a0 b0])
    linarith
  push Not at big
  have n0 : (0 : ℝ) < α * β := by linarith
  have ss : s * s = α * β * G := Real.mul_self_sqrt (by positivity)
  have s1 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set p := s / (α * β) with hp
  have p0 : 0 < p := div_pos s1 n0
  have sn : s ≤ α * β := by nlinarith
  have p1 : p ≤ 1 := (div_le_one n0).mpr sn
  have ps : α * β * p = s := by rw [hp, mul_comm, div_mul_cancel₀ _ n0.ne']
  have pp : α * β * p ^ 2 = G := by rw [sq, ← mul_assoc, ps, hp, ← mul_div_assoc, ss, mul_div_cancel_left₀ _ n0.ne']
  have m1 := me p p0.le p1
  have m2 := me (p / 2) (by linarith) (by linarith)
  have a1 : ∀ R ∈ (univ : Finset (A ⊕ B)).powerset, wt p univ R * (M : ℝ) ≤ wt p univ R * ∑ z ∈ S.V.filter fun z => S.Act z R, (1 + ((S.Con z).card : ℝ)) := fun R _ => by
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg p0.le p1 _ _)
    have h1 : (range M).card ≤ ((S.V.filter fun z => S.Act z R).biUnion fun z => Icc z.2.2.1 z.2.2.2.1).card := card_le_card fun k hk => by
      obtain ⟨z, v, h, h1, h2⟩ := S.cover R (mem_range.mp hk)
      exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨S.mem_V.mpr v, h⟩, mem_Icc.mpr ⟨h1, h2⟩⟩
    have h2 : M ≤ ∑ z ∈ S.V.filter fun z => S.Act z R, (1 + (S.Con z).card) := by
      rw [card_range] at h1
      exact h1.trans (card_biUnion_le.trans (sum_le_sum fun z hz => S.piece (S.mem_V.mp (mem_filter.mp hz).1)))
    exact_mod_cast h2
  have a2 := sum_le_sum a1
  rw [← sum_mul, wt_sum, one_mul] at a2
  have a3 : ∑ R ∈ (univ : Finset (A ⊕ B)).powerset, wt p univ R * ∑ z ∈ S.V.filter fun z => S.Act z R, (1 + ((S.Con z).card : ℝ)) =
      ∑ z ∈ S.V, ((∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt p univ R) + (∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt p univ R) * ((S.Con z).card : ℝ)) := by
    simp only [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun R _ => ?_
    by_cases h : S.Act z R <;> simp [h]; ring
  rw [a3, sum_add_distrib] at a2
  have a4 : ∑ z ∈ S.V, (∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt p univ R) * ((S.Con z).card : ℝ) ≤
      2 ^ (4 + 1) / p * ∑ z ∈ S.V, ∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt (p / 2) univ R := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => one_config (D := Def z) (I := S.Con z) (S.Act z) 4 (card_Def z) (subset_univ _) (fun R _ h => h)
      (fun R _ h R' h' hD => ⟨hD, h.2.mono_right h'⟩) p0 p1
  have ip : 1 ≤ 1 / p := by rw [le_div_iff₀ p0]; linarith
  have Gp : G * (1 / p) = s := by rw [← pp, ← ps]; field_simp
  have e1 : 1 + (G : ℝ) + 2 * ((1 + α * p) * (1 + β * p)) ≤ 6 * G + 2 * p * (α + β) := by nlinarith
  have e2 : 1 + (G : ℝ) + 2 * ((1 + α * (p / 2)) * (1 + β * (p / 2))) ≤ 6 * G + 2 * p * (α + β) := by nlinarith [mul_nonneg p0.le (add_nonneg a0 b0)]
  have a5 := a4.trans (mul_le_mul_of_nonneg_left (m2.trans e2) (by positivity))
  have e3 : (2 : ℝ) ^ (4 + 1) / p * (6 * G + 2 * p * (α + β)) = 192 * s + 64 * (α + β) := by
    rw [← Gp]; field_simp; ring
  rw [e3] at a5
  have a8 : (G : ℝ) ≤ s := by rw [← Gp]; nlinarith
  have a9 : 2 * p * (α + β : ℝ) ≤ 2 * (α + β) := by nlinarith
  linarith
end Walk
end Shapes.CP
#print axioms Shapes.CP.Walk.bound
