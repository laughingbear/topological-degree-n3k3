import Priced.Pair

/-!
# P881, sections 3 and 4: the sum of all weights
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {W : Wts}

open Classical in
/-- sum over ordered pairs and fans = sum over hole tetrahedra and their corners (real numbers) -/
lemma sum_pairsR (f : V5 → V5 → Finset V5 → ℝ) :
    ∑ e ∈ X.offDiag, ∑ T ∈ fan X e.1 e.2, f e.1 e.2 T = ∑ p ∈ X, ∑ T ∈ hole X p, ∑ q ∈ T, f p q T := by
  have od : X.offDiag = (X ×ˢ X).filter fun e => e.1 ≠ e.2 := by
    ext e; rw [mem_offDiag, mem_filter, mem_product, and_assoc]
  rw [od, sum_filter, sum_product]
  refine sum_congr rfl fun p hp => ?_
  have a : ∀ q ∈ X, (if (p, q).1 ≠ (p, q).2 then ∑ T ∈ fan X (p, q).1 (p, q).2, f (p, q).1 (p, q).2 T else 0)
      = ∑ T ∈ hole X p, if q ∈ T then f p q T else 0 := by
    intro q _
    have e : fan X p q = (hole X p).filter fun T => q ∈ T := by ext T; rw [mem_fan, mem_filter]
    by_cases h : p = q
    · rw [ite_eq_right (by simpa using h)]
      symm; refine sum_eq_zero fun T hT => ite_eq_right ?_
      rw [← h]; exact (hole_facts hT).1
    · rw [ite_eq_left (by simpa using h)]; change ∑ T ∈ fan X p q, f p q T = _; rw [e, sum_filter]
  rw [sum_congr rfl a, sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter]; congr 1
  ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hole_sub hT h, h⟩⟩

lemma sum_swapR {M : Type*} [AddCommMonoid M] (f : V5 × V5 → M) : ∑ e ∈ X.offDiag, f (e.2, e.1) = ∑ e ∈ X.offDiag, f e := by
  refine sum_nbij' (fun e => (e.2, e.1)) (fun e => (e.2, e.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
  · intro e he
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp he
    exact mem_offDiag.mpr ⟨h2, h1, h3.symm⟩

variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X)
include hX h8 hall

open Classical in
/-- a negative surface tetrahedron is counted at its four corners -/
lemma sum_negF : ∑ p ∈ X, ∑ T ∈ hole X p, negF X C p T = 4 * numNeg X C := by
  have one : ∀ p ∈ X, ∑ T ∈ hole X p, (negF X C p T : ℤ) = ∑ A ∈ (tets X).filter (fun A => p ∈ A), if ¬ PosT X C A then 1 else 0 := by
    intro p hp
    have hs := hole_sum' hX hp (by omega) (fun τ _ => if insert p τ ∈ tets X ∧ ¬ PosT X C (insert p τ) then (1 : ℤ) else 0)
      (fun A => if ¬ PosT X C A then 1 else 0) 0
      (fun A hA hpA y _ _ => by simp [insert_erase hpA, hA])
      (fun τ hτ h3 a ha b hb haA hbA o => by
        have : insert p τ ∉ tets X := fun h => by
          have := facet_side hX (mem_tets.mp h) ha haA hb hbA; linarith
        simp [this])
    have e : ∀ T ∈ hole X p, (negF X C p T : ℤ) = ∑ y ∈ T, if insert p (T.erase y) ∈ tets X ∧ ¬ PosT X C (insert p (T.erase y)) then (1 : ℤ) else 0 := by
      intro T hT
      obtain ⟨a1, _, _, _, _, a6⟩ := hole_facts hT
      unfold negF; rw [card_filter]; push_cast
      refine sum_congr rfl fun y hy => if_congr ?_ rfl rfl
      rw [mem_tets]
      refine and_congr_right fun hf => not_congr ?_
      exact (posT_iff hX hf (hole_sub hT hy) (by rw [← a6 y hy]; exact notMem_erase _ _)).symm
    rw [sum_congr rfl e]; linarith
  have t : ∑ p ∈ X, ∑ T ∈ hole X p, (negF X C p T : ℤ) = 4 * numNeg X C := by
    rw [sum_congr rfl one, sum_corners (fun A _ => if ¬ PosT X C A then (1 : ℤ) else 0)]
    rw [sum_congr rfl fun A hA => show (∑ _v ∈ A, if ¬ PosT X C A then (1 : ℤ) else 0) = 4 * if ¬ PosT X C A then 1 else 0 by
      rw [sum_const, (mem_tets.mp hA).2.1, nsmul_eq_mul]; norm_num, ← mul_sum]
    unfold numNeg; rw [card_filter]; push_cast; rfl
  exact_mod_cast t

open Classical in
/-- number of even hole pairs -/
noncomputable def evenH (X : Finset V5) (C : V5 → V4) : ℕ := ∑ p ∈ X, ((hole X p).filter fun T => EvenP C T p).card
open Classical in
/-- number of hole pairs that are neither pattern (5) nor (1) -/
noncomputable def numNP (X : Finset V5) (C : V5 → V4) : ℕ := ∑ p ∈ X, ((hole X p).filter fun T => ¬ Pat C p T).card

open Classical in
/-- **Sections 3 and 4 of P881, added up** (ordered pairs of ends). -/
theorem sum_weights (B : Budget W) (g : Gen4 X C) :
    ∑ e ∈ pairsN X, (- W.c0 / 2 + ∑ T ∈ fan X e.1 e.2, wtP W X C e.1 e.2 T) ≤
      - W.eps * (X.card : ℝ) ^ 2 - X.card * (4 * W.al + 5 * W.be + 2 * W.de - W.c0 / 2)
        + 151 * numNeg X C + 70 * ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) + 21 * evenH X C - 4 * numNP X C := by
  let w : V5 × V5 → ℝ := fun e => ∑ T ∈ fan X e.1 e.2, wtP W X C e.1 e.2 T
  have s0 : ∑ e ∈ pairsN X, w e ≤ ∑ e ∈ X.offDiag, w e := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e he hn => ?_
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp he
    have h : edgeDeg X e.1 e.2 = 3 := by by_contra h; exact hn (mem_filter.mpr ⟨he, h⟩)
    exact sum_nonneg fun T hT => deg3_wtP B hX h8 hall hp hq hpq h hT
  have s1 : ∑ e ∈ X.offDiag, w e = ∑ p ∈ X, ∑ T ∈ hole X p, ∑ q ∈ T, wtP W X C p q T := sum_pairsR _
  have n1 := card_filter_add_card_filter_not (s := X.offDiag) (fun e => edgeDeg X e.1 e.2 = 3)
  rw [offDiag_card] at n1
  change (pairs3 X).card + (pairsN X).card = _ at n1
  have n1' : ((pairs3 X).card : ℝ) + (pairsN X).card = (X.card : ℝ) * X.card - X.card := by
    have : X.card ≤ X.card * X.card := Nat.le_mul_self _
    have h : ((pairs3 X).card : ℤ) + (pairsN X).card = (X.card : ℤ) * X.card - X.card := by zify [this] at n1; exact n1
    exact_mod_cast h
  have n3 := card_pairs3 hX h8 hall
  -- one corner
  have s2 : ∑ p ∈ X, ∑ T ∈ hole X p, ∑ q ∈ T, wtP W X C p q T ≤ ∑ p ∈ X, ∑ T ∈ hole X p,
      (W.al + W.be * (4 - (posAt C p T : ℝ)) + W.de * (((inn X p T).card : ℝ) - 2)
        - (if (inn X p T).card = 1 then W.c0 / 2 else 0) + 70 * (dfc C p T : ℝ) + (if EvenP C T p then 21 else 0)
        - (if Pat C p T then 0 else 4) + negF X C p T * ((151 - 4 * W.be) / 4)) :=
    sum_le_sum fun p hp => sum_le_sum fun T hT => pair_budget B hX h8 hall hp g hT
  have ch : ∀ p ∈ X, ((hole X p).card : ℝ) = X.card - 4 := fun p hp => by
    have : ((hole X p).card : ℝ) + 4 = X.card := by exact_mod_cast card_hole hX hp (by omega) hall
    linarith
  have c1 : ∑ p ∈ X, ∑ _T ∈ hole X p, (1 : ℝ) = X.card * (X.card - 4) := by
    rw [sum_congr rfl fun p hp => show ∑ _T ∈ hole X p, (1 : ℝ) = X.card - 4 by rw [sum_const, nsmul_eq_mul, mul_one, ch p hp],
      sum_const, nsmul_eq_mul]
  have c2 : ∑ p ∈ X, ∑ T ∈ hole X p, (posAt C p T : ℝ) = 4 * ((tets X).card - numNeg X C) + X.card * (X.card - 5) := by
    exact_mod_cast sum_posAt hX h8 hall g
  have c3 : ∑ p ∈ X, ∑ T ∈ hole X p, ((inn X p T).card : ℝ) = X.card * (2 * (X.card - 4) - 2) := by
    rw [sum_congr rfl fun p hp => show ∑ T ∈ hole X p, ((inn X p T).card : ℝ) = 2 * (X.card - 4) - 2 by
      have : ∑ T ∈ hole X p, ((inn X p T).card : ℝ) = 2 * (hole X p).card - 2 := by exact_mod_cast sum_inn hX h8 hall hp
      rw [this, ch p hp], sum_const, nsmul_eq_mul]
  have c4 : ∑ p ∈ X, ∑ T ∈ hole X p, (if (inn X p T).card = 1 then W.c0 / 2 else 0)
      = W.c0 / 2 * ((∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card : ℕ) : ℝ) := by
    push_cast; rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have c5 : ∑ p ∈ X, ∑ T ∈ hole X p, (if EvenP C T p then (21 : ℝ) else 0) = 21 * evenH X C := by
    unfold evenH; push_cast; rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have c6 : ∑ p ∈ X, ∑ T ∈ hole X p, (if Pat C p T then (0 : ℝ) else 4) = 4 * numNP X C := by
    unfold numNP; push_cast; rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter_add_sum_filter_not (hole X p) (fun T => Pat C p T), sum_congr rfl fun T hT => ite_eq_left (mem_filter.mp hT).2,
      sum_congr (s₁ := (hole X p).filter fun T => ¬ Pat C p T) rfl fun T hT => ite_eq_right (mem_filter.mp hT).2]
    rw [sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]
  have c7 : ∑ p ∈ X, ∑ T ∈ hole X p, (negF X C p T : ℝ) = 4 * numNeg X C := by exact_mod_cast sum_negF (C := C) hX h8 hall
  have c8 : ∑ p ∈ X, ∑ T ∈ hole X p, (dfc C p T : ℝ) = ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) := by push_cast; rfl
  have F : (2 : ℝ) * (tets X).card = (X.card : ℝ) ^ 2 - 3 * X.card := by exact_mod_cast card_tets hall hX (by omega)
  have key : ∑ p ∈ X, ∑ T ∈ hole X p,
      (W.al + W.be * (4 - (posAt C p T : ℝ)) + W.de * (((inn X p T).card : ℝ) - 2)
        - (if (inn X p T).card = 1 then W.c0 / 2 else 0) + 70 * (dfc C p T : ℝ) + (if EvenP C T p then 21 else 0)
        - (if Pat C p T then 0 else 4) + negF X C p T * ((151 - 4 * W.be) / 4))
      = (W.al + 4 * W.be - 2 * W.de) * ∑ p ∈ X, ∑ _T ∈ hole X p, (1 : ℝ) - W.be * ∑ p ∈ X, ∑ T ∈ hole X p, (posAt C p T : ℝ)
        + W.de * ∑ p ∈ X, ∑ T ∈ hole X p, ((inn X p T).card : ℝ) - ∑ p ∈ X, ∑ T ∈ hole X p, (if (inn X p T).card = 1 then W.c0 / 2 else 0)
        + 70 * ∑ p ∈ X, ∑ T ∈ hole X p, (dfc C p T : ℝ) + ∑ p ∈ X, ∑ T ∈ hole X p, (if EvenP C T p then (21 : ℝ) else 0)
        - ∑ p ∈ X, ∑ T ∈ hole X p, (if Pat C p T then (0 : ℝ) else 4)
        + ((151 - 4 * W.be) / 4) * ∑ p ∈ X, ∑ T ∈ hole X p, (negF X C p T : ℝ) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun T _ => by ring
  rw [key, c1, c2, c3, c4, c5, c6, c7, c8] at s2
  have n3' : ((pairs3 X).card : ℝ) ≤ ((∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card : ℕ) : ℝ) := by exact_mod_cast n3
  have m := mul_le_mul_of_nonneg_left n3' (show 0 ≤ W.c0 / 2 by linarith [B.c00])
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have t := s0.trans (s1.le.trans s2)
  generalize ((∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card : ℕ) : ℝ) = j1 at *
  generalize ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) = dd at *
  have F' : ((tets X).card : ℝ) = ((X.card : ℝ) ^ 2 - 3 * X.card) / 2 := by linarith
  have N' : ((pairsN X).card : ℝ) = (X.card : ℝ) * X.card - X.card - (pairs3 X).card := by linarith
  rw [F'] at t; rw [N']; unfold Wts.eps
  change _ + ∑ e ∈ pairsN X, w e ≤ _
  linarith

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.sum_weights
