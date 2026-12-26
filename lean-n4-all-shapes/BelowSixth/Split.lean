import BelowSixth.BallTree2

/-!
# P707, step 3, part 1: six corners, and the two diagonals of a tetrahedron of the ball
* All edges present: the relation between six corners always has three positive and three negative coefficients.
* In a tetrahedron `S` of the ball (exactly `p, q` beyond) two corners go with `p` and two with `q`; the two corners that
  go with `q` form one diagonal, the two that go with `p` the other (section 5 of P707, second half).
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {p q : V5}

open Classical in
/-- **Three against three.**  If `Σ μ x • x = 0` over at most six corners, not all `μ` zero, then exactly... at least
three `μ` are positive. -/
lemma three_pos (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) {S : Finset V5} (hS : S ⊆ X) {μ : V5 → ℝ}
    (h0 : ∑ x ∈ S, μ x • x = 0) (hne : ∃ x ∈ S, μ x ≠ 0) : 3 ≤ (S.filter fun x => 0 < μ x).card := by
  by_contra! hlt
  -- an edge that contains the positive corners
  obtain ⟨e, he, h2, hpe⟩ : ∃ e ⊆ X, e.card = 2 ∧ S.filter (fun x => 0 < μ x) ⊆ e := by
    obtain ⟨e, h1, h2, h3⟩ := exists_subsuperset_card_eq ((filter_subset (fun x => 0 < μ x) S).trans hS)
      (show (S.filter fun x => 0 < μ x).card ≤ 2 by omega) (show 2 ≤ X.card by omega)
    exact ⟨e, h2, h3, h1⟩
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
  obtain ⟨T, hT, hTe, _⟩ := hall a (he (by simp)) b (he (by simp)) hab
  obtain ⟨f, f0, fp⟩ := hX.sub_facet hT hTe
  have ev := congrArg f h0
  rw [map_sum, map_zero] at ev
  simp only [map_smul, smul_eq_mul] at ev
  have le : ∀ x ∈ S, μ x * f x ≤ 0 := by
    intro x hx
    by_cases hxe : x ∈ ({a, b} : Finset V5)
    · rw [f0 x hxe, mul_zero]
    · have : ¬ 0 < μ x := fun h => hxe (hpe (mem_filter.mpr ⟨hx, h⟩))
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp this) (fp x (hS hx) hxe).le
  have z := (sum_eq_zero_iff_of_nonpos le).mp ev
  -- so `μ` is zero outside the edge, and two corners are independent
  have z' : ∀ x ∈ S, x ∉ ({a, b} : Finset V5) → μ x = 0 := fun x hx hxe =>
    (mul_eq_zero.mp (z x hx)).resolve_right (fp x (hS hx) hxe).ne'
  obtain ⟨x, hx, hμ⟩ := hne
  obtain ⟨g, hg⟩ := hX.exists_form he (by rw [h2]; norm_num) (fun y => if y = x then 1 else 0)
  have ev := congrArg g h0
  rw [map_sum, map_zero] at ev
  simp only [map_smul, smul_eq_mul] at ev
  have hxe : x ∈ ({a, b} : Finset V5) := by by_contra h; exact hμ (z' x hx h)
  rw [sum_eq_single_of_mem x hx fun y hy hyx => by
    by_cases hye : y ∈ ({a, b} : Finset V5)
    · rw [hg y hye, ite_eq_right hyx, mul_zero]
    · rw [z' y hy hye, zero_mul], hg x hxe, ite_eq_left rfl, mul_one] at ev
  exact hμ ev

/-- The relation between the six corners `p, q` and `S`: for a triangle `τ = S - x` the coefficient of `x` is, up to a
common factor, the plane determinant `D q p` modulo `τ`. -/
lemma six_rel (hX : Config X) {S : Finset V5} (hS : S ⊆ X) (h4 : S.card = 4) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
    (hpS : p ∉ S) (hqS : q ∉ S) : ∃ μ : V5 → ℝ, ∑ x ∈ insert p (insert q S), μ x • x = 0 ∧
      μ p = dL S q ∧ μ q = - dL S p ∧ ∀ x ∈ S, μ x ≠ 0 := by
  classical
  -- write `p` and `q` in the basis `S + p`
  have c5 : (insert p S).card = 5 := by rw [card_insert_of_notMem hpS, h4]
  have hsub : insert p S ⊆ X := insert_subset hp hS
  have hi : LinearIndependent ℝ (fun x : ((insert p S : Finset V5) : Set V5) => (x : V5)) := hX.indep _ hsub c5.le
  have hs : Submodule.span ℝ (((insert p S : Finset V5) : Set V5)) = ⊤ := by
    have := hi.span_eq_top_of_card_eq_finrank' (by simp [c5])
    rwa [Subtype.range_coe] at this
  have hqm : dL S p • q ∈ Submodule.span ℝ (((insert p S : Finset V5) : Set V5)) := by rw [hs]; trivial
  obtain ⟨c, _, hc⟩ := (Submodule.mem_span_finset).mp hqm
  have np := dL_ne hX hS h4 hp hpS
  have nq := dL_ne hX hS h4 hq hqS
  rw [sum_insert hpS] at hc
  have cp : c p = dL S q := by
    have := congrArg (dL S) hc
    rw [map_add, map_sum, map_smul, map_smul, sum_eq_zero fun x hx => by rw [map_smul, dL_zero h4 hx, smul_zero], add_zero,
      smul_eq_mul, smul_eq_mul] at this
    exact mul_right_cancel₀ np (this.trans (mul_comm _ _))
  have hqpS : p ∉ insert q S := by rw [mem_insert, not_or]; exact ⟨hpq, hpS⟩
  let μ : V5 → ℝ := fun x => if x = q then - dL S p else c x
  have μp : μ p = dL S q := by simp only [μ, ite_eq_right hpq, cp]
  have μq : μ q = - dL S p := by simp [μ]
  have μS : ∀ x ∈ S, μ x = c x := fun x hx => by simp only [μ]; exact ite_eq_right (fun e : x = q => hqS (by rw [← e]; exact hx))
  have rel : ∑ x ∈ insert p (insert q S), μ x • x = 0 := by
    rw [sum_insert hqpS, sum_insert hqS, sum_congr rfl fun x hx => by rw [μS x hx], μp, μq, ← cp]
    rw [neg_smul, ← hc]; abel
  refine ⟨μ, rel, μp, μq, fun x hx h => ?_⟩
  -- a zero coefficient would give a relation between five corners
  have hx5 : (insert p (insert q (S.erase x))).card = 5 := by
    have n1 : q ∉ S.erase x := fun h => hqS (mem_erase.mp h).2
    have n2 : p ∉ insert q (S.erase x) := by rw [mem_insert, not_or]; exact ⟨hpq, fun h => hpS (mem_erase.mp h).2⟩
    rw [card_insert_of_notMem n2, card_insert_of_notMem n1, card_erase_of_mem hx, h4]
  have hsub' : insert p (insert q (S.erase x)) ⊆ X := insert_subset hp (insert_subset hq ((erase_subset _ _).trans hS))
  obtain ⟨g, hg⟩ := hX.exists_form hsub' hx5.le (fun y => if y = p then 1 else 0)
  have ev := congrArg g rel
  rw [map_sum, map_zero, sum_insert hqpS] at ev
  simp only [map_smul, smul_eq_mul] at ev
  rw [hg p (mem_insert_self _ _), ite_eq_left rfl, mul_one, sum_eq_zero, add_zero, μp] at ev
  · exact nq ev
  · intro y hy
    by_cases hyx : y = x
    · rw [hyx, h, zero_mul]
    · have : y ∈ insert p (insert q (S.erase x)) := by
        rcases mem_insert.mp hy with rfl | hy
        · simp
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hyx, hy⟩))
      rw [hg y this, ite_eq_right (fun e : y = p => hqpS (by rw [← e]; exact hy)), mul_zero]

open Classical in
/-- **The two diagonals.**  In a tetrahedron of the ball two corners have the sign of `p` in the relation of the six
corners, the other two the sign of `q`. -/
theorem two_diagonals (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hpq : p ≠ q) {S : Finset V5}
    (hS : S ∈ ball X p q) : ∃ μ : V5 → ℝ, ∑ x ∈ insert p (insert q S), μ x • x = 0 ∧ 0 < μ p ∧ μ q < 0 ∧
      (∀ x ∈ S, μ x ≠ 0) ∧ (S.filter fun x => 0 < μ x).card = 2 ∧ (S.filter fun x => μ x < 0).card = 2 := by
  obtain ⟨h1, h2, hp, hpS, hq, hqS, hs, _⟩ := (mem_ball_iff hX).mp hS
  obtain ⟨μ, r, mp, mq, mS⟩ := six_rel hX h1 h2 hp hq hpq hpS hqS
  -- choose the sign such that `μ p > 0`
  obtain ⟨ν, r, np, nq, nS⟩ : ∃ ν : V5 → ℝ, ∑ x ∈ insert p (insert q S), ν x • x = 0 ∧ 0 < ν p ∧ ν q < 0 ∧ ∀ x ∈ S, ν x ≠ 0 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨μ, r, by rw [mp]; exact a, by rw [mq]; linarith, mS⟩
    · refine ⟨fun x => - μ x, by simp only [neg_smul, sum_neg_distrib, r, neg_zero], by show 0 < - μ p; rw [mp]; linarith,
        by show - μ q < 0; rw [mq]; linarith, fun x hx => neg_ne_zero.mpr (mS x hx)⟩
  have hqpS : p ∉ insert q S := by rw [mem_insert, not_or]; exact ⟨hpq, hpS⟩
  have sub : insert p (insert q S) ⊆ X := insert_subset hp (insert_subset hq h1)
  have a := three_pos hX (by omega) hall sub r ⟨p, mem_insert_self _ _, np.ne'⟩
  have b := three_pos hX (by omega) hall sub (μ := fun x => - ν x) (by simp only [neg_smul, sum_neg_distrib, r, neg_zero])
    ⟨p, mem_insert_self _ _, neg_ne_zero.mpr np.ne'⟩
  rw [filter_insert, ite_eq_left np, filter_insert, ite_eq_right nq.not_gt,
    card_insert_of_notMem fun h => hpS (mem_filter.mp h).1] at a
  rw [filter_insert, ite_eq_right (by linarith), filter_insert, ite_eq_left (by linarith),
    card_insert_of_notMem fun h => hqS (mem_filter.mp h).1] at b
  have c := card_filter_add_card_filter_not (s := S) (fun x => 0 < ν x)
  have d : S.filter (fun x => ¬ 0 < ν x) = S.filter fun x => ν x < 0 :=
    filter_congr fun x hx => ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (nS x hx), fun h => h.not_gt⟩
  have e : S.filter (fun x => 0 < - ν x) = S.filter fun x => ν x < 0 := filter_congr fun x _ => neg_pos
  rw [d, h2] at c
  rw [e] at b
  exact ⟨ν, r, np, nq, nS, by omega, by omega⟩

end Shapes.P707
#print axioms Shapes.P707.two_diagonals
