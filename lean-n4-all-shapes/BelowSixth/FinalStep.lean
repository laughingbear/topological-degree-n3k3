import BelowSixth.LemmaL

/-!
# P707, step 2, part 17: the final sum.  `LocalBound` implies the claim of P707.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {u : V4}

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X)
include hX h8 hall

open Classical in
/-- at least `(n² + 3n)/3` ordered pairs have degree different from 3 -/
lemma card_pairsN : (X.card : ℤ) ^ 2 + 3 * X.card ≤ 3 * (pairsN X).card := by
  have n1 := card_filter_add_card_filter_not (s := X.offDiag) (fun e => edgeDeg X e.1 e.2 = 3)
  rw [offDiag_card] at n1
  change (pairs3 X).card + (pairsN X).card = _ at n1
  have n1' : ((pairs3 X).card : ℤ) + (pairsN X).card = (X.card : ℤ) * X.card - X.card := by
    have : X.card ≤ X.card * X.card := Nat.le_mul_self _
    zify [this] at n1; exact n1
  have n3 := card_pairs3 hX h8 hall
  have n3' : ((pairs3 X).card : ℤ) ≤ ∑ p ∈ X, (((hole X p).filter fun T => (inn X p T).card = 1).card : ℤ) := by exact_mod_cast n3
  have each : ∀ p ∈ X, 3 * (((hole X p).filter fun T => (inn X p T).card = 1).card : ℤ) ≤ 2 * X.card - 6 := by
    intro p hp
    have i := sum_inn hX h8 hall hp
    have c := card_hole hX hp (by omega) hall
    have s : ∑ T ∈ hole X p, (3 * if (inn X p T).card = 1 then (1 : ℤ) else 0) ≤ ∑ T ∈ hole X p, (4 - ((inn X p T).card : ℤ)) := by
      refine sum_le_sum fun T hT => ?_
      have h1 := inn_pos hX h8 hall hp hT
      have h4 : (inn X p T).card ≤ 4 := by
        rw [← (hole_facts hT).2.2.1]; exact card_le_card fun y hy => (mem_inn.mp hy).1
      generalize (inn X p T).card = j at *
      interval_cases j <;> norm_num
    rw [← mul_sum, sum_sub_distrib, i, sum_const, nsmul_eq_mul] at s
    rw [card_filter]; push_cast
    have c' : ((hole X p).card : ℤ) + 4 = X.card := by exact_mod_cast c
    linarith
  have t := sum_le_sum each
  rw [← mul_sum, sum_const, nsmul_eq_mul] at t
  linarith

omit h8 hall in
open Classical in
lemma sum_starFacts : ∑ e ∈ pairsN X, (starFacts X C e.1 e.2).card ≤ 192 * (badFacts X C).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := pairsN X) (t := badFacts X C) (fun e f => f ∈ starFacts X C e.1 e.2)
  have a : ∀ e ∈ pairsN X, (bipartiteAbove (fun (e : V5 × V5) f => f ∈ starFacts X C e.1 e.2) (badFacts X C) e).card
      = (starFacts X C e.1 e.2).card := fun e _ => by
    congr 1; ext f; rw [bipartiteAbove, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_starFacts.mp h).1, h⟩⟩
  rw [sum_congr rfl a] at h
  rw [h, mul_comm]
  exact (sum_le_sum fun f hf => stars_per_fact hX hf).trans (by rw [sum_const, smul_eq_mul])

omit hX h8 hall in
open Classical in
lemma sum_unclean : ∑ e ∈ pairsN X, unclean X C e.1 e.2 ≤ 8 * numUnclean X C := by
  have h0 : ∑ e ∈ pairsN X, unclean X C e.1 e.2 ≤ ∑ e ∈ X.offDiag, unclean X C e.1 e.2 :=
    sum_le_sum_of_subset (filter_subset _ _)
  refine h0.trans ?_
  have s := sum_pairs (X := X) (fun p _ T => if ¬ Clean X C p T then 1 else 0)
  have l : ∀ e : V5 × V5, (((fan X e.1 e.2).filter fun T => ¬ Clean X C e.1 T).card : ℤ)
      = ∑ T ∈ fan X e.1 e.2, if ¬ Clean X C e.1 T then 1 else 0 := fun e => by rw [card_filter]; push_cast; rfl
  have r : ∑ p ∈ X, ∑ T ∈ hole X p, ∑ _q ∈ T, (if ¬ Clean X C p T then (1 : ℤ) else 0) = 4 * numUnclean X C := by
    unfold numUnclean; push_cast; rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter]; push_cast; rw [mul_sum]
    exact sum_congr rfl fun T hT => by rw [sum_const, (hole_facts hT).2.2.1, nsmul_eq_mul]; push_cast; rfl
  rw [r] at s
  have sw := sum_swap (X := X) (fun e => ∑ T ∈ fan X e.1 e.2, if ¬ Clean X C e.1 T then (1 : ℤ) else 0)
  have : ((∑ e ∈ X.offDiag, unclean X C e.1 e.2 : ℕ) : ℤ) = 8 * numUnclean X C := by
    unfold unclean; push_cast
    have l1 := sum_congr rfl fun e (_ : e ∈ X.offDiag) => l e
    have l2 := sum_congr rfl fun e (_ : e ∈ X.offDiag) => l (e.2, e.1)
    rw [sum_add_distrib]
    rw [s] at l1 sw
    have l2' := l2.trans sw
    refine (congrArg₂ (· + ·) l1 l2').trans ?_
    ring
  exact_mod_cast this.le

open Classical in
/-- **The count, for one general map**: `n² ≤ 10^10 (4n² - 14n - 24 d)`. -/
theorem count (hLB : LocalBound) (h20 : 20 ≤ X.card) (h5 : 5 ≤ X.card) (g : GenU X C u) (hgen : General X C u) :
    (X.card : ℝ) ^ 2 ≤ 10 ^ 10 * (4 * (X.card : ℝ) ^ 2 - 14 * X.card - 24 * shapeDegree X hX h5 C u) := by
  have id := degree_identity hX (by omega) hall g hgen h5
  have ce := costE_le u C _ X rfl h5 hX hall g
  have bf := card_badFacts hX g.g4 h5
  have uc := numUnclean_le hX h8 g.g4
  have up := sum_F10_le hX h8 hall g.g4
  have pn := card_pairsN hX h8 hall
  -- lower bound for the sum
  have lo : ∀ e ∈ pairsN X, 1 - 901 * ((7 * (2 * (starFacts X C e.1 e.2).card) + unclean X C e.1 e.2 : ℕ) : ℤ) ≤ F10 X C e.1 e.2 := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp h1
    exact star_bound hX h8 hall hp hq hpq h2 hLB h20 g.g4
  have s := (sum_le_sum lo).trans up
  have s1 := sum_starFacts (C := C) hX
  have s2 := sum_unclean (X := X) (C := C)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at s
  have e : ∑ e ∈ pairsN X, ((7 * (2 * (starFacts X C e.1 e.2).card) + unclean X C e.1 e.2 : ℕ) : ℤ)
      = 14 * ((∑ e ∈ pairsN X, (starFacts X C e.1 e.2).card : ℕ) : ℤ) + ((∑ e ∈ pairsN X, unclean X C e.1 e.2 : ℕ) : ℤ) := by
    push_cast; rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
  rw [e] at s
  -- everything in real numbers
  have s1' : ((∑ e ∈ pairsN X, (starFacts X C e.1 e.2).card : ℕ) : ℝ) ≤ 192 * (badFacts X C).card := by exact_mod_cast s1
  have s2' : ((∑ e ∈ pairsN X, unclean X C e.1 e.2 : ℕ) : ℝ) ≤ 8 * numUnclean X C := by exact_mod_cast s2
  have s' : ((pairsN X).card : ℝ) - 901 * (14 * ((∑ e ∈ pairsN X, (starFacts X C e.1 e.2).card : ℕ) : ℝ)
      + ((∑ e ∈ pairsN X, unclean X C e.1 e.2 : ℕ) : ℝ)) ≤ 112 * numUnclean X C := by exact_mod_cast s
  have pn' : (X.card : ℝ) ^ 2 + 3 * X.card ≤ 3 * (pairsN X).card := by exact_mod_cast pn
  have uc' : (numUnclean X C : ℝ) ≤ (badFacts X C).card + 4 * numNeg X C := by exact_mod_cast uc
  have id' : 24 * (shapeDegree X hX h5 C u : ℝ) + 5 * numNeg X C + 3 * numBad X C u
      + 2 * ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) = 4 * (X.card : ℝ) ^ 2 - 14 * X.card := by exact_mod_cast id
  have d0 : (0 : ℝ) ≤ ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) := by
    exact_mod_cast sum_nonneg fun v _ => sum_nonneg fun T hT => (pat_dfc hX g.g4 hT).1
  have q0 : (0 : ℝ) ≤ numNeg X C := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ numBad X C u := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  generalize ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) = dd at *
  generalize ((∑ e ∈ pairsN X, (starFacts X C e.1 e.2).card : ℕ) : ℝ) = sf at *
  generalize ((∑ e ∈ pairsN X, unclean X C e.1 e.2 : ℕ) : ℝ) = su at *
  linarith

end

/-- the bound for `d` from the count -/
lemma one_side (hLB : LocalBound) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (h20 : 20 ≤ X.card) (z : V4)
    (hC : General X C z) : (shapeDegree X hX h5 C z : ℝ) ≤ (1 / 6 - 4 / 10 ^ 12) * (X.card : ℝ) ^ 2 := by
  obtain ⟨C', x, T, e⟩ := exists_total hX h5 (hall.verts hX h5) hC
  have g : GenU X C' z := ⟨T.t4, T.tz⟩
  have hgen : General X C' z := by
    intro a b c d hf
    have hs := hf.1
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Surface.facet_ne (K := surf X hX h5) (mem_facets.mpr hf)
    have ha := hs (show a ∈ _ by simp)
    have hb := hs (show b ∈ _ by simp)
    have hc := hs (show c ∈ _ by simp)
    have hd := hs (show d ∈ _ by simp)
    refine ⟨T.t4 a ha b hb c hc d hd n1 n2 n3 n4 n5 n6, T.tz b hb c hc d hd n4 n5 n6, ?_, ?_, ?_⟩
    · rw [D_swap12]; exact neg_ne_zero.mpr (T.tz a ha c hc d hd n2 n3 n6)
    · rw [D_swap23, D_swap12, neg_neg]; exact T.tz a ha b hb d hd n1 n3 n5
    · rw [D_swap34, D_swap23, D_swap12, neg_neg]; exact neg_ne_zero.mpr (T.tz a ha b hb c hc n1 n2 n4)
  have h := count hX (by omega) hall hLB h20 h5 g hgen
  rw [e] at h
  have n0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  nlinarith [sq_nonneg (X.card : ℝ)]

/-- **P707 from `LocalBound`**, with a better constant than on the page. -/
theorem all_edges_bound (hLB : LocalBound) (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) (hall : AllEdges X) (z : V4)
    (hC : General X C z) : (|shapeDegree X hX h5 C z| : ℝ) ≤ (1 / 6 - 4 / 10 ^ 12) * (X.card : ℝ) ^ 2 := by
  rcases Nat.lt_or_ge X.card 20 with h | h
  · have t := twelve_degree_le hX h5 h6 (hall.verts hX h5) hC
    have t' : (12 : ℝ) * |(shapeDegree X hX h5 C z : ℝ)| ≤ 2 * (X.card : ℝ) ^ 2 - 7 * X.card := by exact_mod_cast t
    have a : (6 : ℝ) ≤ X.card := by exact_mod_cast h6
    have b : (X.card : ℝ) ≤ 20 := by exact_mod_cast h.le
    nlinarith
  · have a := one_side hLB hX h5 hall h z hC
    have b := one_side hLB hX h5 hall h _ hC.refl
    rw [degree_refl hX h5] at b
    push_cast at b
    exact abs_le.mpr ⟨by linarith, a⟩

/-- **Step 2 is done**: the statement of P707 follows from the one assumption `LocalBound`. -/
theorem step2 : Step2 := by
  intro hLB X hX h5 C z h6 hall hC
  have h := all_edges_bound hLB hX h5 h6 hall z hC
  have n0 : (0 : ℝ) ≤ (X.card : ℝ) ^ 2 := by positivity
  refine h.trans ?_
  nlinarith

end Shapes.P707
#print axioms Shapes.P707.step2
