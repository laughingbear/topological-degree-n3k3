import Priced.Charge

/-!
# P881, Lemma 3 and the theorem of section 7, from (P-price) and (H)
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {u : V4} {W : Wts} {L : PatList}

/-- the number `G(pq)` with the damages cut at 3 is not negative -/
lemma star_ge (hP : PPrice L) (hH : HFin W L) {p q : V5} (s : Star X C p q) :
    0 ≤ - W.c0 + ∑ T ∈ fan X p q, wtP W X C p q T + ∑ T ∈ fan X q p, wtP W X C q p T + ∑ S ∈ ball X p q, (dmg X C p q S : ℝ) := by
  refine (hH X C p q s (fun S => min 3 (dmg X C p q S)) (fun S => min_le_left _ _) fun O r h => ?_).trans ?_
  · have a := hP X C p q s O r h
    have b := L.le3 X C p q O r h.2.2.2.2
    by_cases k : ∃ S ∈ O, 3 ≤ dmg X C p q S
    · obtain ⟨S, hS, h3⟩ := k
      have := single_le_sum (f := fun S => min 3 (dmg X C p q S)) (fun _ _ => Nat.zero_le _) hS
      omega
    · push Not at k
      rw [sum_congr rfl fun S hS => show min 3 (dmg X C p q S) = dmg X C p q S from min_eq_right (k S hS).le]; exact a
  · refine add_le_add le_rfl (sum_le_sum fun S _ => ?_)
    exact_mod_cast min_le_right 3 (dmg X C p q S)

open Classical in
/-- **Lemma 3 of P881**, for one general map: `70(2V² - 12d) ≥ eps V² + V(595 + 4al + 5be + 2de - c0/2) - 315`. -/
theorem lemma3 (B : Budget W) (hP : PPrice L) (hH : HFin W L) (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (h5 : 5 ≤ X.card)
    (g : GenU X C u) (hgen : General X C u) :
    W.eps * (X.card : ℝ) ^ 2 + X.card * (595 + 4 * W.al + 5 * W.be + 2 * W.de - W.c0 / 2) - 315
      ≤ 70 * (2 * (X.card : ℝ) ^ 2 - 12 * shapeDegree X hX h5 C u) := by
  have l1 := lemma1 hX (by omega) h5 hall g hgen
  have sw := sum_weights hX h8 hall B g.g4
  have sd := sum_dmg (C := C) hX (by omega)
  have ep := even_prices (X := X) (C := C)
  have eh := evenH_le (C := C) hX
  let w : V5 × V5 → ℝ := fun e => ∑ T ∈ fan X e.1 e.2, wtP W X C e.1 e.2 T
  have s := sum_nonneg fun e (he : e ∈ pairsN X) => by
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp h1
    exact star_ge hP hH (p := e.1) (q := e.2) ⟨hX, h8, hall, g.g4, hp, hq, hpq, h2⟩
  have sym : ∑ e ∈ pairsN X, w (e.2, e.1) = ∑ e ∈ pairsN X, w e := by
    unfold pairsN; rw [sum_filter, sum_filter, ← sum_swapR fun e => if ¬ edgeDeg X e.1 e.2 = 3 then w e else 0]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp he
    exact if_congr (by rw [edgeDeg_comm hX h8 hp hq hpq]) rfl rfl
  have e1 : ∑ e ∈ pairsN X, (- W.c0 + ∑ T ∈ fan X e.1 e.2, wtP W X C e.1 e.2 T + ∑ T ∈ fan X e.2 e.1, wtP W X C e.2 e.1 T
      + ∑ S ∈ ball X e.1 e.2, (dmg X C e.1 e.2 S : ℝ))
      = 2 * ∑ e ∈ pairsN X, (- W.c0 / 2 + w e) + ((∑ e ∈ pairsN X, ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S : ℕ) : ℝ) := by
    change ∑ e ∈ pairsN X, (- W.c0 + w e + w (e.2, e.1) + ∑ S ∈ ball X e.1 e.2, (dmg X C e.1 e.2 S : ℝ)) = _
    push_cast
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sym, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  rw [e1] at s
  have sd' : ((∑ e ∈ pairsN X, ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S : ℕ) : ℝ) ≤
      2 * (24 * numNeg X C + 4 * numNP X C + 3 * (evL X C 2).card + (evL X C 3).card) := by exact_mod_cast sd
  have eh' : (evenH X C : ℝ) ≤ (evL X C 1).card := by exact_mod_cast eh
  have n2 : (0 : ℝ) ≤ (evL X C 2).card := Nat.cast_nonneg _
  change ∑ e ∈ pairsN X, (- W.c0 / 2 + w e) ≤ _ at sw
  rw [l1]
  generalize ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) = dd at *
  generalize ((∑ e ∈ pairsN X, ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S : ℕ) : ℝ) = dm at *
  generalize ∑ e ∈ pairsN X, (- W.c0 / 2 + w e) = ww at *
  linarith

/-- the bound for `d` -/
lemma one_side (B : Budget W) (h45 : 45 ≤ 595 + 4 * W.al + 5 * W.be + 2 * W.de - W.c0 / 2) (hP : PPrice L) (hH : HFin W L) (hX : Config X)
    (h5 : 5 ≤ X.card) (hall : AllEdges X) (h8 : 8 ≤ X.card) (z : V4) (hC : General X C z) :
    (shapeDegree X hX h5 C z : ℝ) ≤ (1 / 6 - W.eps / 840) * (X.card : ℝ) ^ 2 := by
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
  have h := lemma3 B hP hH hX h8 hall h5 g hgen
  rw [e] at h
  have n0 : (8 : ℝ) ≤ X.card := by exact_mod_cast h8
  have k := mul_le_mul_of_nonneg_left h45 (show (0 : ℝ) ≤ X.card by linarith)
  linarith

/-- **The theorem of P881, section 7**: the bound follows from (P-price) and (H). -/
theorem section7 : Section7 := by
  intro W L B he h45 hP hH X hX h5 C z h7 hall hC
  rcases Nat.lt_or_ge X.card 8 with h | h
  · have t := twelve_degree_le hX h5 (by omega) (hall.verts hX h5) hC
    have t' : (12 : ℝ) * |(shapeDegree X hX h5 C z : ℝ)| ≤ 2 * (X.card : ℝ) ^ 2 - 7 * X.card := by exact_mod_cast t
    have a : (X.card : ℝ) = 7 := by exact_mod_cast (show X.card = 7 by omega)
    rw [a] at t' ⊢; linarith
  · have a := one_side B h45 hP hH hX h5 hall h z hC
    have b := one_side B h45 hP hH hX h5 hall h _ hC.refl
    rw [degree_refl hX h5] at b
    push_cast at b
    exact abs_le.mpr ⟨by linarith, a⟩

/-- with the weights of CERT1 only the two assumptions are left (for a list `L` of patterns) -/
theorem cert1_from (L : PatList) (hP : PPrice L) (hH : HFin cert1 L) : PricedBound (32347 / 2500000) := by
  have e : cert1.eps = 32347 / 2500000 := by unfold Wts.eps cert1; norm_num
  rw [← e]
  exact section7 cert1 L cert1_budget (by rw [e]; norm_num) (by unfold cert1; norm_num) hP hH

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.section7
#print axioms Shapes.P707.Priced.cert1_from
