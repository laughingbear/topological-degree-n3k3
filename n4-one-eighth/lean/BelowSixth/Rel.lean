import BelowSixth.Split

/-!
# P707, section 6: the relations (V), (G1), (G2) for real corners and real vectors
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5}

/-- **(V)**, for any six vectors of 4-space -/
theorem rel_V (a b c d e f : V4) : D a b c d * D a b e f - D a b c e * D a b d f + D a b c f * D a b d e = 0 := by
  simp only [D_eq]; ring

lemma d5_zero {v : Fin 5 → V5} {i j : Fin 5} (h : v i = v j) (hij : i ≠ j) : d5 (v 0) (v 1) (v 2) (v 3) (v 4) = 0 := by
  unfold d5
  have : ![v 0, v 1, v 2, v 3, v 4] = v := by funext k; fin_cases k <;> rfl
  rw [this]; exact D5.map_eq_zero_of_eq _ h hij

lemma d5_lin (a b c y : V5) : ∃ l : V5 →ₗ[ℝ] ℝ, ∀ x, l x = d5 a b c y x := ⟨D5lin a b c y, fun x => by
  unfold d5; exact D5lin_apply _ _ _ _ _⟩

/-- five different corners -/
lemma d5_ne (hX : Config X) {a b c d e : V5} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (h : [a, b, c, d, e].Nodup) : d5 a b c d e ≠ 0 := by
  unfold d5
  refine D5_ne_zero hX (v := ![a, b, c, d, e]) ?_ ?_
  · have := List.nodup_iff_injective_get.mp h
    intro i j hij
    refine this (a₁ := i) (a₂ := j) ?_
    fin_cases i <;> fin_cases j <;> exact hij
  · intro i; fin_cases i <;> assumption

/-- **(G1)**, for seven points of which `a b c d e` are different corners -/
theorem rel_G1 (hX : Config X) {a b c d e : V5} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (h : [a, b, c, d, e].Nodup) (f g : V5) :
    d5 a b c d e * d5 a b c f g - d5 a b c d f * d5 a b c e g + d5 a b c d g * d5 a b c e f = 0 := by
  have z : ∀ y x, x ∈ insert y ({a, b, c} : Finset V5) → d5 a b c y x = 0 := by
    intro y x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact d5_zero (v := ![a, b, c, x, x]) (i := 3) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![x, b, c, y, x]) (i := 0) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![a, x, c, y, x]) (i := 1) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![a, b, x, y, x]) (i := 2) (j := 4) rfl (by decide)
  obtain ⟨le, e1⟩ := d5_lin a b c e
  obtain ⟨ld, e2⟩ := d5_lin a b c d
  obtain ⟨lf, e3⟩ := d5_lin a b c f
  have c5 : ({d, e, a, b, c} : Finset V5).card = 5 := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true] at h
    obtain ⟨⟨h1, h2, h3, h4, _⟩, ⟨h5, h6, h7, _⟩, ⟨h8, h9, _⟩, ⟨h10, _⟩, _⟩ := h
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton, not_or] <;> tauto
  -- as a linear function of `g`, with `f` a point: vanishes at `a b c`, `d`, `e`
  have := hX.form_ext (S := {d, e, a, b, c}) (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) c5
    (y := d5 a b c d e • lf - d5 a b c d f • le + d5 a b c e f • ld) (by
      intro w hw
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3]
      rcases mem_insert.mp hw with rfl | hw
      · rw [z w w (mem_insert_self _ _), d5_sw4 a b c w f, d5_sw4 a b c w e]; ring
      rcases mem_insert.mp hw with rfl | hw
      · rw [z w w (mem_insert_self _ _), d5_sw4 a b c w f]; ring
      · rw [z _ w (mem_insert_of_mem hw), z _ w (mem_insert_of_mem hw), z _ w (mem_insert_of_mem hw)]; ring)
  have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l g) this
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, LinearMap.zero_apply] at this
  linarith

/-- the linear relation between six corners, with its coefficients -/
theorem rel_six (hX : Config X) {a b c d e : V5} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (h : [a, b, c, d, e].Nodup) (f : V5) :
    d5 b c d e f • a - d5 a c d e f • b + d5 a b d e f • c - d5 a b c e f • d + d5 a b c d f • e - d5 a b c d e • f = 0 := by
  have c5 : ({a, b, c, d, e} : Finset V5).card = 5 := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true] at h
    obtain ⟨⟨h1, h2, h3, h4, _⟩, ⟨h5, h6, h7, _⟩, ⟨h8, h9, _⟩, ⟨h10, _⟩, _⟩ := h
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton, not_or] <;> tauto
  obtain ⟨l1, e1⟩ := d5_lin b c d e
  obtain ⟨l2, e2⟩ := d5_lin a c d e
  obtain ⟨l3, e3⟩ := d5_lin a b d e
  obtain ⟨l4, e4⟩ := d5_lin a b c e
  obtain ⟨l5, e5⟩ := d5_lin a b c d
  funext i
  let pr : V5 →ₗ[ℝ] ℝ := LinearMap.proj i
  have pv : ∀ x : V5, pr x = x i := fun x => rfl
  have := hX.form_ext (S := {a, b, c, d, e}) (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) c5
    (y := pr a • l1 - pr b • l2 + pr c • l3 - pr d • l4 + pr e • l5 - d5 a b c d e • pr) (by
      intro w hw
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, e4, e5]
      have z : ∀ (v : Fin 5 → V5) (i j : Fin 5), v i = v j → i ≠ j → d5 (v 0) (v 1) (v 2) (v 3) (v 4) = 0 := fun v i j => d5_zero
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · rw [show d5 w c d e w = 0 from z ![w, c, d, e, w] 0 4 rfl (by decide), show d5 w b d e w = 0 from z ![w, b, d, e, w] 0 4 rfl (by decide),
          show d5 w b c e w = 0 from z ![w, b, c, e, w] 0 4 rfl (by decide), show d5 w b c d w = 0 from z ![w, b, c, d, w] 0 4 rfl (by decide),
          show d5 b c d e w = d5 w b c d e by rw [d5_sw4, d5_sw3, d5_sw2, d5_sw1]; ring]; ring
      · rw [show d5 w c d e w = 0 from z ![w, c, d, e, w] 0 4 rfl (by decide), show d5 a w d e w = 0 from z ![a, w, d, e, w] 1 4 rfl (by decide),
          show d5 a w c e w = 0 from z ![a, w, c, e, w] 1 4 rfl (by decide), show d5 a w c d w = 0 from z ![a, w, c, d, w] 1 4 rfl (by decide),
          show d5 a c d e w = - d5 a w c d e by rw [d5_sw4, d5_sw3, d5_sw2]; ring]; ring
      · rw [show d5 b w d e w = 0 from z ![b, w, d, e, w] 1 4 rfl (by decide), show d5 a w d e w = 0 from z ![a, w, d, e, w] 1 4 rfl (by decide),
          show d5 a b w e w = 0 from z ![a, b, w, e, w] 2 4 rfl (by decide), show d5 a b w d w = 0 from z ![a, b, w, d, w] 2 4 rfl (by decide),
          show d5 a b d e w = d5 a b w d e by rw [d5_sw4, d5_sw3]; ring]; ring
      · rw [show d5 b c w e w = 0 from z ![b, c, w, e, w] 2 4 rfl (by decide), show d5 a c w e w = 0 from z ![a, c, w, e, w] 2 4 rfl (by decide),
          show d5 a b w e w = 0 from z ![a, b, w, e, w] 2 4 rfl (by decide), show d5 a b c w w = 0 from z ![a, b, c, w, w] 3 4 rfl (by decide),
          show d5 a b c e w = - d5 a b c w e by rw [d5_sw4]]; ring
      · rw [show d5 b c d w w = 0 from z ![b, c, d, w, w] 3 4 rfl (by decide), show d5 a c d w w = 0 from z ![a, c, d, w, w] 3 4 rfl (by decide),
          show d5 a b d w w = 0 from z ![a, b, d, w, w] 3 4 rfl (by decide), show d5 a b c w w = 0 from z ![a, b, c, w, w] 3 4 rfl (by decide)]; ring)
  have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l f) this
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, e4, e5, LinearMap.zero_apply, pv] at this
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  linarith

end Shapes.P707
#print axioms Shapes.P707.rel_V
#print axioms Shapes.P707.rel_G1
#print axioms Shapes.P707.rel_six
