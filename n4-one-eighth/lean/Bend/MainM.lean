import Bend.Gen3

/-!
# P1088, P1099: Theorems 22, 25 and 26
-/
open Finset
namespace Shapes.Bend

lemma OneSide.both {A B X : Type} {C : Vec A B X} (h : C.OneSide) : C.Both := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun j => (h2 j).2, fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
  · rw [(h2 j).1]; norm_num
  · rw [h3]; have := h4 i k; linarith
  · rw [h3, (h2 j).1]; norm_num

/-- **THEOREM 22 of P1088** -/
theorem theorem22 : Theorem22 := by
  intro ε ε0
  obtain ⟨K, hK⟩ := oneSide_up
  obtain ⟨n0, h0⟩ := gen (pow_small K) ε0
  refine ⟨n0, fun n hn A B X _ _ _ C F am hC hF => h0 (fun _ _ _ _ C => C.OneSide) (fun _ _ _ _ C hC p q r => ⟨fun i => hC.1 i, fun j => hC.2.1 j, fun k => hC.2.2.1 k, fun i k => hC.2.2.2 i k⟩) hK
    (fun _ A B X C hC => ⟨OneSide.both hC, fun w => ?_⟩) n hn A B X C F am hC hF⟩
  obtain ⟨h1, h2, h3, h4⟩ := hC
  refine ⟨fun i => ?_, fun j => ⟨?_, ?_⟩, fun k => ?_, fun i k => ?_⟩
  · simp [Vec.mv, bump_ap, h1]
  · simp [Vec.mv, bump_ap, (h2 j).1]
  · simp [Vec.mv, bump_ap, (h2 j).2]
  · simp [Vec.mv, bump_ap, h3]
  · have := h4 i k; simpa [Vec.mv, bump_ap] using this

/-- **THEOREM 26 of P1099** -/
theorem theorem26 : Theorem26 := by
  intro f hf up ε ε0
  obtain ⟨n0, h0⟩ := gen hf ε0
  exact ⟨n0, fun n hn A B X _ _ _ C F am hC hF => h0 (fun _ _ _ _ C => C.Both) (fun _ _ _ _ C hC p q r => ⟨fun i => hC.1 i, fun j => hC.2.1 j, fun i j => hC.2.2.1 i j, fun i k => hC.2.2.2.1 i k, fun j k => hC.2.2.2.2 j k⟩)
    (fun n A B X _ _ _ C hC hn hE F hF => up n A B X C hn hC hE F hF) (fun _ A B X C hC => ⟨hC, fun w => Both.mv hC w⟩) n hn A B X C F am hC hF⟩

/-- both sides bent, the hubs in `r n` hyperplanes `t0 v0 + t1 v1 = 0` that separate `A` from `B` -/
def Rat (r : ℕ → ℕ) : Class := fun n _ _ _ C => C.Both ∧ ∃ t0 t1 : Fin (r n) → ℝ, (∀ k, ∃ i, lf2 (t0 i) (t1 i) (C.x k) = 0) ∧ (∀ i j, 0 < lf2 (t0 i) (t1 i) (C.a j)) ∧ ∀ i j, lf2 (t0 i) (t1 i) (C.b j) < 0

/-- **THEOREM 25 of P1099** -/
theorem theorem25 : Theorem25 := by
  classical
  intro r hr ε ε0
  obtain ⟨f, hf, up⟩ := planes_up hr
  obtain ⟨n0, h0⟩ := gen hf ε0
  refine ⟨n0, fun n hn A B X _ _ _ C ρ F am hC hρ hF => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨m0, -⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  refine h0 (Rat r) (fun _ _ _ _ C ⟨hC, t0, t1, p1, p2, p3⟩ p q s => ⟨⟨fun i => hC.1 i, fun j => hC.2.1 j, fun i j => hC.2.2.1 i j, fun i k => hC.2.2.2.1 i k, fun j k => hC.2.2.2.2 j k⟩, t0, t1, fun k => p1 k, fun i j => p2 i j, fun i j => p3 i j⟩)
    (fun n A B X _ _ _ C ⟨_, t0, t1, p1, p2, p3⟩ hn hE F hF => up n A B X C ⟨fun i => frm (WithLp.toLp 2 ![t0 i, t1 i, 0, 0, 0] : E5), ?_⟩ hn hE F hF)
    (fun _ A B X C ⟨hC, t0, t1, p1, p2, p3⟩ => ⟨hC, fun w => ⟨Both.mv hC w, t0, t1, ?_⟩⟩) n hn A B X C F am ⟨hC, ?_⟩ hF
  · have e : ∀ i (v : E5), frm (WithLp.toLp 2 ![t0 i, t1 i, 0, 0, 0] : E5) v = lf2 (t0 i) (t1 i) v := fun i v => by
      show Shapes.Loeb.dot _ _ = _
      simp [Shapes.Loeb.dot, Fin.sum_univ_five, lf2]
    exact ⟨fun k => by obtain ⟨i, hi⟩ := p1 k; exact ⟨i, by rw [e]; exact hi⟩, fun i j => by rw [e]; exact p2 i j, fun i j => by rw [e]; exact p3 i j⟩
  · have e : ∀ (z : E5) (s t u v : ℝ), lf2 u v (z + bump s t) = lf2 u v z := fun z s t u v => by simp [lf2, bump_ap]
    simp only [Vec.mv, e]; exact ⟨p1, p2, p3⟩
  · let rep : Fin (r n) → X := fun i => if h : ∃ k, ρ k = i then h.choose else m0.2.2
    refine ⟨fun i => C.x (rep i) 1, fun i => - C.x (rep i) 0, fun k => ⟨ρ k, ?_⟩, fun i j => ?_, fun i j => ?_⟩
    · have h : ∃ k', ρ k' = ρ k := ⟨k, rfl⟩
      have h' : ρ (rep (ρ k)) = ρ k := by simp only [rep, dif_pos h]; exact h.choose_spec
      have := hρ _ _ h'
      unfold lf2; linarith
    · have := hC.2.2.2.1 j (rep i); unfold lf2; rw [hC.1]; linarith
    · have := hC.2.2.2.2 j (rep i); unfold lf2; rw [hC.2.1]; linarith
end Shapes.Bend
#print axioms Shapes.Bend.theorem22
#print axioms Shapes.Bend.theorem25
#print axioms Shapes.Bend.theorem26
