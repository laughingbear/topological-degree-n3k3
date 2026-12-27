import Bend.Hub15

/-!
# P1081, Lemma L (two strips) and section 6 (`u` becomes constant)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

lemma s1_mul {x y : K} (h : s x = s (1 : K)) (h' : s y = s (1 : K)) : s (x * y) = s (1 : K) := by rw [s_mul, h, h', ← s_mul, mul_one]
lemma s1_ne {x : K} (h : s x = s (1 : K)) : x ≠ 0 := fun e => by rw [e, s_top.mpr rfl] at h; exact one_ne_zero (s_top.mp h.symm)
lemma s1_inv {x : K} (h : s x = s (1 : K)) : s x⁻¹ = s (1 : K) := by have := Sys.s_inv h; rwa [inv_one] at this
lemma s_mul_one {x y : K} (h : s y = s (1 : K)) : s (x * y) = s x := by rw [s_mul, h, ← s_mul, mul_one]
lemma s_div_one {x y : K} (h : s y = s (1 : K)) : s (x / y) = s x := by rw [div_eq_mul_inv, s_mul_one (s1_inv h)]
lemma s1_fin {x y : K} (h : s (1 : K) ≤ s x) (h' : s (1 : K) ≤ s y) : s (1 : K) ≤ s (x * y) := h.trans (s_mul_fin h')

/-- two strips, none inside the other: the two lines differ by at least the two widths -/
lemma cmp {P : ℕ → Type} [∀ n, Fintype (P n)] [∀ n, Nonempty (P n)] {y z : Pt P → K} {t t' : K × K × K} (h1 : ¬ ∀ x, s (1 : K) ≤ s (y x) → x ∈ St y z t → x ∈ St y z t') (h2 : ¬ ∀ x, s (1 : K) ≤ s (y x) → x ∈ St y z t' → x ∈ St y z t) :
    ∃ E r1 r2 : K, E ≠ 0 ∧ t.1 - t'.1 = E * r1 ∧ t.2.1 - t'.2.1 = E * r2 ∧ s (1 : K) ≤ s r1 ∧ s (1 : K) ≤ s r2 ∧ (s r1 = s (1 : K) ∨ s r2 = s (1 : K)) ∧ s E ≤ s t.2.2 ∧ s E ≤ s t'.2.2 ∧
      t.2.2 ≠ 0 ∧ t'.2.2 ≠ 0 := by
  have nz : ∀ t t' : K × K × K, (¬ ∀ x, s (1 : K) ≤ s (y x) → x ∈ St y z t → x ∈ St y z t') → t.2.2 ≠ 0 := fun t t' h e => h fun x _ hx => by
    have hx : s t.2.2 < s (z x - t.1 - t.2.1 * y x) := hx
    rw [e, s_top.mpr rfl] at hx; exact absurd hx not_top_lt
  have d0 := nz t t' h1; have d0' := nz t' t h2
  have key : ¬ (s t.2.2 < s (t.1 - t'.1) ∧ s t.2.2 < s (t.2.1 - t'.2.1) ∨ s t'.2.2 < s (t.1 - t'.1) ∧ s t'.2.2 < s (t.2.1 - t'.2.1)) := fun h => by
    rcases le_total (s t'.2.2) (s t.2.2) with hD | hD
    · have : s t'.2.2 < s (t.1 - t'.1) ∧ s t'.2.2 < s (t.2.1 - t'.2.1) := h.elim (fun h => ⟨hD.trans_lt h.1, hD.trans_lt h.2⟩) id
      exact h1 fun x fx hx => HubS.nest1 hD this.2 this.1 fx hx
    · have : s t.2.2 < s (t.1 - t'.1) ∧ s t.2.2 < s (t.2.1 - t'.2.1) := h.elim id fun h => ⟨hD.trans_lt h.1, hD.trans_lt h.2⟩
      exact h2 fun x fx hx => HubS.nest1 hD (by rw [s_swap]; exact this.2) (by rw [s_swap]; exact this.1) fx hx
  have main : ∀ a b : K, (s (t.1 - t'.1) = s a ∧ s (t.2.1 - t'.2.1) = s b ∨ s (t.1 - t'.1) = s b ∧ s (t.2.1 - t'.2.1) = s a) → s a ≤ s b → a ≠ 0 ∧ s a ≤ s t.2.2 ∧ s a ≤ s t'.2.2 ∧ s (1 : K) ≤ s (b / a) := fun a b h hab => by
    have k1 : s a ≤ s t.2.2 := by
      by_contra hc
      have hc := not_le.mp hc
      exact key (Or.inl (h.elim (fun h => by rw [h.1, h.2]; exact ⟨hc, hc.trans_le hab⟩) fun h => by rw [h.1, h.2]; exact ⟨hc.trans_le hab, hc⟩))
    have k2 : s a ≤ s t'.2.2 := by
      by_contra hc
      have hc := not_le.mp hc
      exact key (Or.inr (h.elim (fun h => by rw [h.1, h.2]; exact ⟨hc, hc.trans_le hab⟩) fun h => by rw [h.1, h.2]; exact ⟨hc.trans_le hab, hc⟩))
    have a0 : a ≠ 0 := fun e => d0 (s_top.mp (top_le_iff.mp (by rw [e, s_top.mpr rfl] at k1; exact k1)))
    refine ⟨a0, k1, k2, ?_⟩
    rw [← s_mul_le a0, one_mul, div_mul_cancel₀ _ a0]; exact hab
  rcases le_total (s (t.1 - t'.1)) (s (t.2.1 - t'.2.1)) with h | h
  · obtain ⟨a0, k1, k2, k3⟩ := main _ _ (Or.inl ⟨rfl, rfl⟩) h
    exact ⟨t.1 - t'.1, 1, (t.2.1 - t'.2.1) / (t.1 - t'.1), a0, by rw [mul_one], by field_simp, le_rfl, k3, Or.inl rfl, k1, k2, d0, d0'⟩
  · obtain ⟨a0, k1, k2, k3⟩ := main _ _ (Or.inr ⟨rfl, rfl⟩) h
    exact ⟨t.2.1 - t'.2.1, (t.1 - t'.1) / (t.2.1 - t'.2.1), 1, a0, by field_simp, by rw [mul_one], k3, le_rfl, Or.inr rfl, k1, k2, d0, d0'⟩

namespace Sys
variable {Y : Sys} {u w p : Fin 4 → K} {G : Set (Pt Y.M)}

lemma vX_comb (a b : K) (u w : Fin 4 → K) (x) : Y.vX (a • u + b • w) x = a * Y.vX u x + b * Y.vX w x := by simp only [vX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
lemma vA_comb (a b : K) (u w : Fin 4 → K) (x) : Y.vA (a • u + b • w) x = a * Y.vA u x + b * Y.vA w x := by simp only [vA, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
lemma vB_comb (a b : K) (u w : Fin 4 → K) (x) : Y.vB (a • u + b • w) x = a * Y.vB u x + b * Y.vB w x := by simp only [vB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring

/-- the form of a strip -/
noncomputable def fo (u w p : Fin 4 → K) (t : K × K × K) : Fin 4 → K := p - t.1 • u - t.2.1 • w
lemma vA_fo (t) (a) : Y.vA (fo u w p t) a = Y.vA p a - t.1 * Y.vA u a - t.2.1 * Y.vA w a := by unfold fo; rw [vA_sub, vA_sub]
lemma vB_fo (t) (a) : Y.vB (fo u w p t) a = Y.vB p a - t.1 * Y.vB u a - t.2.1 * Y.vB w a := by unfold fo; rw [vB_sub, vB_sub]

/-- a hub in a strip, seen at the crossing point -/
lemma PD.stS (H : Y.PD u w p G) (t : K × K × K) (D0 : t.2.2 ≠ 0) : ∀ᵐ m ∂Y.mM, m ∈ G → (Y.pX m ∈ St (Y.rt w u) (Y.rt p u) t ↔ s t.2.2 < s (Y.vS (fo u w p t) m)) := by
  filter_upwards [Y.near (fo u w p t) u (τ := fun _ => t.2.2) (Int.const _)] with m h hm
  obtain ⟨-, h⟩ := h (H.ux m hm)
  have e : s (Y.vS (fo u w p t) m / Y.vS u m) = s (Y.vS (fo u w p t) m) := s_div_one (H.uS m hm)
  rw [← e, ← (h.sizes D0).1]
  show s t.2.2 < s (Y.rt p u (Y.pX m) - t.1 - t.2.1 * Y.rt w u (Y.pX m)) ↔ _
  rw [← rt_lin p u w _ _ (H.ux m hm)]; rfl

lemma pull_a0 {T : Set (Pt Y.A)} (h : Y.mA T = 0) : Y.mM (Y.pA ⁻¹' T) = 0 := nonpos_iff_eq_zero.mp ((pull_le Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM T).trans h.le)

/-- the `a` that see something of a set on which `v(s)` is small lie in countably many classes -/
lemma sees (v : Fin 4 → K) (D : K) {N : Set (Pt Y.M)} (mN : MeasurableSet N) (h : ∀ᵐ m ∂Y.mM, m ∈ N → s D < s (Y.vS v m)) :
    ∃ q : ℕ → K, ∀ᵐ m ∂Y.mM, Y.ka (Y.pA m) N ≠ 0 → ∃ l, s D < s (Y.vA v (Y.pA m) + q l) := by
  obtain ⟨q, hq⟩ := Y.quB (Y.iB v)
  refine ⟨q, ?_⟩
  have mD : MeasurableSet {m | s D < s (Y.vS v m)} := meas_slt (Int.const _) (Y.iS v)
  have h1 : Y.mM (N \ {m | s D < s (Y.vS v m)}) = 0 := null_ae h fun m hm h => hm.2 (h hm.1)
  have h2 := ((fib Y.Z Y.a Y.b Y.cA Y.cB Y.ab Y.cM).null (mN.diff mD)).mp h1
  have h3 : ∀ᵐ m ∂Y.mM, Y.ka (Y.pA m) (N \ {m | s D < s (Y.vS v m)}) = 0 := pull_a0 (Y := Y) (T := {a | ¬ Y.ka a (N \ {m | s D < s (Y.vS v m)}) = 0}) h2
  filter_upwards [h3] with m hm h0
  have h4 : Y.mB {b | s D < s (Y.vB v b - -Y.vA v (Y.pA m))} ≠ 0 := fun hz => h0 (by
    have h5 := (fib_le Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM (Y.pA m) {b | s D < s (Y.vB v b - -Y.vA v (Y.pA m))}).trans hz.le
    have h6 := fib_supp Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM (Y.pA m)
    refine measure_mono_null (fun m' hm' => ?_) (measure_union_null (measure_union_null hm (nonpos_iff_eq_zero.mp h5)) (ae_iff.mp h6))
    by_cases c1 : s D < s (Y.vS v m')
    · by_cases c2 : ∀ᶠ n in (U : Filter ℕ), Y.a n (m' n) = Y.pA m n
      · refine Or.inl (Or.inr ?_)
        have e : Y.vA v (Y.pA m') = Y.vA v (Y.pA m) := eqv.ev c2 (Y.iA v)
        show s D < s (Y.vB v (Y.pB m') - -Y.vA v (Y.pA m))
        rw [← e, sub_neg_eq_add, add_comm]; exact c1
      · exact Or.inr c2
    · exact Or.inl (Or.inl ⟨hm', c1⟩))
  obtain ⟨l, hl⟩ := hq.ball _ _ h4
  exact ⟨l, by rwa [sub_neg_eq_add, add_comm] at hl⟩

lemma two_lines {E r1 r2 c1 c2 d1 d2 D1 D2 P U W q q' : K} (E0 : E ≠ 0) (h1 : c1 - c2 = E * r1) (h2 : d1 - d2 = E * r2) (e1 : s E ≤ s D1) (e2 : s E ≤ s D2)
    (k1 : s D1 < s (P - c1 * U - d1 * W + q)) (k2 : s D2 < s (P - c2 * U - d2 * W + q')) : s (1 : K) < s (r1 * U + r2 * W - (q - q') / E) := by
  have := s_sub' (e2.trans_lt k2) (e1.trans_lt k1)
  rw [show P - c2 * U - d2 * W + q' - (P - c1 * U - d1 * W + q) = (c1 - c2) * U + (d1 - d2) * W - (q - q') by ring, h1, h2] at this
  rw [← s_mul_lt E0, one_mul]
  rwa [show (r1 * U + r2 * W - (q - q') / E) * E = E * r1 * U + E * r2 * W - (q - q') by field_simp]

/-- **Lemma L** -/
theorem PD.cross (H : Y.PD u w p G) {t t' : K × K × K} (mN : MeasurableSet (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t)) (mN' : MeasurableSet (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t'))
    (h1 : Y.mM (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t) ≠ 0) (h2 : Y.mM (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t') ≠ 0)
    (dis : Disjoint (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t')) {Q : Set (Pt Y.M)}
    (hQ : ∀ m ∈ Q, (Y.ka (Y.pA m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t) ≠ 0 ∧ Y.ka (Y.pA m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t') ≠ 0) ∧
      Y.kb (Y.pB m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t) ≠ 0 ∧ Y.kb (Y.pB m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t') ≠ 0) (Q0 : Y.mM Q ≠ 0) :
    ∃ E r1 r2 al be : K, E ≠ 0 ∧ t.1 - t'.1 = E * r1 ∧ t.2.1 - t'.2.1 = E * r2 ∧ s (1 : K) ≤ s r1 ∧ s (1 : K) ≤ s r2 ∧ (s r1 = s (1 : K) ∨ s r2 = s (1 : K)) ∧ s E ≤ s t.2.2 ∧ s E ≤ s t'.2.2 ∧
      Y.mM (Q ∩ {m | s (1 : K) < s (r1 * Y.vA u (Y.pA m) + r2 * Y.vA w (Y.pA m) - al) ∧ s (1 : K) < s (r1 * Y.vB u (Y.pB m) + r2 * Y.vB w (Y.pB m) - be)}) ≠ 0 := by
  obtain ⟨E, r1, r2, E0, k1, k2, f1, f2, one, w1, w2, d0, d0'⟩ := cmp (y := Y.rt w u) (z := Y.rt p u) (t := t) (t' := t')
    (fun h => h1 (by
      have : G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun m hm => Set.disjoint_left.mp dis hm ⟨hm.1, h _ (H.yx m hm.1) hm.2⟩
      rw [this, measure_empty]))
    (fun h => h2 (by
      have : G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t' = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun m hm => Set.disjoint_left.mp dis ⟨hm.1, h _ (H.yx m hm.1) hm.2⟩ hm
      rw [this, measure_empty]))
  have a1 : ∀ᵐ m ∂Y.mM, m ∈ G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t → s t.2.2 < s (Y.vS (fo u w p t) m) := by
    filter_upwards [H.stS t d0] with m hm h using (hm h.1).mp h.2
  have a2 : ∀ᵐ m ∂Y.mM, m ∈ G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t' → s t'.2.2 < s (Y.vS (fo u w p t') m) := by
    filter_upwards [H.stS t' d0'] with m hm h using (hm h.1).mp h.2
  obtain ⟨q1, g1⟩ := sees (Y := Y) (fo u w p t) t.2.2 mN a1
  obtain ⟨q2, g2⟩ := sees (Y := Y) (fo u w p t') t'.2.2 mN' a2
  obtain ⟨q3, g3⟩ := sees (Y := Y.swap) (fo u w p t) t.2.2 mN (show ∀ᵐ m ∂Y.mM, m ∈ G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t → s t.2.2 < s (Y.swap.vS (fo u w p t) m) from a1.mono fun m hm h => (hm h).trans_eq (congrArg s (Y.swap_vS _ m)).symm)
  obtain ⟨q4, g4⟩ := sees (Y := Y.swap) (fo u w p t') t'.2.2 mN' (show ∀ᵐ m ∂Y.mM, m ∈ G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t' → s t'.2.2 < s (Y.swap.vS (fo u w p t') m) from a2.mono fun m hm h => (hm h).trans_eq (congrArg s (Y.swap_vS _ m)).symm)
  have g3 : ∀ᵐ m ∂Y.mM, Y.kb (Y.pB m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t) ≠ 0 → ∃ l, s t.2.2 < s (Y.vB (fo u w p t) (Y.pB m) + q3 l) := g3
  have g4 : ∀ᵐ m ∂Y.mM, Y.kb (Y.pB m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t') ≠ 0 → ∃ l, s t'.2.2 < s (Y.vB (fo u w p t') (Y.pB m) + q4 l) := g4
  have all := g1.and (g2.and (g3.and g4))
  let Q' := Q ∩ {m | (Y.ka (Y.pA m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t) ≠ 0 → ∃ l, s t.2.2 < s (Y.vA (fo u w p t) (Y.pA m) + q1 l)) ∧
    (Y.ka (Y.pA m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t') ≠ 0 → ∃ l, s t'.2.2 < s (Y.vA (fo u w p t') (Y.pA m) + q2 l)) ∧
    (Y.kb (Y.pB m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t) ≠ 0 → ∃ l, s t.2.2 < s (Y.vB (fo u w p t) (Y.pB m) + q3 l)) ∧
    (Y.kb (Y.pB m) (G ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) t') ≠ 0 → ∃ l, s t'.2.2 < s (Y.vB (fo u w p t') (Y.pB m) + q4 l))}
  have Q'0 : Y.mM Q' ≠ 0 := fun hz => Q0 (nulls (measure_union_null hz (ae_iff.mp all)) fun m hm => or_iff_not_imp_right.mpr fun h => ⟨hm, not_not.mp h⟩)
  obtain ⟨i, hi⟩ := exists_nonnull Q'0 (fun i : (ℕ × ℕ) × ℕ × ℕ => {m | s (1 : K) < s (r1 * Y.vA u (Y.pA m) + r2 * Y.vA w (Y.pA m) - (q1 i.1.1 - q2 i.1.2) / E) ∧
      s (1 : K) < s (r1 * Y.vB u (Y.pB m) + r2 * Y.vB w (Y.pB m) - (q3 i.2.1 - q4 i.2.2) / E)}) fun m hm => by
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hQ m hm.1
    obtain ⟨l1, c1⟩ := hm.2.1 b1; obtain ⟨l2, c2⟩ := hm.2.2.1 b2; obtain ⟨l3, c3⟩ := hm.2.2.2.1 b3; obtain ⟨l4, c4⟩ := hm.2.2.2.2 b4
    rw [vA_fo] at c1 c2; rw [vB_fo] at c3 c4
    exact Set.mem_iUnion.mpr ⟨((l1, l2), l3, l4), two_lines E0 k1 k2 w1 w2 c1 c2, two_lines E0 k1 k2 w1 w2 c3 c4⟩
  exact ⟨E, r1, r2, _, _, E0, k1, k2, f1, f2, one, w1, w2, fun hz => hi (nulls hz fun m hm => ⟨hm.1.1, hm.2⟩)⟩

/-- **other coordinates** on a smaller set -/
theorem PD.change (H : Y.PD u w p G) {r1 r2 e1 e2 : K} (f1 : s (1 : K) ≤ s r1) (f2 : s (1 : K) ≤ s r2) (f3 : s (1 : K) ≤ s e1) (f4 : s (1 : K) ≤ s e2) (det : s (r1 * e2 - r2 * e1) = s (1 : K))
    {G1 : Set (Pt Y.M)} (h1 : G1 ⊆ G) (m1 : MeasurableSet G1) (h0 : Y.mM G1 ≠ 0) (hS : ∀ m ∈ G1, s (Y.vS (r1 • u + r2 • w) m) = s (1 : K)) :
    ∃ G2 ⊆ G1, Y.PD (r1 • u + r2 • w) (e1 • u + e2 • w) p G2 := by
  set g := r1 • u + r2 • w with hg
  obtain ⟨G2, h2, m2, G20, hG2⟩ := trim (P := fun m => s (Y.rt g u (Y.pX m)) = s (1 : K)) m1 h0 (by
    filter_upwards [Y.near g u (τ := fun _ => 1) (Int.const _)] with m h hm
    refine (h (H.ux m (h1 hm))).2.size one_ne_zero ?_
    rw [s_div_one (H.uS m (h1 hm)), hS m hm])
  have H2 := H.mono (h2.trans h1) m2 G20
  have rg : ∀ m ∈ G2, Y.rt g u (Y.pX m) = r1 + r2 * Y.rt w u (Y.pX m) := fun m hm => by
    have := H2.ux m hm; unfold rt; rw [hg, vX_comb]; field_simp
  have ng : ∀ m ∈ G2, Y.vX g (Y.pX m) ≠ 0 := fun m hm h => s1_ne (hG2 m hm) (by unfold rt; rw [h, zero_div])
  have ry : ∀ m ∈ G2, Y.rt (e1 • u + e2 • w) g (Y.pX m) = (e1 + e2 * Y.rt w u (Y.pX m)) / (r1 + r2 * Y.rt w u (Y.pX m)) := fun m hm => by
    rw [← rg m hm]
    have a := H2.ux m hm; have b := ng m hm
    unfold rt; rw [vX_comb]; field_simp
  have dn : ∀ m ∈ G2, s (r1 + r2 * Y.rt w u (Y.pX m)) = s (1 : K) := fun m hm => by rw [← rg m hm]; exact hG2 m hm
  have d2 : ∀ i j, D2 (e1 • u + e2 • w) g i j = (r1 * e2 - r2 * e1) * D2 (Y := Y) w u i j := fun i j => by unfold D2; rw [hg, vX_comb, vX_comb, vX_comb, vX_comb]; ring
  have dn0 := s1_ne det
  obtain ⟨α, hα⟩ := H2.fu; obtain ⟨β, hβ⟩ := H2.fw
  have fA : ∀ e1 e2 : K, s (1 : K) ≤ s e1 → s (1 : K) ≤ s e2 → ∃ γ : K, ∀ m ∈ G2, s (1 : K) ≤ s (Y.vA (e1 • u + e2 • w) (Y.pA m) - γ) ∧ s (1 : K) ≤ s (Y.vB (e1 • u + e2 • w) (Y.pB m) + γ) := fun e1 e2 f3 f4 =>
    ⟨e1 * α + e2 * β, fun m hm => by
      rw [vA_comb, vB_comb, show e1 * Y.vA u (Y.pA m) + e2 * Y.vA w (Y.pA m) - (e1 * α + e2 * β) = e1 * (Y.vA u (Y.pA m) - α) + e2 * (Y.vA w (Y.pA m) - β) by ring,
        show e1 * Y.vB u (Y.pB m) + e2 * Y.vB w (Y.pB m) + (e1 * α + e2 * β) = e1 * (Y.vB u (Y.pB m) + α) + e2 * (Y.vB w (Y.pB m) + β) by ring]
      exact ⟨s_add (s1_fin f3 (hα m hm).1) (s1_fin f4 (hβ m hm).1), s_add (s1_fin f3 (hα m hm).2) (s1_fin f4 (hβ m hm).2)⟩⟩
  refine ⟨G2, h2, ⟨m2, G20, ng, fun m hm => ?_, fun m hm => hS m (h2 hm), fA _ _ f1 f2, fA _ _ f3 f4, fun c => ?_, fun i j k n1 n2 n3 => ?_⟩⟩
  · rw [ry m hm, s_div_one (dn m hm)]; exact s_add f3 (s1_fin f4 (H2.yx m hm))
  · by_contra hc
    obtain ⟨m0, hm0, hm0'⟩ := nonempty_of_measure_ne_zero hc
    refine hc (nulls (H2.clump (Y.rt w u (Y.pX m0))) fun m ⟨hm, hm'⟩ => ⟨hm, ?_⟩)
    have h3 := s_sub' hm' hm0'
    rw [sub_sub_sub_cancel_right, ry m hm, ry m0 hm0] at h3
    set y := Y.rt w u (Y.pX m)
    set y0 := Y.rt w u (Y.pX m0)
    have a : r1 + r2 * y ≠ 0 := s1_ne (dn m hm); have b : r1 + r2 * y0 ≠ 0 := s1_ne (dn m0 hm0)
    rw [show (e1 + e2 * y) / (r1 + r2 * y) - (e1 + e2 * y0) / (r1 + r2 * y0) = (y - y0) * (r1 * e2 - r2 * e1) / ((r1 + r2 * y) * (r1 + r2 * y0)) by rw [div_sub_div _ _ a b]; congr 1; ring,
      s_div_one (s1_mul (dn m hm) (dn m0 hm0)), s_mul_one det] at h3
    exact h3
  · rw [d2] at n1 n2 n3
    have := H2.gen i j k (right_ne_zero_of_mul n1) (right_ne_zero_of_mul n2) (right_ne_zero_of_mul n3)
    have e : D3 (e1 • u + e2 • w) g p (Y.pX i) (Y.pX j) (Y.pX k) = (r1 * e2 - r2 * e1) * D3 (Y := Y) w u p (Y.pX i) (Y.pX j) (Y.pX k) := by unfold D3; rw [d2, d2, d2]; ring
    rw [e]; exact mul_ne_zero dn0 this

/-- **section 6**: `u` may be taken constant on the `a` and on the `b` -/
theorem PD.one (hLP : Y.LP) (H : Y.PD u w p G) : ∃ (u' w' : Fin 4 → K) (G' : Set (Pt Y.M)) (al be : K), Y.PD u' w' p G' ∧ al + be = 1 ∧
    ∀ m ∈ G', s (1 : K) < s (Y.vA u' (Y.pA m) - al) ∧ s (1 : K) < s (Y.vB u' (Y.pB m) - be) := by
  classical
  obtain ⟨G', _, H', _, t, V, hL, hV, hV2⟩ := H.strips hLP
  set N := fun i => G' ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) (t i) with hN
  have g0 : 0 < Y.mM.real G' := ENNReal.toReal_pos H'.G0 (measure_ne_top _ _)
  obtain ⟨i, J, ν0, -, dJ, pJ, rest, typ, -⟩ := run (Y := Y) H'.mG H'.G0 (N := N) (fun i => Set.inter_subset_left) hL hV hV2 (fun i => Y.mM.real (N i)) (C0 := Y.mM.real G') (ξ := 1 / 10) (by norm_num) (by norm_num)
    (fun i => le_rfl) (fun J dJ _ => by
      rw [← measureReal_biUnion_finset (fun a ha b hb hab => dJ a ha b hb hab) fun j _ => hL.meas j]
      exact measureReal_mono (Set.iUnion₂_subset fun j _ => Set.inter_subset_left)) (by linarith)
  have big : 9 / 10 * Y.mM.real (N i) ≤ ∑ j ∈ J, Y.mM.real (N j) := by
    rw [← measureReal_biUnion_finset (fun a ha b hb hab => dJ a ha b hb hab) fun j _ => hL.meas j]
    have := measureReal_mono (μ := Y.mM) (Set.subset_sdiff_union (N i) (⋃ j ∈ J, N j))
    have := this.trans (measureReal_union_le _ _)
    linarith
  obtain ⟨j, hj⟩ : J.Nonempty := by
    by_contra hc; rw [not_nonempty_iff_eq_empty.mp hc, sum_empty] at big; linarith
  obtain ⟨k, hk, hjk⟩ : ∃ k ∈ J, k ≠ j := by
    by_contra hc; push Not at hc
    have : J = {j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, hc⟩
    rw [this, sum_singleton] at big; have := (pJ j hj).2.1; linarith
  have nn : ∀ j ∈ J, Y.mM (N j) ≠ 0 := fun j hj h => by have := (pJ j hj).1; rw [Measure.real, h] at this; exact lt_irrefl _ this
  obtain ⟨E, r1, r2, al, be, E0, -, -, f1, f2, one, -, -, Q0⟩ := H'.cross (t := t j) (t' := t k) (hL.meas j) (hL.meas k) (nn j hj) (nn k hk) (dJ j hj k hk hjk.symm)
    (Q := {m | m ∈ N i ∧ (Y.ka (Y.pA m) (N j) ≠ 0 ∧ Y.ka (Y.pA m) (N k) ≠ 0) ∧ Y.kb (Y.pB m) (N j) ≠ 0 ∧ Y.kb (Y.pB m) (N k) ≠ 0}) (fun m hm => hm.2) (typ j hj k hk)
  set g := r1 • u + r2 • w with hg
  -- a measurable set of members
  let G1 := G' ∩ ({m | s (1 : K) < s (Y.vA g (Y.pA m) - al)} ∩ {m | s (1 : K) < s (Y.vB g (Y.pB m) - be)})
  have mG1 : MeasurableSet G1 := H'.mG.inter ((Y.mpA (meas_slt (Int.const _) ((Y.iA g).sub (Int.const _)))).inter (Y.mpB (meas_slt (Int.const _) ((Y.iB g).sub (Int.const _)))))
  have G10 : Y.mM G1 ≠ 0 := fun hz => Q0 (nulls hz fun m hm => ⟨hm.1.1.1, by show s (1 : K) < s (Y.vA g (Y.pA m) - al); rw [hg, vA_comb]; exact hm.2.1, by show s (1 : K) < s (Y.vB g (Y.pB m) - be); rw [hg, vB_comb]; exact hm.2.2⟩)
  have H1 := H'.mono Set.inter_subset_left mG1 G10
  have sS : ∀ m ∈ G1, s (1 : K) < s (Y.vS g m - (al + be)) := fun m hm => by
    have h1 : s (1 : K) < s (Y.vA g (Y.pA m) - al) := hm.2.1
    have h2 : s (1 : K) < s (Y.vB g (Y.pB m) - be) := hm.2.2
    have := s_add' h1 h2
    rwa [show Y.vA g (Y.pA m) - al + (Y.vB g (Y.pB m) - be) = Y.vS g m - (al + be) by unfold vS; ring] at this
  obtain ⟨m0, hm0⟩ := nonempty_of_measure_ne_zero G10
  have fab : s (1 : K) ≤ s (al + be) := by
    have h0 : Y.vS g m0 = r1 * Y.vS u m0 + r2 * Y.vS w m0 := by unfold vS; rw [hg, vA_comb, vB_comb]; ring
    obtain ⟨β, hβ⟩ := H1.fw
    have h1 : s (1 : K) ≤ s (Y.vS w m0) := by
      have := s_add (hβ m0 hm0).1 (hβ m0 hm0).2
      rwa [show Y.vA w (Y.pA m0) - β + (Y.vB w (Y.pB m0) + β) = Y.vS w m0 by unfold vS; ring] at this
    have h2 : s (1 : K) ≤ s (Y.vS g m0) := by rw [h0]; exact s_add (s1_fin f1 (H1.uS m0 hm0).ge) (s1_fin f2 h1)
    have := s_sub h2 (sS m0 hm0).le; rwa [sub_sub_cancel] at this
  set la := al + be with hla
  have sla : s la = s (1 : K) := by
    by_contra hc
    have hc : s (1 : K) < s la := lt_of_le_of_ne fab (Ne.symm hc)
    -- then `g/u` is infinitesimal at the hubs
    have sm : ∀ᵐ m ∂Y.mM, m ∈ G1 → s (1 : K) < s (r1 + r2 * Y.rt w u (Y.pX m)) := by
      filter_upwards [Y.near g u (τ := fun _ => 1) (Int.const _)] with m h hm
      have h1 := s_add' (sS m hm) hc
      rw [sub_add_cancel, ← s_div_one (x := Y.vS g m) (H1.uS m hm)] at h1
      have h2 := (h (H1.ux m hm)).2.small h1
      have := H1.ux m hm
      rwa [show Y.vX g (Y.pX m) / Y.vX u (Y.pX m) = r1 + r2 * Y.rt w u (Y.pX m) by rw [hg, vX_comb]; unfold rt; field_simp] at h2
    obtain ⟨G2, h2, m2, G20, hG2⟩ := trim mG1 G10 sm
    have r2' : s r2 = s (1 : K) := by
      by_contra hr
      have hr : s (1 : K) < s r2 := lt_of_le_of_ne f2 (Ne.symm hr)
      obtain ⟨m, hm⟩ := nonempty_of_measure_ne_zero G20
      have := s_sub' (hG2 m hm) (hr.trans_le (s_mul_fin (H1.yx m (h2 hm))))
      rw [add_sub_cancel_right] at this
      rcases one with h | h
      · exact this.ne' h
      · exact hr.ne' h
    refine G20 (nulls (H1.clump (-r1 / r2)) fun m hm => ⟨h2 hm, ?_⟩)
    have h3 := hG2 m hm
    have := s1_ne r2'
    rwa [show r1 + r2 * Y.rt w u (Y.pX m) = (Y.rt w u (Y.pX m) - -r1 / r2) * r2 by field_simp; ring, s_mul_one r2'] at h3
  have la0 := s1_ne sla
  have sg : ∀ m ∈ G1, s (Y.vS g m) = s (1 : K) := fun m hm => by
    have h1 := sS m hm; rw [← sla] at h1; exact (ap.size (x := Y.vS g m) (y := la) h1).trans sla
  have eg : ∀ e1 e2 : K, (la⁻¹ * r1) • u + (la⁻¹ * r2) • w = la⁻¹ • g := fun _ _ => by rw [hg, smul_add, smul_smul, smul_smul]
  have fin : ∀ x, s (1 : K) ≤ s x → s (1 : K) ≤ s (la⁻¹ * x) := fun x h => s1_fin (s1_inv sla).ge h
  have fin' : ∀ x, s x = s (1 : K) → s (la⁻¹ * x) = s (1 : K) := fun x h => s1_mul (s1_inv sla) h
  obtain ⟨e1, e2, h3, h4, det⟩ : ∃ e1 e2 : K, s (1 : K) ≤ s e1 ∧ s (1 : K) ≤ s e2 ∧ s (la⁻¹ * r1 * e2 - la⁻¹ * r2 * e1) = s (1 : K) := by
    have z : s (1 : K) ≤ s (0 : K) := by rw [s_top.mpr rfl]; exact le_top
    rcases one with h | h
    · exact ⟨0, 1, z, le_rfl, by rw [mul_one, mul_zero, sub_zero]; exact fin' _ h⟩
    · exact ⟨1, 0, le_rfl, z, by rw [mul_one, mul_zero, zero_sub, s_neg]; exact fin' _ h⟩
  obtain ⟨G2, h2, H2⟩ := H'.change (G1 := G1) (fin _ f1) (fin _ f2) h3 h4 det Set.inter_subset_left mG1 G10 fun m hm => by rw [eg e1 e2, vS_smul]; exact fin' _ (sg m hm)
  rw [eg e1 e2] at H2
  refine ⟨_, _, G2, la⁻¹ * al, la⁻¹ * be, H2, by rw [← mul_add, ← hla, inv_mul_cancel₀ la0], fun m hm => ⟨?_, ?_⟩⟩
  · rw [vA_smul, ← mul_sub, mul_comm, s_mul_one (s1_inv sla)]; exact (h2 hm).2.1
  · rw [vB_smul, ← mul_sub, mul_comm, s_mul_one (s1_inv sla)]; exact (h2 hm).2.2
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.PD.one
