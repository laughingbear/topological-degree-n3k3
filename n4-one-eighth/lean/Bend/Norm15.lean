import Bend.Rect15

/-!
# P1081, section 3: the preparation
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Sys
variable {Y : Sys}

/-- a function of `a` that has the size of a function of `b` has one size on a non-null part -/
lemma const_ab (v v' : Fin 4 → K) (c d : K) {E : Set (Pt Y.M)} (mE : MeasurableSet E) (h0 : Y.mM E ≠ 0)
    (h : ∀ m ∈ E, s (Y.vA v (Y.pA m) + c) = s (Y.vB v' (Y.pB m) + d) ∧ Y.vA v (Y.pA m) + c ≠ 0) : ∃ k : K, Y.mM (E ∩ {m | s (Y.vA v (Y.pA m) + c) = s k}) ≠ 0 := by
  obtain ⟨q, hq⟩ := Y.quA (Y.iA v)
  have h1 := Y.cls_ba mE (fun b => {a | s (Y.vA v a + c) = s (Y.vB v' b + d)}) fun m hm b hb => by
    have eb : Y.vB v' (Y.pB m) = Y.vB v' b := eqv.ev hb (Y.iB v')
    show s (Y.vA v (Y.pA m) + c) = s (Y.vB v' b + d)
    rw [← eb]; exact (h m hm).1
  obtain ⟨E1, hE1, -, E10, h2⟩ := trim mE h0 h1
  obtain ⟨l, hl⟩ := exists_nonnull E10 (fun l => {m | s (Y.vA v (Y.pA m) + c) = s (q l + c)}) fun m hm => by
    obtain ⟨e, nz⟩ := h m (hE1 hm)
    obtain ⟨l, hl⟩ := hq.shell (-c) (t := s (Y.vB v' (Y.pB m) + d)) (fun ht => nz (s_top.mp (e.trans ht))) (by simp only [sub_neg_eq_add]; exact h2 m hm)
    rw [sub_neg_eq_add] at hl
    exact Set.mem_iUnion.mpr ⟨l, e.trans hl.symm⟩
  exact ⟨_, fun hz => hl (nulls hz fun m hm => ⟨hE1 hm.1, hm.2⟩)⟩

/-- on a non-null part `v(s)` is finite after a constant is moved from the `a` to the `b` -/
lemma shift (v : Fin 4 → K) {E : Set (Pt Y.M)} (mE : MeasurableSet E) (h0 : Y.mM E ≠ 0) (h : ∀ m ∈ E, s (1 : K) ≤ s (Y.vS v m)) :
    ∃ E' ⊆ E, MeasurableSet E' ∧ Y.mM E' ≠ 0 ∧ ∃ α : K, ∀ m ∈ E', s (1 : K) ≤ s (Y.vA v (Y.pA m) - α) ∧ s (1 : K) ≤ s (Y.vB v (Y.pB m) + α) := by
  obtain ⟨q, hq⟩ := Y.quA (Y.iA v)
  have h1 := Y.cls_ba mE (fun b => {a | s (1 : K) ≤ s (Y.vA v a + Y.vB v b)}) fun m hm b hb => by
    have eb : Y.vB v (Y.pB m) = Y.vB v b := eqv.ev hb (Y.iB v)
    show s (1 : K) ≤ s (Y.vA v (Y.pA m) + Y.vB v b)
    rw [← eb]; exact h m hm
  obtain ⟨E1, hE1, m1, E10, h2⟩ := trim mE h0 h1
  have m2 : ∀ l, MeasurableSet {m | s (1 : K) ≤ s (Y.vB v (Y.pB m) + q l)} := fun l => Y.mpB (meas_sle (Int.const _) ((Y.iB v).add (Int.const _)))
  obtain ⟨l, hl⟩ := exists_nonnull E10 (fun l => {m | s (1 : K) ≤ s (Y.vB v (Y.pB m) + q l)}) fun m hm => by
    obtain ⟨l, hl⟩ := hq.cball (-Y.vB v (Y.pB m)) (s (1 : K)) (by simp only [sub_neg_eq_add]; exact h2 m hm)
    rw [sub_neg_eq_add, add_comm] at hl
    exact Set.mem_iUnion.mpr ⟨l, hl⟩
  refine ⟨_, Set.inter_subset_left.trans hE1, m1.inter (m2 l), hl, q l, fun m hm => ⟨?_, hm.2⟩⟩
  have := s_sub (h m (hE1 hm.1)) hm.2
  rwa [show Y.vS v m - (Y.vB v (Y.pB m) + q l) = Y.vA v (Y.pA m) - q l by unfold vS; ring] at this

/-- **section 3** -/
theorem exists_PD {u0 w0 : Fin 4 → K} (hw : ∀ x, Y.vX w0 x ≠ 0) (inj : Y.Inj (Y.rt u0 w0)) (h0 : Y.mM Set.univ ≠ 0) : ∃ u w p G, Y.PD u w p G := by
  obtain ⟨c, D, D0, E, -, mE, E0, hE⟩ := gamma hw inj MeasurableSet.univ h0
  set u := D • w0 with hu
  set w := u0 - c • w0 with hw'
  have ux : ∀ x, Y.vX u x ≠ 0 := fun x => by rw [hu, vX_smul]; exact mul_ne_zero D0 (hw x)
  have ry : ∀ x, Y.rt w u x = (Y.rt u0 w0 x - c) / D := fun x => by
    have := hw x; unfold rt; rw [hu, hw', vX_smul, vX_sub]; field_simp
  have y1 : ∀ m ∈ E, s (Y.rt w u (Y.pX m)) = s (1 : K) := fun m hm => by
    rw [ry, s_div, (hE m hm).1, ← s_div, div_self D0]
  have cl : ∀ m ∈ E, Y.mX {x' | s (1 : K) < s (Y.rt w u x' - Y.rt w u (Y.pX m))} = 0 := fun m hm => nulls (hE m hm).2 fun x hx => by
    have hx : s (1 : K) < s (Y.rt w u x - Y.rt w u (Y.pX m)) := hx
    rw [ry, ry, ← sub_div, sub_sub_sub_cancel_right] at hx
    have := (s_mul_lt D0).mpr hx
    rwa [one_mul, div_mul_cancel₀ _ D0] at this
  -- sizes at the crossing point
  obtain ⟨E1, hE1, m1, E10, h1⟩ := trim (P := fun m => Y.vS u m ≠ 0 ∧ s (Y.vS w m / Y.vS u m) = s (1 : K)) mE E0 (by
    filter_upwards [Y.near w u (τ := fun _ => 1) (Int.const _)] with m h hm
    obtain ⟨h1, h2⟩ := h (ux _)
    exact ⟨h1, (h2.sizes one_ne_zero).2 (y1 m hm)⟩)
  have eqs : ∀ m ∈ E1, s (Y.vS w m) = s (Y.vS u m) := fun m hm => by
    have := s_mul (Y.vS w m / Y.vS u m) (Y.vS u m)
    rwa [div_mul_cancel₀ _ (h1 m hm).1, (h1 m hm).2, ← s_mul, one_mul] at this
  have w0' : ∀ m ∈ E1, Y.vS w m ≠ 0 := fun m hm e => (h1 m hm).1 (s_top.mp (by rw [← eqs m hm, e]; exact s_top.mpr rfl))
  have sm : ∀ m ∈ E1, Y.mX {x | ap (Y.rt w u x) (Y.rt w u (Y.pX m))} = 0 := fun m hm => nulls (cl m (hE1 hm)) fun x hx => by
    have hx : s (Y.rt w u (Y.pX m)) < s (Y.rt w u x - Y.rt w u (Y.pX m)) := hx
    rwa [y1 m (hE1 hm)] at hx
  -- one size
  obtain ⟨k, hk⟩ : ∃ k : K, Y.mM (E1 ∩ {m | s (Y.vS u m) = s k}) ≠ 0 := by
    obtain ⟨c1, d1, k1, hu1⟩ := Y.lemC u
    obtain ⟨c2, d2, k2, hw1⟩ := Y.lemC w
    obtain ⟨E2, hE2, m2, E20, h2⟩ := trim (P := fun m => ((∃ l, ap (Y.vS u m) (Y.vA u (Y.pA m) + c1 l)) ∨ (∃ l, ap (Y.vS u m) (Y.vB u (Y.pB m) + d1 l)) ∨ ∃ l, s (Y.vS u m) = s (k1 l)) ∧
      ((∃ l, ap (Y.vS w m) (Y.vA w (Y.pA m) + c2 l)) ∨ (∃ l, ap (Y.vS w m) (Y.vB w (Y.pB m) + d2 l)) ∨ ∃ l, s (Y.vS w m) = s (k2 l))) m1 E10 (by
      filter_upwards [hu1, hw1] with m a b hm using ⟨a (h1 m hm).1, b (w0' m hm)⟩)
    have nA : ∀ l l', ∀ᵐ m ∂Y.mM, m ∈ E1 → ¬ (ap (Y.vS u m) (Y.vA u (Y.pA m) + c1 l) ∧ ap (Y.vS w m) (Y.vA w (Y.pA m) + c2 l')) := fun l l' => by
      filter_upwards [Y.na_ap w u m1 (fun m _ => ux _) sm (τ := fun a => (Y.vA w a + c2 l') / (Y.vA u a + c1 l)) (((Y.iA w).add (Int.const _)).div ((Y.iA u).add (Int.const _)))] with m h hm h'
      exact h hm (h'.2.div h'.1)
    have nB : ∀ l l', ∀ᵐ m ∂Y.mM, m ∈ E1 → ¬ (ap (Y.vS u m) (Y.vB u (Y.pB m) + d1 l) ∧ ap (Y.vS w m) (Y.vB w (Y.pB m) + d2 l')) := fun l l' => by
      filter_upwards [Y.nb_ap w u m1 (fun m _ => ux _) sm (τ := fun a => (Y.vB w a + d2 l') / (Y.vB u a + d1 l)) (((Y.iB w).add (Int.const _)).div ((Y.iB u).add (Int.const _)))] with m h hm h'
      exact h hm (h'.2.div h'.1)
    obtain ⟨E3, hE3, m3, E30, h3⟩ := trim (P := fun m => (∀ l l', ¬ (ap (Y.vS u m) (Y.vA u (Y.pA m) + c1 l) ∧ ap (Y.vS w m) (Y.vA w (Y.pA m) + c2 l'))) ∧
      ∀ l l', ¬ (ap (Y.vS u m) (Y.vB u (Y.pB m) + d1 l) ∧ ap (Y.vS w m) (Y.vB w (Y.pB m) + d2 l'))) m2 E20 (by
      filter_upwards [ae_all_iff.mpr fun l => ae_all_iff.mpr (nA l), ae_all_iff.mpr fun l => ae_all_iff.mpr (nB l)] with m a b hm
      exact ⟨fun l l' => a l l' (hE2 hm), fun l l' => b l l' (hE2 hm)⟩)
    have mab : ∀ v l, MeasurableSet {m | ap (Y.vS v m) (Y.vA v (Y.pA m) + l)} := fun v l => meas_ap (Y.iS v) (((Y.iA v).comp Y.a).add (Int.const _))
    have mba : ∀ v l, MeasurableSet {m | ap (Y.vS v m) (Y.vB v (Y.pB m) + l)} := fun v l => meas_ap (Y.iS v) (((Y.iB v).comp Y.b).add (Int.const _))
    let F : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) → Set (Pt Y.M) := fun i => match i with
      | Sum.inl (Sum.inl l) => {m | s (Y.vS u m) = s (k1 l)}
      | Sum.inl (Sum.inr l) => {m | s (Y.vS w m) = s (k2 l)}
      | Sum.inr (Sum.inl l) => {m | ap (Y.vS u m) (Y.vA u (Y.pA m) + c1 l.1)} ∩ {m | ap (Y.vS w m) (Y.vB w (Y.pB m) + d2 l.2)}
      | Sum.inr (Sum.inr l) => {m | ap (Y.vS w m) (Y.vA w (Y.pA m) + c2 l.1)} ∩ {m | ap (Y.vS u m) (Y.vB u (Y.pB m) + d1 l.2)}
    obtain ⟨i, hi⟩ := exists_nonnull E30 F fun m hm => by
      obtain ⟨g1, g2⟩ := h2 m (hE3 hm); obtain ⟨n1, n2⟩ := h3 m hm
      rcases g1 with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩
      · rcases g2 with ⟨l', hl'⟩ | ⟨l', hl'⟩ | ⟨l', hl'⟩
        · exact absurd ⟨hl, hl'⟩ (n1 l l')
        · exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl (l, l')), hl, hl'⟩
        · exact Set.mem_iUnion.mpr ⟨Sum.inl (Sum.inr l'), hl'⟩
      · rcases g2 with ⟨l', hl'⟩ | ⟨l', hl'⟩ | ⟨l', hl'⟩
        · exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (l', l)), hl', hl⟩
        · exact absurd ⟨hl, hl'⟩ (n2 l l')
        · exact Set.mem_iUnion.mpr ⟨Sum.inl (Sum.inr l'), hl'⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inl (Sum.inl l), hl⟩
    have E31 : E3 ⊆ E1 := hE3.trans hE2
    rcases i with (l | l) | l | l
    · exact ⟨k1 l, fun hz => hi (nulls hz fun m hm => ⟨E31 hm.1, hm.2⟩)⟩
    · exact ⟨k2 l, fun hz => hi (nulls hz fun m hm => ⟨E31 hm.1, (eqs m (E31 hm.1)).symm.trans hm.2⟩)⟩
    · obtain ⟨k, hk⟩ := const_ab u w (c1 l.1) (d2 l.2) (m3.inter ((mab u _).inter (mba w _))) hi fun m hm => by
        have a1 : ap (Y.vS u m) (Y.vA u (Y.pA m) + c1 l.1) := hm.2.1
        have a2 : ap (Y.vS w m) (Y.vB w (Y.pB m) + d2 l.2) := hm.2.2
        exact ⟨by rw [← a1.size, ← a2.size, eqs m (E31 hm.1)], a1.ne⟩
      refine ⟨k, fun hz => hk (nulls hz fun m hm => ⟨E31 hm.1.1, ?_⟩)⟩
      have a1 : ap (Y.vS u m) (Y.vA u (Y.pA m) + c1 l.1) := hm.1.2.1
      exact a1.size.trans hm.2
    · obtain ⟨k, hk⟩ := const_ab w u (c2 l.1) (d1 l.2) (m3.inter ((mab w _).inter (mba u _))) hi fun m hm => by
        have a1 : ap (Y.vS w m) (Y.vA w (Y.pA m) + c2 l.1) := hm.2.1
        have a2 : ap (Y.vS u m) (Y.vB u (Y.pB m) + d1 l.2) := hm.2.2
        exact ⟨by rw [← a1.size, ← a2.size, eqs m (E31 hm.1)], a1.ne⟩
      refine ⟨k, fun hz => hk (nulls hz fun m hm => ⟨E31 hm.1.1, ?_⟩)⟩
      have a1 : ap (Y.vS w m) (Y.vA w (Y.pA m) + c2 l.1) := hm.1.2.1
      exact (eqs m (E31 hm.1.1)).symm.trans (a1.size.trans hm.2)
  set E2 := E1 ∩ {m | s (Y.vS u m) = s k} with hE2
  have m2 : MeasurableSet E2 := m1.inter (meas_seq (Y.iS u) (Int.const _))
  have k0 : k ≠ 0 := by
    obtain ⟨m, hm⟩ := nonempty_of_measure_ne_zero hk
    intro e
    have h3 : s (Y.vS u m) = s k := hm.2
    rw [e, s_top.mpr rfl] at h3; exact (h1 m hm.1).1 (s_top.mp h3)
  have sc : ∀ x, s x = s k → s (k⁻¹ * x) = s (1 : K) := fun x h => by rw [s_mul, h, ← s_mul, inv_mul_cancel₀ k0]
  have uS : ∀ m ∈ E2, s (Y.vS (k⁻¹ • u) m) = s (1 : K) := fun m hm => by rw [vS_smul]; exact sc _ hm.2
  have wS : ∀ m ∈ E2, s (Y.vS (k⁻¹ • w) m) = s (1 : K) := fun m hm => by rw [vS_smul]; exact sc _ ((eqs m hm.1).trans hm.2)
  obtain ⟨E3, hE3, m3, E30, fu⟩ := shift (k⁻¹ • u) m2 hk fun m hm => (uS m hm).ge
  obtain ⟨E4, hE4, m4, E40, fw⟩ := shift (k⁻¹ • w) m3 E30 fun m hm => (wS m (hE3 hm)).ge
  have rs : ∀ x, Y.rt (k⁻¹ • w) (k⁻¹ • u) x = Y.rt w u x := fun x => by unfold rt; rw [vX_smul, vX_smul]; exact mul_div_mul_left _ _ (inv_ne_zero k0)
  obtain ⟨p, hp⟩ := third (Y := Y) (k⁻¹ • w) (k⁻¹ • u)
  have E4E : ∀ m ∈ E4, m ∈ E := fun m hm => hE1 (hE3 (hE4 hm)).1
  refine ⟨_, _, p, E4, m4, E40, fun m _ => by rw [vX_smul]; exact mul_ne_zero (inv_ne_zero k0) (ux _), fun m hm => by rw [rs]; exact (y1 m (E4E m hm)).ge, fun m hm => uS m (hE3 (hE4 hm)),
    fu.imp fun α h m hm => h m (hE4 hm), fw, fun c => ?_, hp⟩
  by_contra hc
  obtain ⟨m0, hm0, h3⟩ := nonempty_of_measure_ne_zero hc
  refine hc (nulls (Y.pull_x0 (cl m0 (E4E m0 hm0))) fun m ⟨hm, h4⟩ => ?_)
  have := s_sub' h4 h3
  rw [sub_sub_sub_cancel_right, rs, rs] at this
  exact this

/-- **Theorem 15 in the limit** -/
theorem thm15 {u0 w0 : Fin 4 → K} (hw : ∀ x, Y.vX w0 x ≠ 0) (inj : Y.Inj (Y.rt u0 w0)) (hLP : Y.LP) (hLP' : Y.swap.LP) : Y.mM Set.univ = 0 := by
  by_contra h0
  obtain ⟨u, w, p, G, H⟩ := exists_PD hw inj h0
  exact H.false hLP hLP'
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.thm15
