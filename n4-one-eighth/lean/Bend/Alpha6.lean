import Bend.Alpha5

/-!
# P1080, section 5, step 1 and conclusion: hubs of type (alpha) carry only null many members
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Sys

/-- one distribution of the roles: `p(s) ≈ P(a)`, `q(s) ≈ Q(b)` -/
lemma alpha1 {Y : Sys} {p q : Fin 4 → K} {c d : K} {E : Set (Pt Y.M)} (mE : MeasurableSet E) (h0 : Y.mM E ≠ 0) (nzp : ∀ m ∈ E, Y.vX p (Y.pX m) ≠ 0) (nzq : ∀ m ∈ E, Y.vX q (Y.pX m) ≠ 0)
    (sm : ∀ m ∈ E, Y.mX {x | s (Y.rt p q x) = s (Y.rt p q (Y.pX m))} = 0) (P : ∀ m ∈ E, ap (Y.vS p m) (Y.vA p (Y.pA m) + c)) (Q : ∀ m ∈ E, ap (Y.vS q m) (Y.vB q (Y.pB m) + d)) : False := by
  obtain ⟨κ, hκ⟩ := Y.quA (g := fun a => Y.vA p a + c) ((Y.iA p).add (Int.const _))
  obtain ⟨σ, hσ⟩ := Y.quB (g := fun a => Y.vB q a + d) ((Y.iB q).add (Int.const _))
  have h1 : ∀ᵐ m ∂Y.mM, m ∈ E → ∀ i, s (Y.vA p (Y.pA m) + c) ≠ s (κ i) := by
    have := ae_all_iff.mpr fun i => Y.nb_b p q mE nzq sm (τ := fun b => κ i / (Y.vB q b + d)) ((Int.const _).div ((Y.iB q).add (Int.const _)))
    filter_upwards [this] with m hm h i hi
    have k0 : κ i ≠ 0 := fun e => (P m h).ne (s_top.mp (by rw [hi, e]; exact s_top.mpr rfl))
    exact hm i h (div_ne_zero k0 (Q m h).ne) (by rw [s_div, s_div, (P m h).size, (Q m h).size, hi])
  have h2 : ∀ᵐ m ∂Y.mM, m ∈ E → ∀ i, s (Y.vB q (Y.pB m) + d) ≠ s (σ i) := by
    have := ae_all_iff.mpr fun i => Y.nb_a p q mE nzq sm (τ := fun a => (Y.vA p a + c) / σ i) (((Y.iA p).add (Int.const _)).div (Int.const _))
    filter_upwards [this] with m hm h i hi
    have k0 : σ i ≠ 0 := fun e => (Q m h).ne (s_top.mp (by rw [hi, e]; exact s_top.mpr rfl))
    exact hm i h (div_ne_zero (P m h).ne k0) (by rw [s_div, s_div, (P m h).size, (Q m h).size, hi])
  let E' : Set (Pt Y.M) := {m | m ∈ E ∧ (∀ i, s (Y.vA p (Y.pA m) + c) ≠ s (κ i)) ∧ ∀ i, s (Y.vB q (Y.pB m) + d) ≠ s (σ i)}
  have mE' : MeasurableSet E' := by
    refine mE.inter (MeasurableSet.inter (s₁ := {m | ∀ i, s (Y.vA p (Y.pA m) + c) ≠ s (κ i)}) (s₂ := {m | ∀ i, s (Y.vB q (Y.pB m) + d) ≠ s (σ i)}) ?_ ?_)
    · simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => (meas_seq (((Y.iA p).comp Y.a).add (Int.const _)) (Int.const _)).compl
    · simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => (meas_seq (((Y.iB q).comp Y.b).add (Int.const _)) (Int.const _)).compl
  have h3 : Y.mM E' ≠ 0 := fun hz => h0 (by
    refine measure_mono_null (t := E' ∪ {m | ¬ ((m ∈ E → ∀ i, s (Y.vA p (Y.pA m) + c) ≠ s (κ i)) ∧ (m ∈ E → ∀ i, s (Y.vB q (Y.pB m) + d) ≠ s (σ i)))}) (fun m hm => ?_)
      (measure_union_null hz (ae_iff.mp (h1.and h2)))
    by_cases h : m ∈ E'
    · exact Or.inl h
    · exact Or.inr fun h4 => h ⟨hm, h4.1 hm, h4.2 hm⟩)
  obtain ⟨E2, sE, con⟩ := Y.choose_hubs mE' h3
  exact Al.false (Y := Y) (p := p) (q := q) (c := c) (d := d) (E := E2)
    { con := con, nzp := fun m hm => nzp m (sE hm).1, nzq := fun m hm => nzq m (sE hm).1, P := fun m hm => P m (sE hm).1, Q := fun m hm => Q m (sE hm).1, sm := fun m hm => sm m (sE hm).1
      smP := fun m hm => by
        by_contra hne
        obtain ⟨i, hi⟩ := hκ.shell 0 (t := s (Y.vA p (Y.pA m) + c)) (fun e => (P m (sE hm).1).ne (s_top.mp e)) (by simp only [sub_zero]; exact hne)
        rw [sub_zero] at hi; exact (sE hm).2.1 i hi.symm
      smQ := fun m hm => by
        by_contra hne
        obtain ⟨i, hi⟩ := hσ.shell 0 (t := s (Y.vB q (Y.pB m) + d)) (fun e => (Q m (sE hm).1).ne (s_top.mp e)) (by simp only [sub_zero]; exact hne)
        rw [sub_zero] at hi; exact (sE hm).2.2 i hi.symm }

/-- **type (alpha) carries only null many members** -/
theorem alpha (Y : Sys) (p q : Fin 4 → K) {E : Set (Pt Y.M)} (mE : MeasurableSet E) (nzp : ∀ m ∈ E, Y.vX p (Y.pX m) ≠ 0) (nzq : ∀ m ∈ E, Y.vX q (Y.pX m) ≠ 0)
    (sm : ∀ m ∈ E, Y.mX {x | s (Y.rt p q x) = s (Y.rt p q (Y.pX m))} = 0) : Y.mM E = 0 := by
  by_contra h0
  obtain ⟨f, g, k, hp⟩ := Y.lemC p
  obtain ⟨f', g', k', hq⟩ := Y.lemC q
  -- functions of `a` (of `b`) that give the size
  let Fa : ℕ ⊕ ℕ → Pt Y.A → K := fun i a => i.elim (fun l => Y.vA p a + f l) k
  let Fa' : ℕ ⊕ ℕ → Pt Y.A → K := fun i a => i.elim (fun l => Y.vA q a + f' l) k'
  let Fb : ℕ ⊕ ℕ → Pt Y.B → K := fun i a => i.elim (fun l => Y.vB p a + g l) k
  let Fb' : ℕ ⊕ ℕ → Pt Y.B → K := fun i a => i.elim (fun l => Y.vB q a + g' l) k'
  have i1 : ∀ i, Int (Fa i) := by rintro (l | l); exacts [(Y.iA p).add (Int.const _), Int.const _]
  have i2 : ∀ i, Int (Fa' i) := by rintro (l | l); exacts [(Y.iA q).add (Int.const _), Int.const _]
  have i3 : ∀ i, Int (Fb i) := by rintro (l | l); exacts [(Y.iB p).add (Int.const _), Int.const _]
  have i4 : ∀ i, Int (Fb' i) := by rintro (l | l); exacts [(Y.iB q).add (Int.const _), Int.const _]
  have na := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Y.nb_a p q mE nzq sm ((i1 i).div (i2 j))
  have nb := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Y.nb_b p q mE nzq sm ((i3 i).div (i4 j))
  let E1 : ℕ → ℕ → Set (Pt Y.M) := fun l l' => {m | m ∈ E ∧ ap (Y.vS p m) (Y.vA p (Y.pA m) + f l) ∧ ap (Y.vS q m) (Y.vB q (Y.pB m) + g' l')}
  let E2 : ℕ → ℕ → Set (Pt Y.M) := fun l l' => {m | m ∈ E ∧ ap (Y.vS p m) (Y.vB p (Y.pB m) + g l) ∧ ap (Y.vS q m) (Y.vA q (Y.pA m) + f' l')}
  have z1 : ∀ l l', Y.mM (E1 l l') = 0 := fun l l' => by
    by_contra h
    exact alpha1 (mE.inter ((meas_ap (Y.iS p) (((Y.iA p).comp Y.a).add (Int.const _))).inter (meas_ap (Y.iS q) (((Y.iB q).comp Y.b).add (Int.const _))))) h
      (fun m hm => nzp m hm.1) (fun m hm => nzq m hm.1) (fun m hm => sm m hm.1) (fun m hm => hm.2.1) fun m hm => hm.2.2
  have z2 : ∀ l l', Y.mM (E2 l l') = 0 := fun l l' => by
    by_contra h
    exact alpha1 (Y := Y.swap) (p := p) (q := q) (c := g l) (d := f' l') (E := E2 l l')
      (mE.inter ((meas_ap (Y.iS p) (((Y.iB p).comp Y.b).add (Int.const _))).inter (meas_ap (Y.iS q) (((Y.iA q).comp Y.a).add (Int.const _))))) h
      (fun m hm => nzp m hm.1) (fun m hm => nzq m hm.1) (fun m hm => sm m hm.1) (fun m hm => by rw [swap_vS]; exact hm.2.1) fun m hm => by rw [swap_vS]; exact hm.2.2
  have a1 : ∀ᵐ m ∂Y.mM, ∀ l l', m ∉ E1 l l' ∧ m ∉ E2 l l' := ae_all_iff.mpr fun l => ae_all_iff.mpr fun l' =>
    (measure_eq_zero_iff_ae_notMem.mp (z1 l l')).and (measure_eq_zero_iff_ae_notMem.mp (z2 l l'))
  have fin : ∀ᵐ m ∂Y.mM, m ∉ E := by
    filter_upwards [hp, hq, na, nb, a1, Y.sgn' p, Y.sgn' q] with m b1 b2 b3 b4 b5 b6 b7 hm
    have nzS : ∀ v, Y.vX v (Y.pX m) ≠ 0 → (0 < Y.vX v (Y.pX m) → 0 < Y.vS v m) ∧ (Y.vX v (Y.pX m) < 0 → Y.vS v m < 0) → Y.vS v m ≠ 0 := fun v v0 h7 => by
      rcases lt_or_gt_of_ne v0 with h8 | h8
      · exact (h7.2 h8).ne
      · exact (h7.1 h8).ne'
    have p0 := nzS p (nzp m hm) b6
    have q0 := nzS q (nzq m hm) b7
    have ka : ∀ i j, s (Y.vS p m) = s (Fa i (Y.pA m)) → s (Y.vS q m) = s (Fa' j (Y.pA m)) → False := fun i j h1 h2 => by
      have x0 : Fa i (Y.pA m) ≠ 0 := fun e => p0 (s_top.mp (by rw [h1, e]; exact s_top.mpr rfl))
      have y0 : Fa' j (Y.pA m) ≠ 0 := fun e => q0 (s_top.mp (by rw [h2, e]; exact s_top.mpr rfl))
      exact b3 i j hm (div_ne_zero x0 y0) (by rw [s_div, s_div, h1, h2])
    have kb : ∀ i j, s (Y.vS p m) = s (Fb i (Y.pB m)) → s (Y.vS q m) = s (Fb' j (Y.pB m)) → False := fun i j h1 h2 => by
      have x0 : Fb i (Y.pB m) ≠ 0 := fun e => p0 (s_top.mp (by rw [h1, e]; exact s_top.mpr rfl))
      have y0 : Fb' j (Y.pB m) ≠ 0 := fun e => q0 (s_top.mp (by rw [h2, e]; exact s_top.mpr rfl))
      exact b4 i j hm (div_ne_zero x0 y0) (by rw [s_div, s_div, h1, h2])
    rcases b1 p0 with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩ <;> rcases b2 q0 with ⟨l', hl'⟩ | ⟨l', hl'⟩ | ⟨l', hl'⟩
    · exact ka (Sum.inl l) (Sum.inl l') hl.size hl'.size
    · exact (b5 l l').1 ⟨hm, hl, hl'⟩
    · exact ka (Sum.inl l) (Sum.inr l') hl.size hl'
    · exact (b5 l l').2 ⟨hm, hl, hl'⟩
    · exact kb (Sum.inl l) (Sum.inl l') hl.size hl'.size
    · exact kb (Sum.inl l) (Sum.inr l') hl.size hl'
    · exact ka (Sum.inr l) (Sum.inl l') hl hl'.size
    · exact kb (Sum.inr l) (Sum.inl l') hl hl'.size
    · exact kb (Sum.inr l) (Sum.inr l') hl hl'
  exact h0 (measure_eq_zero_iff_ae_notMem.mpr fin)
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.alpha
