import Bend.EriPull
/-! # The pulling lemma -/
open Finset Module Filter Topology
namespace Shapes.Eri
variable {X : Finset V5}

lemma Pol.five (hX : Pol X) : 5 ≤ X.card := by
  have h := finrank_span_finset_le_card (R := ℝ) X
  rw [Set.finrank, hX.full, finrank_top] at h
  simpa using h

/-- the pulled corner -/
noncomputable def pl (X : Finset V5) (r : V5 → ℕ) (s : ℝ) (u : V5) : V5 := u - s ^ (r u + 1) • ∑ x ∈ X, x

lemma pl_li (hX : Pol X) (r : V5 → ℕ) {v x y : V5} (hv : v ∈ X) (hx : x ∈ X) (hy : y ∈ X) (h1 : v ≠ x) (h2 : v ≠ y) (h3 : x ≠ y) :
    ∀ᶠ s : ℝ in 𝓝 0, LinearIndependent ℝ ![pl X r s v, pl X r s x, pl X r s y] := by
  have hc : ∀ u, Continuous fun s : ℝ => pl X r s u := fun u => by unfold pl; fun_prop
  have hc' : Continuous fun s : ℝ => (![pl X r s v, pl X r s x, pl X r s y] : Fin 3 → V5) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [hc v, hc x, hc y]
  have ho : IsOpen {f : Fin 3 → V5 | LinearIndependent ℝ f} := isOpen_setOf_linearIndependent
  refine hc'.continuousAt.preimage_mem_nhds (ho.mem_nhds ?_)
  simpa [pl] using hX.indep3 hv hx hy h1 h2 h3

lemma pl_face (hX : Pol X) (r : V5 → ℕ) (hr : Set.InjOn r X) {Q : Finset V5} (hQ : Fac X Q) {v x y : V5} (hv : v ∈ Q)
    (hm : ∀ u ∈ Q, r v ≤ r u) (he : Ed Q x y) (h1 : v ≠ x) (h2 : v ≠ y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ l : Fm, l (pl X r s v) = 0 ∧ l (pl X r s x) = 0 ∧ l (pl X r s y) = 0 ∧
      ∀ u ∈ X, u ≠ v → u ≠ x → u ≠ y → 0 < l (pl X r s u) := by
  classical
  have hQX := hQ.sub
  obtain ⟨f, f0, fq, fd⟩ := hQ
  obtain ⟨hx, hy, h3, g, gx, gy, gp⟩ := he
  obtain ⟨A, hA⟩ := li_form (hX.indep3 (hQX hv) (hQX hx) (hQX hy) h1 h2 h3) ![0, 1, 0]
  obtain ⟨B, hB⟩ := li_form (hX.indep3 (hQX hv) (hQX hx) (hQX hy) h1 h2 h3) ![0, 0, 1]
  have Av : A v = 0 := hA 0
  have Ax : A x = 1 := hA 1
  have Ay : A y = 0 := hA 2
  have Bv : B v = 0 := hB 0
  have Bx : B x = 0 := hB 1
  have By : B y = 1 := hB 2
  have gv := gp v hv h1 h2
  have fv := ((fq v).mp hv).2
  have fx := ((fq x).mp hx).2
  have fy := ((fq y).mp hy).2
  set w := ∑ x ∈ X, x with hw
  have F : 0 < f w := hX.sum_pos f0 (by
    rintro rfl
    have : Q = X := by ext v; simp [fq]
    rw [this, hX.full, finrank_top] at fd
    simp at fd)
  let C : ℝ → Fm := fun s => (s ^ (r v + 1) / g v) • g + s ^ (r x + 1) • A + s ^ (r y + 1) • B
  let l : ℝ → Fm := fun s => (1 - C s w) • f + f w • C s
  have hC : ∀ s z, C s z = s ^ (r v + 1) / g v * g z + s ^ (r x + 1) * A z + s ^ (r y + 1) * B z := fun s z => by simp [C]
  have hl : ∀ s u, l s (pl X r s u) = (1 - C s w) * f u + f w * (C s u - s ^ (r u + 1)) := fun s u => by
    simp only [l, pl, ← hw, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul]; ring
  have lt : ∀ u ∈ Q, u ≠ v → r v < r u := fun u hu hne =>
    lt_of_le_of_ne (hm u hu) fun h => hne (hr (hQX hu) (hQX hv) h.symm)
  have main : ∀ u ∈ X, u ≠ v → u ≠ x → u ≠ y → ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < l s (pl X r s u) := by
    intro u hu n1 n2 n3
    by_cases huQ : u ∈ Q
    · have gu := gp u huQ n2 n3
      have e1 : ∀ z ∈ Q, z ≠ v → ∀ s : ℝ, s ^ (r z + 1) = s ^ (r v + 1) * s ^ (r z - r v) := fun z hz hn s => by
        rw [← pow_add]; congr 1; have := lt z hz hn; omega
      have hc : Continuous fun s : ℝ => g u / g v + s ^ (r x - r v) * A u + s ^ (r y - r v) * B u - s ^ (r u - r v) := by fun_prop
      have h0 : ∀ z ∈ Q, z ≠ v → (0 : ℝ) ^ (r z - r v) = 0 := fun z hz hn => zero_pow (by have := lt z hz hn; omega)
      have ev := (hc.continuousAt (x := (0 : ℝ))).eventually_const_lt (u := 0) (by
        show 0 < g u / g v + (0 : ℝ) ^ (r x - r v) * A u + (0 : ℝ) ^ (r y - r v) * B u - (0 : ℝ) ^ (r u - r v)
        rw [h0 x hx h1.symm, h0 y hy h2.symm, h0 u huQ n1]
        have := div_pos gu gv; linarith)
      filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
      rw [hl, ((fq u).mp huQ).2, hC s u, e1 x hx h1.symm, e1 y hy h2.symm, e1 u huQ n1]
      have : (0 : ℝ) < s ^ (r v + 1) := pow_pos hs0 _
      have h := mul_pos F (mul_pos this hs)
      calc 0 < _ := h
        _ = _ := by field_simp; ring
    · have fu : 0 < f u := lt_of_le_of_ne (f0 u hu) fun h => huQ ((fq u).mpr ⟨hu, h.symm⟩)
      have hc : Continuous fun s : ℝ => l s (pl X r s u) := by simp only [hl, hC]; fun_prop
      refine (hc.continuousAt.eventually_const_lt ?_).filter_mono nhdsWithin_le_nhds
      simp [hl, hC, fu]
  have main' := (Finset.eventually_all X).mpr fun u hu => (show ∀ᶠ s : ℝ in 𝓝[>] 0, u ≠ v → u ≠ x → u ≠ y → 0 < l s (pl X r s u) by
    by_cases h : u ≠ v ∧ u ≠ x ∧ u ≠ y
    · filter_upwards [main u hu h.1 h.2.1 h.2.2] with s hs _ _ _ using hs
    · exact Eventually.of_forall fun s h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h)
  filter_upwards [main'] with s hs
  refine ⟨l s, ?_, ?_, ?_, hs⟩
  · rw [hl, hC s v, fv, Av, Bv, div_mul_cancel₀ _ gv.ne']; ring
  · rw [hl, hC s x, fx, gx, Ax, Bx]; ring
  · rw [hl, hC s y, fy, gy, Ay, By]; ring

/-- **The pulling lemma.**  For an order `r` of the corners there is a configuration in general position with the same
corners (named by `φ`), in which `{v, x, y}` is a face whenever `v` is the first corner of a facet `Q` and `xy` is an edge
of `Q` that does not contain `v`. -/
theorem pull (hX : Pol X) (r : V5 → ℕ) (hr : Set.InjOn r X) :
    ∃ φ : V5 → V5, Set.InjOn φ X ∧ Config (X.image φ) ∧ ∀ Q v x y, Fac X Q → v ∈ Q → (∀ u ∈ Q, r v ≤ r u) → Ed Q x y →
      v ≠ x → v ≠ y → IsFace (X.image φ) {φ v, φ x, φ y} := by
  classical
  let T := (X ×ˢ X ×ˢ X).filter fun t => ∃ Q, Fac X Q ∧ t.1 ∈ Q ∧ (∀ u ∈ Q, r t.1 ≤ r u) ∧ Ed Q t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2
  have e1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t ∈ T, LinearIndependent ℝ ![pl X r s t.1, pl X r s t.2.1, pl X r s t.2.2] ∧
      ∃ l : Fm, l (pl X r s t.1) = 0 ∧ l (pl X r s t.2.1) = 0 ∧ l (pl X r s t.2.2) = 0 ∧
      ∀ u ∈ X, u ≠ t.1 → u ≠ t.2.1 → u ≠ t.2.2 → 0 < l (pl X r s u) := by
    refine (Finset.eventually_all T).mpr fun t ht => ?_
    obtain ⟨_, Q, hQ, h1, h2, h3, h4, h5⟩ := mem_filter.mp ht
    exact ((pl_li hX r (hQ.sub h1) (hQ.sub h3.1) (hQ.sub h3.2.1) h4 h5 h3.2.2.1).filter_mono nhdsWithin_le_nhds).and
      (pl_face hX r hr hQ h1 h2 h3 h4 h5)
  obtain ⟨f, hf⟩ := hX.half
  have e2 : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ X, 0 < f (pl X r s x) := by
    refine (Finset.eventually_all X).mpr fun x hx => ?_
    have hc : Continuous fun s : ℝ => f (pl X r s x) := by
      simp only [pl, map_sub, map_smul, smul_eq_mul]; fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa [pl] using hf x hx)
  obtain ⟨s, h1, h2⟩ := (e1.and (e2.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨φ, a1, a2, a3⟩ := general_position hX.five (pl X r s) ⟨f, h2⟩ T (fun t ht => by
    obtain ⟨_, Q, hQ, b1, b2, b3, b4, b5⟩ := mem_filter.mp ht
    exact ⟨hQ.sub b1, hQ.sub b3.1, hQ.sub b3.2.1, b4, b5, b3.2.2.1, h1 t ht⟩)
  refine ⟨φ, a1, a2, fun Q v x y hQ b1 b2 b3 b4 b5 => a3 (v, x, y) ?_⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hQ.sub b1, mem_product.mpr ⟨hQ.sub b3.1, hQ.sub b3.2.1⟩⟩, Q, hQ, b1, b2, b3, b4, b5⟩
end Shapes.Eri
