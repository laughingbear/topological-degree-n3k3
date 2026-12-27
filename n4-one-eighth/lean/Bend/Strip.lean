import Bend.Beta1
import Bend.Energy

/-!
# P1081, section 4: strips; Lemmas S1 and S2, for an abstract set of hubs
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-! ### finite numbers -/
lemma s_mul_big {e f : K} (h : s f ≤ s (1 : K)) : s (e * f) ≤ s e := by
  calc s (e * f) = s e + s f := s_mul _ _
    _ ≤ s e + s (1 : K) := by gcongr
    _ = s e := by rw [← s_mul, mul_one]
lemma s_mul_fin {e f : K} (h : s (1 : K) ≤ s f) : s e ≤ s (e * f) := by
  calc s e = s e + s (1 : K) := by rw [← s_mul, mul_one]
    _ ≤ s e + s f := by gcongr
    _ = s (e * f) := (s_mul _ _).symm

variable {P : ℕ → Type} [∀ n, Fintype (P n)] [∀ n, Nonempty (P n)]

/-- the strip with line `z = c + d y` and width `D` (`t = (c, d, D)`) -/
def St (y z : Pt P → K) (t : K × K × K) : Set (Pt P) := {x | s t.2.2 < s (z x - t.1 - t.2.1 * y x)}

lemma nulls {α : Type*} [MeasurableSpace α] {μ : Measure α} {t u : Set α} (ht : μ t = 0) (h : ∀ x ∈ u, x ∈ t) : μ u = 0 := measure_mono_null h ht

/-- twice the area of the triangle of three points -/
noncomputable def tau (y z : Pt P → K) (x1 x2 x3 : Pt P) : K := (z x3 - z x1) * (y x2 - y x1) - (z x2 - z x1) * (y x3 - y x1)

/-- what is used of the hubs -/
structure HubS (w : Wt P) (y z : Pt P → K) (H : Set (Pt P)) : Prop where
  iy : Int y
  iz : Int z
  mH : MeasurableSet H
  full : loeb w Hᶜ = 0
  finy : ∀ x ∈ H, s (1 : K) ≤ s (y x)
  clump : ∀ c : K, loeb w {x | s (1 : K) < s (y x - c)} = 0
  gen : ∀ x1 ∈ H, ∀ x2 ∈ H, ∀ x3 ∈ H, y x1 ≠ y x2 → y x1 ≠ y x3 → y x2 ≠ y x3 → tau y z x1 x2 x3 ≠ 0
  /-- no scattered sizes -/
  alpha : ∀ (c d : K) (T : Set (Pt P)), T ⊆ H → MeasurableSet T → loeb w T ≠ 0 → (∀ x ∈ T, z x - c - d * y x ≠ 0) →
    ∃ κ : K, κ ≠ 0 ∧ loeb w (T ∩ {x | s (z x - c - d * y x) = s κ}) ≠ 0
  /-- a line of positive mass -/
  line : ∀ (c d κ : K) (T : Set (Pt P)), κ ≠ 0 → T ⊆ H → MeasurableSet T → loeb w T ≠ 0 → (∀ x ∈ T, s κ ≤ s (z x - c - d * y x)) →
    ∃ c' d' : K, loeb w (T ∩ {x | s κ < s (z x - c - d * y x - κ * (c' + d' * y x))}) ≠ 0

namespace HubS
variable {w : Wt P} {y z : Pt P → K} {H : Set (Pt P)}

lemma mSt (h : HubS w y z H) (t) : MeasurableSet (St y z t) := meas_slt (Int.const _) ((h.iz.sub (Int.const _)).sub ((Int.const _).mul h.iy))

/-- two points that are not in one clump -/
lemma two (h : HubS w y z H) {T : Set (Pt P)} (h0 : loeb w T ≠ 0) : ∃ x1 ∈ T ∩ H, ∃ x2 ∈ T ∩ H, s (y x1 - y x2) ≤ s (1 : K) := by
  have h1 : loeb w (T ∩ H) ≠ 0 := fun hz => h0 (measure_mono_null (fun x hx => by
    by_cases h' : x ∈ H
    · exact Or.inl ⟨hx, h'⟩
    · exact Or.inr h') (measure_union_null hz h.full))
  obtain ⟨x1, hx1⟩ := nonempty_of_measure_ne_zero h1
  by_contra hc
  push Not at hc
  exact h1 (measure_mono_null (fun x hx => by have := hc x1 hx1 x hx; rwa [s_swap] at this) (h.clump (y x1)))

/-- the comparison of two strips -/
lemma nest0 {t t' : K × K × K} (hD : s t'.2.2 ≤ s t.2.2) {x1 x2 : Pt P} (h1 : x1 ∈ St y z t ∩ St y z t') (h2 : x2 ∈ St y z t ∩ St y z t') (h12 : s (y x1 - y x2) ≤ s (1 : K))
    (f1 : s (1 : K) ≤ s (y x1)) : s t'.2.2 < s (t.2.1 - t'.2.1) ∧ s t'.2.2 < s (t.1 - t'.1) := by
  have q : ∀ x, x ∈ St y z t ∩ St y z t' → s t'.2.2 < s ((t.1 - t'.1) + (t.2.1 - t'.2.1) * y x) := fun x hx => by
    have a1 : s t.2.2 < s (z x - t.1 - t.2.1 * y x) := hx.1
    have a2 : s t'.2.2 < s (z x - t'.1 - t'.2.1 * y x) := hx.2
    have := s_sub' a2 (hD.trans_lt a1)
    rwa [show z x - t'.1 - t'.2.1 * y x - (z x - t.1 - t.2.1 * y x) = (t.1 - t'.1) + (t.2.1 - t'.2.1) * y x by ring] at this
  have q1 := q x1 h1; have q2 := q x2 h2
  have e : s t'.2.2 < s (t.2.1 - t'.2.1) := by
    have := s_sub' q1 q2
    rw [show (t.1 - t'.1) + (t.2.1 - t'.2.1) * y x1 - ((t.1 - t'.1) + (t.2.1 - t'.2.1) * y x2) = (t.2.1 - t'.2.1) * (y x1 - y x2) by ring] at this
    exact this.trans_le (s_mul_big h12)
  refine ⟨e, ?_⟩
  have := s_sub' q1 (e.trans_le (s_mul_fin f1))
  rwa [add_sub_cancel_right] at this

lemma nest1 {t t' : K × K × K} (hD : s t'.2.2 ≤ s t.2.2) (h1 : s t'.2.2 < s (t.2.1 - t'.2.1)) (h2 : s t'.2.2 < s (t.1 - t'.1)) {x : Pt P} (fx : s (1 : K) ≤ s (y x)) (hx : x ∈ St y z t) : x ∈ St y z t' := by
  have a1 : s t.2.2 < s (z x - t.1 - t.2.1 * y x) := hx
  show s t'.2.2 < s (z x - t'.1 - t'.2.1 * y x)
  rw [show z x - t'.1 - t'.2.1 * y x = (z x - t.1 - t.2.1 * y x) + (t.1 - t'.1) + (t.2.1 - t'.2.1) * y x by ring]
  exact s_add' (s_add' (hD.trans_lt a1) h2) (h1.trans_le (s_mul_fin fx))

/-- **Lemma S1** -/
lemma nest (h : HubS w y z H) {t t' : K × K × K} (hD : s t'.2.2 ≤ s t.2.2) (h0 : loeb w (St y z t ∩ St y z t') ≠ 0) : St y z t ∩ H ⊆ St y z t' := by
  obtain ⟨x1, h1, x2, h2, h12⟩ := h.two h0
  obtain ⟨e1, e2⟩ := nest0 hD h1.1 h2.1 h12 (h.finy x1 h1.2)
  exact fun x hx => nest1 hD e1 e2 (h.finy x hx.2) hx.1

lemma lam (h : HubS w y z H) (t t' : K × K × K) : St y z t ∩ H ⊆ St y z t' ∨ St y z t' ∩ H ⊆ St y z t ∨ loeb w (St y z t ∩ St y z t') = 0 := by
  by_cases h0 : loeb w (St y z t ∩ St y z t') = 0
  · exact Or.inr (Or.inr h0)
  rcases le_total (s t'.2.2) (s t.2.2) with hD | hD
  · exact Or.inl (h.nest hD h0)
  · exact Or.inr (Or.inl (h.nest hD (by rwa [Set.inter_comm])))

/-- a linear function of `y` that is infinitesimal at two different places is zero -/
lemma lin0 {κ c d : K} (κ0 : κ ≠ 0) {y1 y2 : K} (h12 : s (y1 - y2) ≤ s (1 : K)) (f1 : s (1 : K) ≤ s y1) (h1 : s κ < s (κ * (c + d * y1))) (h2 : s κ < s (κ * (c + d * y2))) {y3 : K} (f3 : s (1 : K) ≤ s y3) :
    s κ < s (κ * (c + d * y3)) := by
  have e : s κ < s (κ * d) := by
    have := s_sub' h1 h2
    rw [show κ * (c + d * y1) - κ * (c + d * y2) = κ * d * (y1 - y2) by ring] at this
    exact this.trans_le (s_mul_big h12)
  have e2 : s κ < s (κ * c) := by
    have := s_sub' h1 (e.trans_le (s_mul_fin f1))
    rwa [show κ * (c + d * y1) - κ * d * y1 = κ * c by ring] at this
  rw [show κ * (c + d * y3) = κ * c + κ * d * y3 by ring]
  exact s_add' e2 (e.trans_le (s_mul_fin f3))

lemma tau_eq (y z : Pt P → K) (x1 x2 x3 : Pt P) (h : y x2 - y x1 ≠ 0) :
    tau y z x1 x2 x3 = (z x3 - (z x1 - (z x2 - z x1) / (y x2 - y x1) * y x1) - (z x2 - z x1) / (y x2 - y x1) * y x3) * (y x2 - y x1) := by
  unfold tau; field_simp; ring

/-- **the line through two hubs**: if two strips that meet `E0` always meet, one strip holds almost all of `E0`, and there the third hub has one size -/
lemma pair (h : HubS w y z H) {E0 : Set (Pt P)} (mE : MeasurableSet E0) (hE : E0 ⊆ H) (h0 : loeb w E0 ≠ 0)
    (hc : ∀ t t', loeb w (St y z t ∩ E0) ≠ 0 → loeb w (St y z t' ∩ E0) ≠ 0 → loeb w (St y z t ∩ St y z t') ≠ 0) {x1 x2 : Pt P} (h1 : x1 ∈ E0) (h2 : x2 ∈ E0) (h12 : s (y x1 - y x2) ≤ s (1 : K)) :
    ∃ t : K × K × K, t.2.2 ≠ 0 ∧ loeb w (E0 \ St y z t) = 0 ∧ loeb w (E0 \ {x | s (tau y z x1 x2 x) = s t.2.2}) = 0 := by
  have n12 : y x1 ≠ y x2 := fun e => by rw [e, sub_self, s_top.mpr rfl, top_le_iff, s_top] at h12; exact one_ne_zero h12
  have b0 : y x2 - y x1 ≠ 0 := sub_ne_zero.mpr n12.symm
  set d := (z x2 - z x1) / (y x2 - y x1) with hd
  set c := z x1 - d * y x1 with hc'
  have sb : s (y x2 - y x1) = s (1 : K) := by
    rw [s_swap]; exact le_antisymm h12 (s_sub (h.finy x1 (hE h1)) (h.finy x2 (hE h2)))
  have te : ∀ x, tau y z x1 x2 x = (z x - c - d * y x) * (y x2 - y x1) := fun x => tau_eq y z x1 x2 x b0
  have ts : ∀ x, s (tau y z x1 x2 x) = s (z x - c - d * y x) := fun x => by rw [te, s_mul, sb, ← s_mul, mul_one]
  have mδ : ∀ κ : K, MeasurableSet {x | s (z x - c - d * y x) = s κ} := fun κ => meas_seq ((h.iz.sub (Int.const _)).sub ((Int.const _).mul h.iy)) (Int.const _)
  -- one strip in every non-null part
  have key : ∀ T ⊆ E0, MeasurableSet T → loeb w T ≠ 0 → ∃ κ c' d' : K, κ ≠ 0 ∧ loeb w (T ∩ {x | s (z x - c - d * y x) = s κ} ∩ St y z (c + κ * c', d + κ * d', κ)) ≠ 0 := fun T hT mT T0 => by
    let T1 := T \ ({x | s (1 : K) < s (y x - y x1)} ∪ {x | s (1 : K) < s (y x - y x2)})
    have m1 : MeasurableSet T1 := mT.diff ((meas_slt (Int.const _) (h.iy.sub (Int.const _))).union (meas_slt (Int.const _) (h.iy.sub (Int.const _))))
    have T10 : loeb w T1 ≠ 0 := by rwa [measure_sdiff_null (measure_union_null (h.clump _) (h.clump _))]
    obtain ⟨κ, κ0, hκ⟩ := h.alpha c d T1 (fun x hx => hE (hT hx.1)) m1 T10 fun x hx => by
      have ne : ∀ i, x ∉ {x | s (1 : K) < s (y x - y i)} → y i ≠ y x := fun i hi e => hi (by
        show s (1 : K) < s (y x - y i)
        rw [e, sub_self, s_top.mpr rfl, lt_top_iff_ne_top]; exact fun e => one_ne_zero (s_top.mp e))
      have := h.gen x1 (hE h1) x2 (hE h2) x (hE (hT hx.1)) n12 (ne x1 fun h' => hx.2 (Or.inl h')) (ne x2 fun h' => hx.2 (Or.inr h'))
      rw [te] at this; exact left_ne_zero_of_mul this
    obtain ⟨c', d', h3⟩ := h.line c d κ (T1 ∩ {x | s (z x - c - d * y x) = s κ}) κ0 (fun x hx => hE (hT hx.1.1)) (m1.inter (mδ κ)) hκ fun x hx => (hx.2 : s _ = s κ).ge
    refine ⟨κ, c', d', κ0, fun hz => h3 (nulls hz fun x hx => ⟨⟨hx.1.1.1, hx.1.2⟩, ?_⟩)⟩
    show s κ < s (z x - (c + κ * c') - (d + κ * d') * y x)
    rw [show z x - (c + κ * c') - (d + κ * d') * y x = z x - c - d * y x - κ * (c' + d' * y x) by ring]
    exact hx.2
  -- in such a strip the third hub has the size `κ` almost everywhere
  have size : ∀ κ c' d' : K, κ ≠ 0 → ∀ T ⊆ E0, loeb w (T ∩ {x | s (z x - c - d * y x) = s κ} ∩ St y z (c + κ * c', d + κ * d', κ)) ≠ 0 →
      ∀ T', T' ⊆ E0 → T' ⊆ St y z (c + κ * c', d + κ * d', κ) → T' ⊆ {x | s κ < s (z x - c - d * y x)} → loeb w T' = 0 := fun κ c' d' κ0 T hT hT0 T' h3 h4 h5 => by
    by_contra h6
    obtain ⟨p1, q1, p2, q2, q12⟩ := h.two h6
    obtain ⟨p3, q3⟩ := nonempty_of_measure_ne_zero hT0
    have lin : ∀ p, p ∈ St y z (c + κ * c', d + κ * d', κ) → s κ < s (z p - c - d * y p - κ * (c' + d' * y p)) := fun p hp => by
      have : s κ < s (z p - (c + κ * c') - (d + κ * d') * y p) := hp
      rwa [show z p - (c + κ * c') - (d + κ * d') * y p = z p - c - d * y p - κ * (c' + d' * y p) by ring] at this
    have sm : ∀ p ∈ T', s κ < s (κ * (c' + d' * y p)) := fun p hp => by
      have := s_sub' (h5 hp) (lin p (h4 hp)); rwa [sub_sub_cancel] at this
    have := lin0 κ0 q12 (h.finy p1 q1.2) (sm p1 q1.1) (sm p2 q2.1) (h.finy p3 (hE (hT q3.1.1)))
    have h7 := s_add' (lin p3 q3.2) this
    rw [sub_add_cancel, (q3.1.2 : s _ = s κ)] at h7; exact lt_irrefl _ h7
  obtain ⟨κ, c', d', κ0, h3⟩ := key E0 le_rfl mE h0
  have mS := h.mSt (c + κ * c', d + κ * d', κ)
  have cov : loeb w (E0 \ St y z (c + κ * c', d + κ * d', κ)) = 0 := by
    by_contra h4
    obtain ⟨κ2, c2, d2, κ20, h5⟩ := key _ Set.sdiff_subset (mE.diff mS) h4
    have h6 : loeb w (St y z (c + κ * c', d + κ * d', κ) ∩ E0) ≠ 0 := fun hz => h3 (nulls hz fun x hx => ⟨hx.2, hx.1.1⟩)
    have h7 : loeb w (St y z (c + κ2 * c2, d + κ2 * d2, κ2) ∩ E0) ≠ 0 := fun hz => h5 (nulls hz fun x hx => ⟨hx.2, hx.1.1.1⟩)
    have h8 := hc _ _ h6 h7
    by_cases hD : s κ ≤ s κ2
    · have := h.nest (t := (c + κ2 * c2, d + κ2 * d2, κ2)) (t' := (c + κ * c', d + κ * d', κ)) hD (by rwa [Set.inter_comm])
      obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h5
      exact hx.1.1.2 (this ⟨hx.2, hE hx.1.1.1⟩)
    · have hD := not_le.mp hD
      have h9 := h.nest (t := (c + κ * c', d + κ * d', κ)) (t' := (c + κ2 * c2, d + κ2 * d2, κ2)) hD.le h8
      exact h3 (size κ2 c2 d2 κ20 _ Set.sdiff_subset h5 _ (fun x hx => hx.1.1) (fun x hx => h9 ⟨hx.2, hE hx.1.1⟩) fun x hx => by
        show s κ2 < s (z x - c - d * y x); rw [(hx.1.2 : s _ = s κ)]; exact hD)
  refine ⟨(c + κ * c', d + κ * d', κ), κ0, cov, ?_⟩
  refine measure_mono_null (t := (E0 \ St y z (c + κ * c', d + κ * d', κ)) ∪ (E0 ∩ St y z (c + κ * c', d + κ * d', κ) ∩ {x | s κ < s (z x - c - d * y x)}) ∪
    (E0 ∩ St y z (c + κ * c', d + κ * d', κ) ∩ {x | s (z x - c - d * y x) < s κ})) (fun x hx => ?_) (measure_union_null (measure_union_null cov (size κ c' d' κ0 E0 le_rfl h3 _ (fun x hx => hx.1.1) (fun x hx => hx.1.2) fun x hx => hx.2)) ?_)
  · by_cases h4 : x ∈ St y z (c + κ * c', d + κ * d', κ)
    · rcases lt_trichotomy (s (z x - c - d * y x)) (s κ) with h5 | h5 | h5
      · exact Or.inr ⟨⟨hx.1, h4⟩, h5⟩
      · exact absurd (show s (tau y z x1 x2 x) = s κ by rw [ts, h5]) hx.2
      · exact Or.inl (Or.inr ⟨⟨hx.1, h4⟩, h5⟩)
    · exact Or.inl (Or.inl ⟨hx.1, h4⟩)
  · -- larger values are impossible: `c' , d'` are finite
    by_contra h6
    obtain ⟨p1, q1, p2, q2, q12⟩ := h.two h3
    have lin : ∀ p, p ∈ St y z (c + κ * c', d + κ * d', κ) → s κ < s (z p - c - d * y p - κ * (c' + d' * y p)) := fun p hp => by
      have : s κ < s (z p - (c + κ * c') - (d + κ * d') * y p) := hp
      rwa [show z p - (c + κ * c') - (d + κ * d') * y p = z p - c - d * y p - κ * (c' + d' * y p) by ring] at this
    have fin : ∀ p ∈ E0 ∩ {x | s (z x - c - d * y x) = s κ} ∩ St y z (c + κ * c', d + κ * d', κ), s κ ≤ s (κ * (c' + d' * y p)) := fun p hp => by
      have := s_sub (hp.1.2 : s _ = s κ).ge (lin p hp.2).le; rwa [sub_sub_cancel] at this
    have e1 : s κ ≤ s (κ * d') := by
      have := s_sub (fin p1 q1.1) (fin p2 q2.1)
      rw [show κ * (c' + d' * y p1) - κ * (c' + d' * y p2) = κ * d' * (y p1 - y p2) by ring] at this
      exact this.trans (s_mul_big q12)
    have e2 : s κ ≤ s (κ * c') := by
      have := s_sub (fin p1 q1.1) (e1.trans (s_mul_fin (h.finy p1 q1.2)))
      rwa [show κ * (c' + d' * y p1) - κ * d' * y p1 = κ * c' by ring] at this
    obtain ⟨p3, q3⟩ := nonempty_of_measure_ne_zero h6
    have := s_add (lin p3 q3.1.2).le (s_add e2 (e1.trans (s_mul_fin (h.finy p3 (hE q3.1.1)))))
    rw [show z p3 - c - d * y p3 - κ * (c' + d' * y p3) + (κ * c' + κ * d' * y p3) = z p3 - c - d * y p3 by ring] at this
    exact absurd (q3.2 : s _ < s κ) (not_lt.mpr this)

/-- three hubs of one strip -/
lemma tau_strip {t : K × K × K} {x1 x2 x3 : Pt P} (h1 : x1 ∈ St y z t) (h2 : x2 ∈ St y z t) (h3 : x3 ∈ St y z t) (f1 : s (1 : K) ≤ s (y x1)) (f2 : s (1 : K) ≤ s (y x2)) (f3 : s (1 : K) ≤ s (y x3)) :
    s t.2.2 < s (tau y z x1 x2 x3) := by
  have h1 : s t.2.2 < s (z x1 - t.1 - t.2.1 * y x1) := h1
  have h2 : s t.2.2 < s (z x2 - t.1 - t.2.1 * y x2) := h2
  have h3 : s t.2.2 < s (z x3 - t.1 - t.2.1 * y x3) := h3
  rw [show tau y z x1 x2 x3 = ((z x3 - t.1 - t.2.1 * y x3) - (z x1 - t.1 - t.2.1 * y x1)) * (y x2 - y x1) - ((z x2 - t.1 - t.2.1 * y x2) - (z x1 - t.1 - t.2.1 * y x1)) * (y x3 - y x1) by unfold tau; ring]
  exact s_sub' ((s_sub' h3 h1).trans_le (s_mul_fin (s_sub f2 f1))) ((s_sub' h2 h1).trans_le (s_mul_fin (s_sub f3 f1)))

/-- **two strips that do not meet**, in every non-null set of hubs -/
theorem split (h : HubS w y z H) {E0 : Set (Pt P)} (mE : MeasurableSet E0) (hE : E0 ⊆ H) (h0 : loeb w E0 ≠ 0) :
    ∃ t t', loeb w (St y z t ∩ E0) ≠ 0 ∧ loeb w (St y z t' ∩ E0) ≠ 0 ∧ loeb w (St y z t ∩ St y z t') = 0 := by
  by_contra hcon
  push Not at hcon
  have pr2 := fun {x1 x2} => h.pair mE hE h0 hcon (x1 := x1) (x2 := x2)
  let P2 : ℕ → Type := fun n => P n × P n
  let w2 : Wt P2 := prW w w
  let f1 : Pt P2 → Pt P := mp fun _ p => p.1
  let f2 : Pt P2 → Pt P := mp fun _ p => p.2
  let Q0 : Set (Pt P2) := {q | f1 q ∈ E0 ∧ f2 q ∈ E0 ∧ s (y (f1 q) - y (f2 q)) ≤ s (1 : K)}
  have mf1 : Measurable f1 := meas_mp _
  have mf2 : Measurable f2 := meas_mp _
  have mQ0 : MeasurableSet Q0 := (mf1 mE).inter ((mf2 mE).inter (meas_sle ((h.iy.comp _).sub (h.iy.comp _)) (Int.const _)))
  -- the relation between two pairs
  let P5 : ℕ → Type := fun n => (P2 n × P2 n) × P n
  let g1 : Pt P5 → Pt P := mp fun _ p => p.1.1.1
  let g2 : Pt P5 → Pt P := mp fun _ p => p.1.1.2
  let g3 : Pt P5 → Pt P := mp fun _ p => p.1.2.1
  let g4 : Pt P5 → Pt P := mp fun _ p => p.1.2.2
  let g5 : Pt P5 → Pt P := mp fun _ p => p.2
  have it : ∀ (φ1 φ2 φ3 : ∀ n, P5 n → P n), Int fun q : Pt P5 => tau y z (mp φ1 q) (mp φ2 q) (mp φ3 q) := fun φ1 φ2 φ3 =>
    (((h.iz.comp φ3).sub (h.iz.comp φ1)).mul ((h.iy.comp φ2).sub (h.iy.comp φ1))).sub (((h.iz.comp φ2).sub (h.iz.comp φ1)).mul ((h.iy.comp φ3).sub (h.iy.comp φ1)))
  let B5 : Set (Pt P5) := {q | g5 q ∈ E0} ∩ {q | s (tau y z (g1 q) (g2 q) (g5 q)) < s (tau y z (g3 q) (g4 q) (g5 q))}ᶜ
  have mB5 : MeasurableSet B5 := ((meas_mp _ : Measurable g5) mE).inter (meas_slt (it _ _ _) (it _ _ _)).compl
  let R : Set (Pt fun n => P2 n × P2 n) := {q | loeb w (pr q ⁻¹' B5) = 0}
  have mR : MeasurableSet R := (meas_sec w (prW w2 w2) mB5) (measurableSet_singleton 0)
  let F : Set (Pt fun n => P2 n × P2 n) := {q | mp (fun _ p => p.1) q ∈ Q0 → mp (fun _ p => p.2) q ∈ Q0 → q ∈ R}
  have mF : MeasurableSet F := by
    have : F = (mp (fun _ p => p.1) ⁻¹' Q0)ᶜ ∪ ((mp (fun _ p => p.2) ⁻¹' Q0)ᶜ ∪ R) := by
      ext q; simp only [F, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage]; tauto
    rw [this]
    exact ((meas_mp _) mQ0).compl.union (((meas_mp _) mQ0).compl.union mR)
  -- for every pair almost every other pair
  have ae1 : ∀ q ∈ Q0, ∀ᵐ q' ∂(loeb w2), q' ∈ Q0 → pr q q' ∈ R := fun q hq => by
    obtain ⟨t, t0, h1, h2⟩ := pr2 hq.1 hq.2.1 hq.2.2
    have n1 : loeb w2 {q' | f1 q' ∈ E0 \ St y z t} = 0 := ((sl2 w w).null (mf1 (mE.diff (h.mSt t)))).mpr (ae_of_all _ fun b => by
      rw [sl2_at w w b (mf1 (mE.diff (h.mSt t)))]; exact h1)
    have n2 : loeb w2 {q' | f2 q' ∈ E0 \ St y z t} = 0 := ((sl1 w w).null (mf2 (mE.diff (h.mSt t)))).mpr (ae_of_all _ fun b => by
      rw [sl1_at w w b (mf2 (mE.diff (h.mSt t)))]; exact h1)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp n1, measure_eq_zero_iff_ae_notMem.mp n2] with q' a1 a2 hq'
    have b1 : f1 q' ∈ St y z t := by by_contra hc; exact a1 ⟨hq'.1, hc⟩
    have b2 : f2 q' ∈ St y z t := by by_contra hc; exact a2 ⟨hq'.2.1, hc⟩
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h2)
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    have hxE : x ∈ E0 := hx.1
    have b3 : x ∈ St y z t := by by_contra hc'; exact hc.1 ⟨hxE, hc'⟩
    have b4 : s (tau y z (f1 q) (f2 q) x) = s t.2.2 := by by_contra hc'; exact hc.2 ⟨hxE, hc'⟩
    refine hx.2 ?_
    show s (tau y z (f1 q) (f2 q) x) < s (tau y z (f1 q') (f2 q') x)
    rw [b4]; exact tau_strip b1 b2 b3 (h.finy _ (hE hq'.1)) (h.finy _ (hE hq'.2.1)) (h.finy _ (hE hxE))
  have ae2 : ∀ᵐ q ∂(loeb w2), ∀ᵐ q' ∂(loeb w2), pr q q' ∈ F := ae_of_all _ fun q => by
    by_cases hq : q ∈ Q0
    · filter_upwards [ae1 q hq] with q' h1 _ h3 using h1 h3
    · exact ae_of_all _ fun q' h1 => absurd h1 hq
  have ae3 := ae_swap w2 w2 mF ae2
  -- the pairs are null
  have zero : loeb w2 Q0 = 0 := by
    by_contra hne
    obtain ⟨q, hq, h1⟩ : ∃ q ∈ Q0, ∀ᵐ q' ∂(loeb w2), pr q' q ∈ F := by
      by_contra hc
      exact hne (null_ae ae3 fun q hq h => hc ⟨q, hq, h⟩)
    obtain ⟨q', hq', h2, h3⟩ : ∃ q' ∈ Q0, pr q q' ∈ R ∧ pr q' q ∈ R := by
      by_contra hc; push Not at hc
      exact hne (null_ae ((ae1 q hq).and h1) fun q' hq' h => hc q' hq' (h.1 hq') (h.2 hq' hq))
    refine h0 (measure_mono_null (fun x hx => ?_) (measure_union_null h2 h3))
    by_cases h4 : s (tau y z (f1 q) (f2 q) x) < s (tau y z (f1 q') (f2 q') x)
    · exact Or.inr ⟨hx, not_lt.mpr h4.le⟩
    · exact Or.inl ⟨hx, h4⟩
  have := ((sl1 w w).null mQ0).mp zero
  refine h0 (null_ae this fun x hx h1 => ?_)
  rw [sl1_at w w x mQ0] at h1
  refine h0 (measure_mono_null (fun x' hx' => ?_) (measure_union_null h1 (h.clump (y x))))
  by_cases h2 : s (y x - y x') ≤ s (1 : K)
  · exact Or.inl ⟨hx, hx', h2⟩
  · exact Or.inr (by have := not_le.mp h2; rwa [s_swap] at this)

/-- **Lemma S2**: thin strips from a countable list cover almost all hubs -/
theorem cover (h : HubS w y z H) {e : ℝ} (e0 : 0 < e) : ∃ T : ℕ → K × K × K, (∀ i, (loeb w).real (St y z (T i)) ≤ e) ∧ loeb w (⋃ i, St y z (T i))ᶜ = 0 := by
  classical
  -- a best countable family
  let f : {T : ℕ → K × K × K // ∀ i, (loeb w).real (St y z (T i)) ≤ e} → ℝ := fun T => (loeb w).real (⋃ i, St y z (T.1 i))
  have ne : Nonempty {T : ℕ → K × K × K // ∀ i, (loeb w).real (St y z (T i)) ≤ e} := ⟨⟨fun _ => (0, 0, 0), fun _ => by
    have : St y z (0, 0, 0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hx : s (0 : K) < s (z x - 0 - 0 * y x) := hx
      rw [s_top.mpr rfl] at hx; exact not_top_lt hx
    rw [this, measureReal_empty]; exact e0.le⟩⟩
  have bd : BddAbove (Set.range f) := ⟨(loeb w).real Set.univ, by rintro _ ⟨T, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩
  have ap : ∀ k : ℕ, ∃ T, (⨆ T, f T) - 1 / ((k : ℝ) + 1) < f T := fun k => exists_lt_of_lt_ciSup (sub_lt_self _ (by positivity))
  choose T hT using ap
  let T0 : ℕ → K × K × K := fun i => (T i.unpair.1).1 i.unpair.2
  have hT0 : ∀ i, (loeb w).real (St y z (T0 i)) ≤ e := fun i => (T _).2 _
  have max : ⨆ T, f T ≤ (loeb w).real (⋃ i, St y z (T0 i)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have h1 : f (T k) ≤ (loeb w).real (⋃ i, St y z (T0 i)) := measureReal_mono (Set.iUnion_subset fun j x hx => Set.mem_iUnion.mpr ⟨Nat.pair k j, by simpa [T0] using hx⟩)
    have := hT k; linarith
  have mU : MeasurableSet (⋃ i, St y z (T0 i)) := MeasurableSet.iUnion fun i => h.mSt _
  refine ⟨T0, hT0, ?_⟩
  by_contra hne
  let E := H \ ⋃ i, St y z (T0 i)
  have mE : MeasurableSet E := h.mH.diff mU
  have E0 : loeb w E ≠ 0 := fun hz => hne (measure_mono_null (fun x hx => by
    by_cases h' : x ∈ H
    · exact Or.inl ⟨h', hx⟩
    · exact Or.inr h') (measure_union_null hz h.full))
  -- every strip that meets the rest is thick
  have thick : ∀ t, loeb w (St y z t ∩ E) ≠ 0 → e < (loeb w).real (St y z t) := fun t ht => by
    by_contra hc
    let T1 : ℕ → K × K × K := fun i => i.casesOn t T0
    have hT1 : ∀ i, (loeb w).real (St y z (T1 i)) ≤ e := fun i => by cases i with
      | zero => exact not_lt.mp hc
      | succ i => exact hT0 i
    have h1 : f ⟨T1, hT1⟩ ≤ ⨆ T, f T := le_ciSup bd _
    have h2 : (loeb w).real (⋃ i, St y z (T0 i)) + (loeb w).real (St y z t ∩ E) ≤ f ⟨T1, hT1⟩ := by
      rw [← measureReal_union (Set.disjoint_left.mpr fun x (h3 : x ∈ ⋃ i, St y z (T0 i)) (h4 : x ∈ St y z t ∩ E) => h4.2.2 h3) ((h.mSt t).inter mE)]
      refine measureReal_mono (Set.union_subset (Set.iUnion_subset fun i x hx => Set.mem_iUnion.mpr ⟨i + 1, hx⟩) fun x hx => Set.mem_iUnion.mpr ⟨0, hx.1⟩)
    have h3 : 0 < (loeb w).real (St y z t ∩ E) := ENNReal.toReal_pos ht (measure_ne_top _ _)
    linarith
  -- families of strips that do not meet
  let good : Finset (K × K × K) → Prop := fun J => (∀ t ∈ J, loeb w (St y z t ∩ E) ≠ 0) ∧ ∀ t ∈ J, ∀ t' ∈ J, t ≠ t' → loeb w (St y z t ∩ St y z t') = 0
  have small : ∀ J, good J → (#J : ℝ) * e ≤ 1 := fun J hJ => by
    have h1 : ∑ t ∈ J, (loeb w).real (St y z t) = (loeb w).real (⋃ t ∈ J, St y z t) :=
      (measureReal_biUnion_finset₀ (fun t ht t' ht' hne => hJ.2 t ht t' ht' hne) fun t _ => (h.mSt t).nullMeasurableSet).symm
    have h2 : (loeb w).real (⋃ t ∈ J, St y z t) ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans (loeb_le_one _))
    calc (#J : ℝ) * e = ∑ t ∈ J, e := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ J, (loeb w).real (St y z t) := sum_le_sum fun t ht => (thick t (hJ.1 t ht)).le
      _ ≤ 1 := by rw [h1]; exact h2
  have grow : ∀ k : ℕ, ∃ J, good J ∧ #J = k + 1 := fun k => by
    induction k with
    | zero =>
      obtain ⟨t, _, h1, -, -⟩ := h.split mE Set.sdiff_subset E0
      exact ⟨{t}, ⟨fun t' ht' => by rw [mem_singleton.mp ht']; exact h1, fun a ha b hb hab => absurd ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm) hab⟩, card_singleton _⟩
    | succ k ih =>
      obtain ⟨J, hJ, cJ⟩ := ih
      obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < #J)
      obtain ⟨t, t', h1, h2, h3⟩ := h.split (E0 := St y z t0 ∩ E) ((h.mSt t0).inter mE) (fun x hx => hx.2.1) (hJ.1 t0 ht0)
      -- both new strips lie in the old one
      have ins : ∀ t t', loeb w (St y z t ∩ (St y z t0 ∩ E)) ≠ 0 → loeb w (St y z t' ∩ (St y z t0 ∩ E)) ≠ 0 → loeb w (St y z t ∩ St y z t') = 0 → St y z t ∩ H ⊆ St y z t0 := fun t t' h1 h2 h3 => by
        rcases h.lam t t0 with h4 | h4 | h4
        · exact h4
        · exact absurd (nulls h3 fun x (hx : x ∈ St y z t' ∩ (St y z t0 ∩ E)) => ⟨h4 ⟨hx.2.1, hx.2.2.1⟩, hx.1⟩) h2
        · exact absurd (nulls h4 fun x (hx : x ∈ St y z t ∩ (St y z t0 ∩ E)) => ⟨hx.1, hx.2.1⟩) h1
      have i1 := ins t t' h1 h2 h3
      have i2 := ins t' t h2 h1 (by rwa [Set.inter_comm])
      have away : ∀ t, St y z t ∩ H ⊆ St y z t0 → ∀ b ∈ J.erase t0, loeb w (St y z t ∩ St y z b) = 0 := fun t ht b hb => by
        obtain ⟨b0, hb⟩ := mem_erase.mp hb
        refine measure_mono_null (fun x hx => ?_) (measure_union_null (hJ.2 t0 ht0 b hb b0.symm) h.full)
        by_cases h' : x ∈ H
        · exact Or.inl ⟨ht ⟨hx.1, h'⟩, hx.2⟩
        · exact Or.inr h'
      have m1 : loeb w (St y z t ∩ E) ≠ 0 := fun hz => h1 (nulls hz fun x hx => ⟨hx.1, hx.2.2⟩)
      have m2 : loeb w (St y z t' ∩ E) ≠ 0 := fun hz => h2 (nulls hz fun x hx => ⟨hx.1, hx.2.2⟩)
      have self : ∀ t, loeb w (St y z t ∩ E) ≠ 0 → loeb w (St y z t ∩ St y z t) ≠ 0 := fun t ht hz => ht (nulls hz fun x hx => ⟨hx.1, hx.1⟩)
      have ntt : t ≠ t' := fun e => self t m1 (by rwa [← e] at h3)
      have n1 : ∀ t, St y z t ∩ H ⊆ St y z t0 → loeb w (St y z t ∩ E) ≠ 0 → t ∉ J.erase t0 := fun t h5 h6 h7 => self t h6 (away t h5 t h7)
      refine ⟨insert t (insert t' (J.erase t0)), ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, ?_⟩
      · rcases mem_insert.mp ha with rfl | ha
        · exact m1
        rcases mem_insert.mp ha with rfl | ha
        · exact m2
        · exact hJ.1 a (mem_of_mem_erase ha)
      · have sy : ∀ a b, loeb w (St y z a ∩ St y z b) = 0 → loeb w (St y z b ∩ St y z a) = 0 := fun a b h => by rwa [Set.inter_comm]
        have ca : ∀ a ∈ insert t (insert t' (J.erase t0)), a = t ∨ a = t' ∨ a ∈ J.erase t0 := fun a ha => (mem_insert.mp ha).imp_right mem_insert.mp
        rcases ca a ha with e1 | e1 | e1 <;> rcases ca b hb with e2 | e2 | e2
        · exact absurd (e1.trans e2.symm) hab
        · rw [e1, e2]; exact h3
        · rw [e1]; exact away _ i1 b e2
        · rw [e1, e2]; exact sy _ _ h3
        · exact absurd (e1.trans e2.symm) hab
        · rw [e1]; exact away _ i2 b e2
        · rw [e2]; exact sy _ _ (away _ i1 a e1)
        · rw [e2]; exact sy _ _ (away _ i2 a e1)
        · exact hJ.2 a (mem_of_mem_erase e1) b (mem_of_mem_erase e2) hab
      · rw [card_insert_of_notMem fun h7 => (mem_insert.mp h7).elim ntt (n1 t i1 m1), card_insert_of_notMem (n1 t' i2 m2), card_erase_of_mem ht0]; omega
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / e)
  obtain ⟨J, hJ, cJ⟩ := grow k
  have := small J hJ
  rw [cJ] at this
  rw [div_lt_iff₀ e0] at hk
  push_cast at this; nlinarith
end HubS
end Shapes.Loeb
#print axioms Shapes.Loeb.HubS.cover
