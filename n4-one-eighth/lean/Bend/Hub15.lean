import Bend.Run
import Bend.Strip
import Bend.Types

/-!
# P1081, sections 3 and 4: the set of members after the preparation, and thin strips for its hubs
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal symmDiff
namespace Shapes.Loeb
namespace Sys
variable {Y : Sys}

/-- **(P)**: `u(s)` has size `1`, all values are finite, `w/u` has no clump of positive mass; `p` is generic -/
structure PD (Y : Sys) (u w p : Fin 4 → K) (G : Set (Pt Y.M)) : Prop where
  mG : MeasurableSet G
  G0 : Y.mM G ≠ 0
  ux : ∀ m ∈ G, Y.vX u (Y.pX m) ≠ 0
  yx : ∀ m ∈ G, s (1 : K) ≤ s (Y.rt w u (Y.pX m))
  uS : ∀ m ∈ G, s (Y.vS u m) = s (1 : K)
  /-- finite after adding a constant on the `a` and subtracting it on the `b` -/
  fu : ∃ α : K, ∀ m ∈ G, s (1 : K) ≤ s (Y.vA u (Y.pA m) - α) ∧ s (1 : K) ≤ s (Y.vB u (Y.pB m) + α)
  fw : ∃ α : K, ∀ m ∈ G, s (1 : K) ≤ s (Y.vA w (Y.pA m) - α) ∧ s (1 : K) ≤ s (Y.vB w (Y.pB m) + α)
  clump : ∀ c : K, Y.mM {m | m ∈ G ∧ s (1 : K) < s (Y.rt w u (Y.pX m) - c)} = 0
  gen : ∀ i j k : Pt Y.M, D2 w u (Y.pX i) (Y.pX j) ≠ 0 → D2 w u (Y.pX i) (Y.pX k) ≠ 0 → D2 w u (Y.pX j) (Y.pX k) ≠ 0 → D3 w u p (Y.pX i) (Y.pX j) (Y.pX k) ≠ 0

/-- **(Q2')**: a line of positive mass -/
def LP (Y : Sys) : Prop := ∀ (u w p : Fin 4 → K) (E : Set (Pt Y.M)), MeasurableSet E → Y.mM E ≠ 0 →
  (∀ m ∈ E, Y.vX u (Y.pX m) ≠ 0 ∧ s (1 : K) ≤ s (Y.rt w u (Y.pX m)) ∧ s (1 : K) ≤ s (Y.rt p u (Y.pX m))) →
  ∃ α β γ : K, s (1 : K) ≤ s α ∧ s (1 : K) ≤ s β ∧ s (1 : K) ≤ s γ ∧ (s α = s (1 : K) ∨ s β = s (1 : K) ∨ s γ = s (1 : K)) ∧
    Y.mM {m | m ∈ E ∧ s (1 : K) < s (α + β * Y.rt w u (Y.pX m) + γ * Y.rt p u (Y.pX m))} ≠ 0

variable {u w p : Fin 4 → K} {G : Set (Pt Y.M)}

lemma PD.mono (H : Y.PD u w p G) {G' : Set (Pt Y.M)} (h : G' ⊆ G) (m' : MeasurableSet G') (h0 : Y.mM G' ≠ 0) : Y.PD u w p G' where
  mG := m'
  G0 := h0
  ux m hm := H.ux m (h hm)
  yx m hm := H.yx m (h hm)
  uS m hm := H.uS m (h hm)
  fu := H.fu.imp fun _ h' m hm => h' m (h hm)
  fw := H.fw.imp fun _ h' m hm => h' m (h hm)
  clump c := nulls (H.clump c) fun m hm => ⟨h hm.1, hm.2⟩
  gen := H.gen

lemma PD.swap (H : Y.PD u w p G) : Y.swap.PD u w p G where
  mG := H.mG
  G0 := H.G0
  ux := H.ux
  yx := H.yx
  uS m hm := by rw [swap_vS]; exact H.uS m hm
  fu := by
    obtain ⟨α, h⟩ := H.fu
    exact ⟨-α, fun m hm => ⟨by rw [sub_neg_eq_add]; exact (h m hm).2, by rw [← sub_eq_add_neg]; exact (h m hm).1⟩⟩
  fw := by
    obtain ⟨α, h⟩ := H.fw
    exact ⟨-α, fun m hm => ⟨by rw [sub_neg_eq_add]; exact (h m hm).2, by rw [← sub_eq_add_neg]; exact (h m hm).1⟩⟩
  clump := H.clump
  gen := H.gen

/-! ### the hub measure -/
open Classical in
/-- a set of members gives weights on the hubs -/
theorem hubw (hG : MeasurableSet G) : ∃ η : Wt Y.X, ∀ T, MeasurableSet T → loeb η T = Y.mM (G ∩ Y.pX ⁻¹' T) := by
  obtain ⟨S, hS⟩ := approx (uniM Y.Z Y.cM) hG
  let W : (∀ n, Set (Y.M n)) → Wt Y.M := fun S => ⟨fun n m => if m ∈ S n then (uniM Y.Z Y.cM).v n m else 0, fun n m => by
    split_ifs; exacts [(uniM Y.Z Y.cM).nn n m, le_rfl], fun n => (sum_le_sum fun m _ => by
    split_ifs; exacts [le_rfl, (uniM Y.Z Y.cM).nn n m]).trans ((uniM Y.Z Y.cM).le n)⟩
  have h0 : ∀ S : ∀ n, Set (Y.M n), loeb (W S) (int S)ᶜ = 0 := fun S => by
    rw [int_compl, loeb_int, ENNReal.ofReal_eq_zero]
    refine (ulim_eq (x := 0) (tendsto_const_nhds.congr fun n => ?_)).le
    refine (sum_eq_zero fun m _ => ?_).symm
    by_cases h : m ∈ S n <;> simp [W, h]
  have h1 : Y.mM = loeb (W S) + loeb (W fun n => (S n)ᶜ) := loeb_ext fun n m => by
    by_cases h : m ∈ S n <;> simp [W, h]
  have h2 : loeb (W fun n => (S n)ᶜ) (int S) = 0 := by
    have := h0 fun n => (S n)ᶜ
    rwa [← int_compl, compl_compl] at this
  refine ⟨push Y.x (W S), fun T hT => ?_⟩
  rw [← loeb_push, Measure.map_apply (meas_mp _) hT]
  have mI := meas_int S
  have mT : MeasurableSet (Y.pX ⁻¹' T) := Y.mpX hT
  change loeb (W S) (Y.pX ⁻¹' T) = _
  have e1 : Y.mM (G ∩ Y.pX ⁻¹' T) = Y.mM (int S ∩ Y.pX ⁻¹' T) := by
    have h := measure_symmDiff_eq_zero_iff.mp hS
    refine measure_congr (μ := loeb (uniM Y.Z Y.cM)) ?_
    exact h.inter (Filter.EventuallyEqSet.refl _ _)
  have e2 : Y.mM (int S ∩ Y.pX ⁻¹' T) = loeb (W S) (int S ∩ Y.pX ⁻¹' T) := by
    rw [h1, Measure.add_apply, measure_mono_null Set.inter_subset_left h2, add_zero]
  rw [e1, e2]
  refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
  refine (measure_mono (Set.inter_union_compl (Y.pX ⁻¹' T) (int S)).superset).trans ((measure_union_le _ _).trans ?_)
  rw [measure_mono_null Set.inter_subset_right (h0 S), add_zero, Set.inter_comm]

/-- the used hubs -/
def hubs (Y : Sys) (u w : Fin 4 → K) : Set (Pt Y.X) := (int fun n => Set.range (Y.x n)) ∩ {x | Y.vX u x = 0}ᶜ ∩ {x | s (1 : K) ≤ s (Y.rt w u x)}
lemma mhubs (u w) : MeasurableSet (Y.hubs u w) := ((meas_int _).inter (meas_eq (Y.iX u) (Int.const _)).compl).inter (meas_sle (Int.const _) (Y.irt w u))
lemma hubs_mem {x : Pt Y.X} (h : x ∈ Y.hubs u w) : ∃ m : Pt Y.M, eqv (Y.pX m) x := by
  classical
  have h1 : ∀ᶠ n in (U : Filter ℕ), x n ∈ Set.range (Y.x n) := h.1.1
  refine ⟨fun n => if h : x n ∈ Set.range (Y.x n) then h.choose else Classical.arbitrary _, ?_⟩
  filter_upwards [h1] with n hn
  show Y.x n (dite _ _ _) = x n
  rw [dif_pos hn]; exact hn.choose_spec

lemma PD.inhub (H : Y.PD u w p G) {m : Pt Y.M} (hm : m ∈ G) : Y.pX m ∈ Y.hubs u w := ⟨⟨Eventually.of_forall fun n => ⟨m n, rfl⟩, H.ux m hm⟩, H.yx m hm⟩

lemma rt_lin (p u w : Fin 4 → K) (c d : K) {x : Pt Y.X} (h : Y.vX u x ≠ 0) : Y.rt (p - c • u - d • w) u x = Y.rt p u x - c - d * Y.rt w u x := by
  unfold rt; rw [vX_sub, vX_sub]; field_simp

lemma tau_D3 {x1 x2 x3 : Pt Y.X} (h1 : Y.vX u x1 ≠ 0) (h2 : Y.vX u x2 ≠ 0) (h3 : Y.vX u x3 ≠ 0) :
    D3 w u p x1 x2 x3 = tau (Y.rt w u) (Y.rt p u) x1 x2 x3 * (Y.vX u x1 * Y.vX u x2 * Y.vX u x3) := by
  unfold D3 D2 tau rt; field_simp; ring
lemma D2_rt {x1 x2 : Pt Y.X} (h1 : Y.vX u x1 ≠ 0) (h2 : Y.vX u x2 ≠ 0) : D2 w u x1 x2 = (Y.rt w u x2 - Y.rt w u x1) * (Y.vX u x1 * Y.vX u x2) := by
  unfold D2 rt; field_simp

/-- **the hubs satisfy what Lemmas S1 and S2 use** -/
theorem PD.hub (hLP : Y.LP) (H : Y.PD u w p G) {η : Wt Y.X} (hη : ∀ T, MeasurableSet T → loeb η T = Y.mM (G ∩ Y.pX ⁻¹' T)) : HubS η (Y.rt w u) (Y.rt p u) (Y.hubs u w) where
  iy := Y.irt w u
  iz := Y.irt p u
  mH := mhubs u w
  full := by
    rw [hη _ (mhubs u w).compl]
    have : G ∩ Y.pX ⁻¹' (Y.hubs u w)ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun m hm => hm.2 (H.inhub hm.1)
    rw [this, measure_empty]
  finy x hx := hx.2
  clump c := by
    rw [hη _ (meas_slt (Int.const _) ((Y.irt w u).sub (Int.const _)))]; exact H.clump c
  gen x1 h1 x2 h2 x3 h3 h12 h13 h23 := by
    obtain ⟨m1, e1⟩ := hubs_mem h1; obtain ⟨m2, e2⟩ := hubs_mem h2; obtain ⟨m3, e3⟩ := hubs_mem h3
    have g := H.gen m1 m2 m3
    have E2 : ∀ {m m' : Pt Y.M} {x x' : Pt Y.X}, eqv (Y.pX m) x → eqv (Y.pX m') x' → D2 w u (Y.pX m) (Y.pX m') = D2 w u x x' := fun e e' => by
      unfold D2; rw [e.ev (Y.iX u), e.ev (Y.iX w), e'.ev (Y.iX u), e'.ev (Y.iX w)]
    rw [show D3 w u p (Y.pX m1) (Y.pX m2) (Y.pX m3) = D3 w u p x1 x2 x3 by unfold D3; rw [E2 e1 e2, E2 e1 e3, E2 e2 e3, e1.ev (Y.iX p), e2.ev (Y.iX p), e3.ev (Y.iX p)],
      E2 e1 e2, E2 e1 e3, E2 e2 e3, D2_rt h1.1.2 h2.1.2, D2_rt h1.1.2 h3.1.2, D2_rt h2.1.2 h3.1.2, tau_D3 h1.1.2 h2.1.2 h3.1.2] at g
    have n1 : Y.vX u x1 ≠ 0 := h1.1.2
    have n2 : Y.vX u x2 ≠ 0 := h2.1.2
    have n3 : Y.vX u x3 ≠ 0 := h3.1.2
    exact left_ne_zero_of_mul (g (mul_ne_zero (sub_ne_zero.mpr h12.symm) (mul_ne_zero n1 n2)) (mul_ne_zero (sub_ne_zero.mpr h13.symm) (mul_ne_zero n1 n3)) (mul_ne_zero (sub_ne_zero.mpr h23.symm) (mul_ne_zero n2 n3)))
  alpha c d T hT mT T0 nz := by
    by_contra hc
    push Not at hc
    rw [hη T mT] at T0
    set v := p - c • u - d • w with hv
    have rv : ∀ x ∈ T, Y.rt v u x = Y.rt p u x - c - d * Y.rt w u x := fun x hx => rt_lin p u w c d (hT hx).1.2
    have iq : Int fun x => Y.rt p u x - c - d * Y.rt w u x := ((Y.irt p u).sub (Int.const _)).sub ((Int.const _).mul (Y.irt w u))
    obtain ⟨q, hq⟩ := Y.quX (Y.irt v u)
    have ae : ∀ᵐ m ∂Y.mM, ∀ l, q l ≠ 0 → m ∉ G ∩ Y.pX ⁻¹' (T ∩ {x | s (Y.rt p u x - c - d * Y.rt w u x) = s (q l)}) := ae_all_iff.mpr fun l => by
      by_cases hl : q l = 0
      · exact ae_of_all _ fun m h => absurd hl h
      · have := hc (q l) hl
        rw [hη _ (mT.inter (meas_seq iq (Int.const _)))] at this
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm _ using hm
    have mE : MeasurableSet (G ∩ Y.pX ⁻¹' T) := H.mG.inter (Y.mpX mT)
    obtain ⟨E, hE, mE', E0, hE'⟩ := trim (P := fun m => Y.mX {x | s (Y.rt v u x) = s (Y.rt v u (Y.pX m))} = 0) mE T0 (by
      filter_upwards [ae] with m hm h
      by_contra h1
      have nz' : Y.rt v u (Y.pX m) ≠ 0 := by rw [rv _ h.2]; exact nz _ h.2
      obtain ⟨l, hl⟩ := hq.shell 0 (t := s (Y.rt v u (Y.pX m))) (fun e => nz' (s_top.mp e)) (by simpa only [sub_zero] using h1)
      rw [sub_zero] at hl
      refine hm l (fun e => nz' (s_top.mp (by rw [← hl, e]; exact s_top.mpr rfl))) ⟨h.1, h.2, ?_⟩
      show s _ = _
      rw [← rv _ h.2, hl])
    refine E0 (Y.alpha v u mE' (fun m hm h => ?_) (fun m hm => (hT (hE hm).2).1.2) hE')
    have := nz _ (hE hm).2
    rw [← rv _ (hE hm).2] at this
    exact this (by unfold rt; rw [h, zero_div])
  line c d κ T κ0 hT mT T0 hs := by
    rw [hη T mT] at T0
    set v := κ⁻¹ • (p - c • u - d • w) with hv
    have rv : ∀ x ∈ T, Y.rt v u x = κ⁻¹ * (Y.rt p u x - c - d * Y.rt w u x) := fun x hx => by
      rw [← rt_lin p u w c d (hT hx).1.2]; unfold rt; rw [hv, vX_smul, mul_div_assoc]
    have mE : MeasurableSet (G ∩ Y.pX ⁻¹' T) := H.mG.inter (Y.mpX mT)
    obtain ⟨α, β, γ, a1, b1, g1, h1, h2⟩ := hLP u w v _ mE T0 fun m hm => ⟨(hT hm.2).1.2, (hT hm.2).2, by
      rw [rv _ hm.2, s_mul, show s (1 : K) = s κ⁻¹ + s κ by rw [← s_mul, inv_mul_cancel₀ κ0]]
      have := hs _ hm.2; gcongr⟩
    have hγ : s γ = s (1 : K) := by
      by_contra hγ
      have g2 : s (1 : K) < s γ := lt_of_le_of_ne g1 (Ne.symm hγ)
      have fin : ∀ m, m ∈ G ∩ Y.pX ⁻¹' T → s (1 : K) ≤ s (Y.rt v u (Y.pX m)) := fun m hm => by
        rw [rv _ hm.2, s_mul, show s (1 : K) = s κ⁻¹ + s κ by rw [← s_mul, inv_mul_cancel₀ κ0]]
        have := hs _ hm.2; gcongr
      have sm : ∀ m ∈ {m | m ∈ G ∩ Y.pX ⁻¹' T ∧ s (1 : K) < s (α + β * Y.rt w u (Y.pX m) + γ * Y.rt v u (Y.pX m))}, s (1 : K) < s (α + β * Y.rt w u (Y.pX m)) := fun m hm => by
        have := s_sub' hm.2 (g2.trans_le (s_mul_fin (fin m hm.1))); rwa [add_sub_cancel_right] at this
      have hβ : s β = s (1 : K) := by
        by_contra hβ
        have b2 : s (1 : K) < s β := lt_of_le_of_ne b1 (Ne.symm hβ)
        obtain ⟨m, hm⟩ := nonempty_of_measure_ne_zero h2
        have := s_sub' (sm m hm) (b2.trans_le (s_mul_fin (hT hm.1.2).2))
        rw [add_sub_cancel_right] at this
        rcases h1 with h | h | h
        · exact this.ne' h
        · exact hβ h
        · exact hγ h
      have β0 : β ≠ 0 := fun e => by rw [e, s_top.mpr rfl] at hβ; exact one_ne_zero (s_top.mp hβ.symm)
      refine h2 (nulls (H.clump (-α / β)) fun m hm => ⟨hm.1.1, ?_⟩)
      have := sm m hm
      rw [show α + β * Y.rt w u (Y.pX m) = (Y.rt w u (Y.pX m) - -α / β) * β by field_simp; ring] at this
      exact this.trans_le (s_mul_big hβ.le)
    have γ0 : γ ≠ 0 := fun e => by rw [e, s_top.mpr rfl] at hγ; exact one_ne_zero (s_top.mp hγ.symm)
    refine ⟨-α / γ, -β / γ, ?_⟩
    rw [hη _ (mT.inter (meas_slt (Int.const _) ((((Y.irt p u).sub (Int.const _)).sub ((Int.const _).mul (Y.irt w u))).sub ((Int.const _).mul ((Int.const _).add ((Int.const _).mul (Y.irt w u)))))))]
    refine fun hz => h2 (nulls hz fun m hm => ⟨hm.1.1, hm.1.2, ?_⟩)
    have h3 := hm.2
    rw [rv _ hm.1.2] at h3
    show s κ < s _
    set q := Y.rt p u (Y.pX m) - c - d * Y.rt w u (Y.pX m)
    have h4 : s (κ * (1 : K)) < s (κ * ((α + β * Y.rt w u (Y.pX m) + γ * (κ⁻¹ * q)) * γ⁻¹)) := by
      have : s (1 : K) < s ((α + β * Y.rt w u (Y.pX m) + γ * (κ⁻¹ * q)) * γ⁻¹) := by
        rw [s_mul, (by have := s_inv hγ; rwa [inv_one] at this : s γ⁻¹ = s (1 : K)), ← s_mul, mul_one]; exact h3
      rw [mul_comm κ, mul_comm κ]; exact (s_mul_lt κ0).mpr this
    rw [mul_one] at h4
    rwa [show κ * ((α + β * Y.rt w u (Y.pX m) + γ * (κ⁻¹ * q)) * γ⁻¹) = q - κ * (-α / γ + -β / γ * Y.rt w u (Y.pX m)) by field_simp; ring] at h4

/-- **thin strips** for (P), after removing a null set -/
theorem PD.strips (hLP : Y.LP) (H : Y.PD u w p G) : ∃ G' ⊆ G, Y.PD u w p G' ∧ Y.mM (G \ G') = 0 ∧ ∃ (t : ℕ → K × K × K) (V : ℕ → Set (Pt Y.X)),
    Lam (Y.mM.restrict G') (fun i => G' ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) (t i)) ∧ (∀ i, ∀ᵐ m ∂Y.mM, m ∈ G' ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) (t i) → Y.pX m ∈ V i) ∧
    ∀ J, Dis (fun i => G' ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) (t i)) J → (∀ j ∈ J, 0 < Y.mM.real (G' ∩ Y.pX ⁻¹' St (Y.rt w u) (Y.rt p u) (t j))) → ∑ j ∈ J, Y.mX.real (V j) ≤ 1 := by
  classical
  obtain ⟨η, hη⟩ := hubw (Y := Y) H.mG
  have hh := H.hub hLP hη
  choose T h1 h2 using fun k : ℕ => hh.cover (e := 1 / ((k : ℝ) + 1)) (by positivity)
  let t : ℕ → K × K × K := fun i => T i.unpair.1 i.unpair.2
  set St' := fun i => St (Y.rt w u) (Y.rt p u) (t i) with hSt
  have mS : ∀ i, MeasurableSet (St' i) := fun i => hh.mSt _
  let Z : ℕ × ℕ → Set (Pt Y.X) := fun q => if loeb η (St' q.1 ∩ St' q.2) = 0 then St' q.1 ∩ St' q.2 else ∅
  have mZ : ∀ q, MeasurableSet (Z q) := fun q => by
    by_cases h : loeb η (St' q.1 ∩ St' q.2) = 0
    · simp only [Z, if_pos h]; exact (mS _).inter (mS _)
    · simp only [Z, if_neg h]; exact MeasurableSet.empty
  have nZ : ∀ q, loeb η (Z q) = 0 := fun q => by
    by_cases h : loeb η (St' q.1 ∩ St' q.2) = 0
    · simp only [Z, if_pos h]; exact h
    · simp only [Z, if_neg h]; exact measure_empty
  have mUZ : MeasurableSet (⋃ q, Z q) := MeasurableSet.iUnion mZ
  let G' := G \ Y.pX ⁻¹' ⋃ q, Z q
  have mG' : MeasurableSet G' := H.mG.diff (Y.mpX mUZ)
  have dG : Y.mM (G \ G') = 0 := by
    have : G \ G' = G ∩ Y.pX ⁻¹' ⋃ q, Z q := by ext m; simp only [G', Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [this, ← hη _ mUZ]; exact measure_iUnion_null nZ
  have G'0 : Y.mM G' ≠ 0 := fun hz => H.G0 (nulls (measure_union_null hz dG) fun m hm => by by_cases h : m ∈ G'; exacts [Or.inl h, Or.inr ⟨hm, h⟩])
  have H' := H.mono (Set.sdiff_subset : G' ⊆ G) mG' G'0
  have mN : ∀ i, MeasurableSet (G' ∩ Y.pX ⁻¹' St' i) := fun i => mG'.inter (Y.mpX (mS i))
  let V0 : Set (Pt Y.X) := {x | Y.kx x G' ≠ 0}
  have mV0 : MeasurableSet V0 := (Y.mkx mG') (measurableSet_singleton 0).compl
  refine ⟨G', Set.sdiff_subset, H', dG, t, fun i => V0 ∩ St' i, ⟨mN, fun i j => ?_, ?_⟩, fun i => ?_, fun J dJ pJ => ?_⟩
  · rcases hh.lam (t i) (t j) with h | h | h
    · exact Or.inl fun m hm => ⟨hm.1, h ⟨hm.2, H'.inhub hm.1⟩⟩
    · exact Or.inr (Or.inl fun m hm => ⟨hm.1, h ⟨hm.2, H'.inhub hm.1⟩⟩)
    · refine Or.inr (Or.inr (Set.disjoint_left.mpr fun m hm hm' => hm.1.2 (Set.mem_iUnion.mpr ⟨(i, j), ?_⟩)))
      have h : loeb η (St' i ∩ St' j) = 0 := h
      simp only [Z, if_pos h]; exact ⟨hm.2, hm'.2⟩
  · have ae : ∀ k, ∀ᵐ m ∂Y.mM, m ∈ G → Y.pX m ∈ ⋃ i, St (Y.rt w u) (Y.rt p u) (T k i) := fun k => by
      have := h2 k
      rw [hη _ (MeasurableSet.iUnion fun i => hh.mSt _).compl] at this
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm h
      by_contra hc; exact hm ⟨h, hc⟩
    filter_upwards [(ae_restrict_of_ae (ae_all_iff.mpr ae)), ae_restrict_mem mG'] with m h3 h4 e e0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt e0
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h3 k h4.1)
    have ei : t (Nat.pair k i) = T k i := by simp [t]
    refine ⟨Nat.pair k i, ⟨h4, by show Y.pX m ∈ St _ _ (t _); rw [ei]; exact hi⟩, ?_⟩
    refine le_trans ?_ ((h1 k i).trans hk.le)
    rw [measureReal_restrict_apply (mN _), Measure.real, Measure.real, hη _ (hh.mSt _)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun m hm => ⟨hm.2.1, ?_⟩)
    have := hm.1.2; simp only [hSt, ei] at this; exact this
  · filter_upwards [fib_pos Y.Z (π := Y.x) (ψ := Y.a) Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM mG'] with m hm h
    exact ⟨hm h.1, h.2⟩
  · have pw : (J : Set ℕ).Pairwise fun i j => AEDisjoint Y.mX (V0 ∩ St' i) (V0 ∩ St' j) := fun i hi j hj hij => by
      by_contra hc
      have hc : Y.mX ((V0 ∩ St' i) ∩ (V0 ∩ St' j)) ≠ 0 := hc
      have := pos_slice Y.Z (π := Y.x) (ψ := Y.a) Y.cX Y.cA (inj := fun n m m' h h' => Y.ax n m m' h' h) Y.cM mG' ((mV0.inter (mS i)).inter (mV0.inter (mS j))) hc fun x hx => hx.1.1
      obtain ⟨m, hm⟩ := nonempty_of_measure_ne_zero this
      exact Set.disjoint_left.mp (dJ i hi j hj hij) ⟨hm.1, hm.2.1.2⟩ ⟨hm.1, hm.2.2.2⟩
    rw [← measureReal_biUnion_finset₀ pw fun i _ => (mV0.inter (mS i)).nullMeasurableSet]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans (loeb_le_one _))
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.PD.strips
