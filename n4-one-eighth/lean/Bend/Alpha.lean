import Bend.Hub
import Bend.Four

/-!
# P1080, section 5: hubs of type (alpha), steps 1 to 4
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Sys

lemma Near.symm {rs rx t : K} (h : Near rs rx t) : Near rx rs t :=
  ⟨fun q hq => not_lt.mp fun h' => absurd (h.gt q h') (not_le.mpr hq), fun q hq => not_lt.mp fun h' => absurd (h.lt q h') (not_le.mpr hq)⟩

lemma Near.size {rs rx t : K} (h : Near rs rx t) (t0 : t ≠ 0) (h1 : s rs = s t) : s rx = s t := by
  refine le_antisymm (h.big t0 h1.le) (not_lt.mp fun h2 => ?_)
  -- if the hub ratio is infinitely larger, so is the other one
  have h3 : ∀ k : ℕ, (k : K) * |t| < |rx| := s_lt.mp h2
  have h4 : s rs < s t := s_lt.mpr fun k => by
    have h5 := h3 (k + 1)
    push_cast at h5
    have tp : 0 < |t| := abs_pos.mpr t0
    have key : ((k : K) + 1) * |t| ≤ |rs| := by
      let q1 : ℚ := (k : ℚ) + 1
      have c1 : ((q1 : ℚ) : K) = (k : K) + 1 := by simp [q1]
      have c2 : ((-q1 : ℚ) : K) = -((k : K) + 1) := by push_cast; rw [c1]
      have rx0 : rx ≠ 0 := fun e => by rw [e, abs_zero] at h5; exact absurd h5 (not_lt.mpr (by positivity))
      rcases lt_or_gt_of_ne rx0 with r1 | r1 <;> rcases lt_or_gt_of_ne t0 with hn | hp
      · rw [abs_of_neg r1, abs_of_neg hn] at h5; rw [abs_of_neg hn]
        have := h.symm.lt q1 (by rw [c1]; linarith)
        rw [c1] at this; exact (by linarith : ((k : K) + 1) * -t ≤ -rs).trans (neg_le_abs _)
      · rw [abs_of_neg r1, abs_of_pos hp] at h5; rw [abs_of_pos hp]
        have := h.symm.lt (-q1) (by rw [c2]; linarith)
        rw [c2] at this; exact (by linarith : ((k : K) + 1) * t ≤ -rs).trans (neg_le_abs _)
      · rw [abs_of_pos r1, abs_of_neg hn] at h5; rw [abs_of_neg hn]
        have := h.symm.gt (-q1) (by rw [c2]; linarith)
        rw [c2] at this; exact (by linarith : ((k : K) + 1) * -t ≤ rs).trans (le_abs_self _)
      · rw [abs_of_pos r1, abs_of_pos hp] at h5; rw [abs_of_pos hp]
        have := h.symm.gt q1 (by rw [c1]; linarith)
        rw [c1] at this; exact this.trans (le_abs_self _)
    linarith
  exact absurd h1 h4.ne

variable (Y : Sys)

/-- ratio of two forms at a hub -/
noncomputable def rt (p q : Fin 4 → K) (x : Pt Y.X) : K := Y.vX p x / Y.vX q x
lemma irt (p q) : Int (Y.rt p q) := (Y.iX p).div (Y.iX q)
lemma irtm (p q) : Int fun m => Y.rt p q (Y.pX m) := (Y.irt p q).comp Y.x
lemma irs (p q) : Int fun m => Y.vS p m / Y.vS q m := (Y.iS p).div (Y.iS q)

/-- **not both values are functions of `b`** (up to size) -/
lemma nb_b (p q : Fin 4 → K) {E : Set (Pt Y.M)} (hE : MeasurableSet E) (nz : ∀ m ∈ E, Y.vX q (Y.pX m) ≠ 0)
    (sm : ∀ m ∈ E, Y.mX {x | s (Y.rt p q x) = s (Y.rt p q (Y.pX m))} = 0) {τ : Pt Y.B → K} (hτ : Int τ) :
    ∀ᵐ m ∂Y.mM, m ∈ E → τ (Y.pB m) ≠ 0 → s (Y.vS p m / Y.vS q m) ≠ s (τ (Y.pB m)) := by
  have mE : MeasurableSet (E ∩ {m | s (Y.rt p q (Y.pX m)) = s (τ (Y.pB m))}) := hE.inter (meas_seq (Y.irtm p q) (hτ.comp Y.b))
  have h1 := Y.cls_bx mE (fun b => {x | s (Y.rt p q x) = s (τ b)}) fun m hm b hb => by
    have e : τ (Y.pB m) = τ b := eqv.ev hb hτ
    show s _ = s _; rw [← e]; exact hm.2
  filter_upwards [h1, Y.near p q hτ] with m h2 h3 hm t0 hs
  have h4 : s (Y.rt p q (Y.pX m)) = s (τ (Y.pB m)) := (h3 (nz m hm)).2.size t0 hs
  refine h2 ⟨hm, h4⟩ ?_
  have := sm m hm; rwa [h4] at this

lemma swap_vS (v m) : Y.swap.vS v m = Y.vS v m := add_comm _ _

lemma nb_a (p q : Fin 4 → K) {E : Set (Pt Y.M)} (hE : MeasurableSet E) (nz : ∀ m ∈ E, Y.vX q (Y.pX m) ≠ 0)
    (sm : ∀ m ∈ E, Y.mX {x | s (Y.rt p q x) = s (Y.rt p q (Y.pX m))} = 0) {τ : Pt Y.A → K} (hτ : Int τ) :
    ∀ᵐ m ∂Y.mM, m ∈ E → τ (Y.pA m) ≠ 0 → s (Y.vS p m / Y.vS q m) ≠ s (τ (Y.pA m)) := by
  have := Y.swap.nb_b p q hE nz sm (τ := τ) hτ
  simp only [swap_vS] at this
  exact this

/-- **after step 1**: `p(s) ≈ P(a)`, `q(s) ≈ Q(b)`, all size classes null -/
structure Al (p q : Fin 4 → K) (c d : K) (E : Set (Pt Y.M)) : Prop where
  con : Y.Con E
  nzp : ∀ m ∈ E, Y.vX p (Y.pX m) ≠ 0
  nzq : ∀ m ∈ E, Y.vX q (Y.pX m) ≠ 0
  P : ∀ m ∈ E, ap (Y.vS p m) (Y.vA p (Y.pA m) + c)
  Q : ∀ m ∈ E, ap (Y.vS q m) (Y.vB q (Y.pB m) + d)
  sm : ∀ m ∈ E, Y.mX {x | s (Y.rt p q x) = s (Y.rt p q (Y.pX m))} = 0
  smP : ∀ m ∈ E, Y.mA {a | s (Y.vA p a + c) = s (Y.vA p (Y.pA m) + c)} = 0
  smQ : ∀ m ∈ E, Y.mB {b | s (Y.vB q b + d) = s (Y.vB q (Y.pB m) + d)} = 0

variable {Y}
lemma rt_inv (p q : Fin 4 → K) (x) : Y.rt q p x = (Y.rt p q x)⁻¹ := by unfold rt; rw [inv_div]
lemma s_inv {x y : K} (h : s x = s y) : s x⁻¹ = s y⁻¹ := by
  by_cases hx : x = 0
  · have hy : y = 0 := s_top.mp (by rw [← h, hx]; exact s_top.mpr rfl)
    rw [hx, hy]
  have hy : y ≠ 0 := fun e => hx (s_top.mp (by rw [h, e]; exact s_top.mpr rfl))
  refine (s_mul_eq (z := x * y) (mul_ne_zero hx hy)).mp ?_
  rw [show x⁻¹ * (x * y) = y by field_simp, show y⁻¹ * (x * y) = x by field_simp]; exact h.symm
lemma rt_swap {p q : Fin 4 → K} {x y : Pt Y.X} (h : s (Y.rt q p x) = s (Y.rt q p y)) : s (Y.rt p q x) = s (Y.rt p q y) := by
  rw [rt_inv q p, rt_inv q p]; exact s_inv h

lemma Con.swap {E : Set (Pt Y.M)} (h : Y.Con E) : Y.swap.Con E := ⟨h.mE, h.pos, h.hub, h.b, h.a⟩

lemma Al.swap {p q : Fin 4 → K} {c d : K} {E : Set (Pt Y.M)} (h : Y.Al p q c d E) : Y.swap.Al q p d c E where
  con := h.con.swap
  nzp := h.nzq
  nzq := h.nzp
  P m hm := by rw [swap_vS]; exact h.Q m hm
  Q m hm := by rw [swap_vS]; exact h.P m hm
  sm m hm := by
    exact measure_mono_null (fun x (hx : s (Y.rt q p x) = s (Y.rt q p (Y.pX m))) => (rt_swap hx : s (Y.rt p q x) = s (Y.rt p q (Y.pX m)))) (h.sm m hm)
  smP := h.smQ
  smQ := h.smP

/-- the class of `v/p` at the hub `x` is not null -/
def cl (E : Set (Pt Y.M)) (p v : Fin 4 → K) (x : Pt Y.X) : Prop := Y.mM (E ∩ Y.pX ⁻¹' {x' | ap (Y.rt v p x') (Y.rt v p x)}) ≠ 0

/-- **step 4, one constant only** -/
theorem Al.uniq {p q : Fin 4 → K} {c d : K} {E : Set (Pt Y.M)} (h : Y.Al p q c d E) (v : Fin 4 → K) {x x' : Pt Y.X} (h1 : cl E p v x) (h2 : cl E p v x') :
    ap (Y.rt v p x) (Y.rt v p x') := by
  classical
  set t := Y.rt v p x with ht
  set t' := Y.rt v p x' with ht'
  by_contra hne
  have mT : ∀ t : K, MeasurableSet {y | ap (Y.rt v p y) t} := fun t => meas_ap (Y.irt v p) (Int.const _)
  have hc := h.con.a _ _ (mT t) (mT t') h1 h2
  -- the good members
  let G : K → Set (Pt Y.M) := fun t => (E ∩ Y.pX ⁻¹' {y | ap (Y.rt v p y) t}) ∩ {m | ap (Y.vS v m / Y.vS p m) t}
  have mG : ∀ t, MeasurableSet (G t) := fun t => (h.con.mE.inter (Y.mpX (mT t))).inter (meas_ap (Y.irs v p) (Int.const _))
  have aeG : ∀ t, ∀ᵐ m ∂Y.mM, m ∈ E ∩ Y.pX ⁻¹' {y | ap (Y.rt v p y) t} → m ∈ G t := fun t => by
    filter_upwards [Y.near v p (τ := fun _ => t) (Int.const _)] with m h3 hm
    exact ⟨hm, (h3 (h.nzp m hm.1)).2.symm.ap hm.2⟩
  have fibG : ∀ t, ∀ᵐ a ∂Y.mA, Y.ka a (E ∩ Y.pX ⁻¹' {y | ap (Y.rt v p y) t}) ≠ 0 → Y.ka a (G t) ≠ 0 := fun t => by
    filter_upwards [(fib Y.Z Y.a Y.b Y.cA Y.cB Y.ab Y.cM).ae (aeG t)] with a ha h3 h4
    refine h3 (measure_mono_null (fun m hm => ?_) (measure_union_null h4 (ae_iff.mp ha)))
    by_cases h5 : m ∈ G t
    · exact Or.inl h5
    · exact Or.inr fun h6 => h5 (h6 hm)
  let S : Set (Pt Y.A) := {a | Y.ka a (G t) ≠ 0 ∧ Y.ka a (G t') ≠ 0}
  have mS : MeasurableSet S := ((Y.mka (mG t)) (measurableSet_singleton 0).compl).inter ((Y.mka (mG t')) (measurableSet_singleton 0).compl)
  have hS : Y.mA S ≠ 0 := fun h0 => hc (by
    refine measure_mono_null (t := S ∪ {a | ¬ ((Y.ka a (E ∩ Y.pX ⁻¹' {y | ap (Y.rt v p y) t}) ≠ 0 → Y.ka a (G t) ≠ 0) ∧
      (Y.ka a (E ∩ Y.pX ⁻¹' {y | ap (Y.rt v p y) t'}) ≠ 0 → Y.ka a (G t') ≠ 0))}) (fun a ha => ?_) (measure_union_null h0 (ae_iff.mp ((fibG t).and (fibG t'))))
    by_cases h5 : a ∈ S
    · exact Or.inl h5
    · exact Or.inr fun h6 => h5 ⟨h6.1 ha.1, h6.2 ha.2⟩)
  -- two members with one `a`, twice
  obtain ⟨m0, _, S1, sS1, mS1, hS1, H1⟩ := cherry Y.Z Y.cA Y.cB Y.ab Y.cM (mG t) mS (pos_slice Y.Z Y.cA Y.cB Y.ab Y.cM (mG t) mS hS fun a ha => ha.1)
  obtain ⟨m1, _, S2, sS2, mS2, hS2, H2⟩ := cherry Y.Z Y.cA Y.cB Y.ab Y.cM (mG t') mS1 (pos_slice Y.Z Y.cA Y.cB Y.ab Y.cM (mG t') mS1 hS1 fun a ha => (sS1 ha).2)
  let κ := Y.vB v (Y.pB m0) - Y.vB v (Y.pB m1)
  have key : ∀ a ∈ S2, Y.vA p a + c ≠ 0 ∧ s κ = s ((t - t') * (Y.vA p a + c)) := fun a ha => by
    obtain ⟨m, hm, e1, e2⟩ := H1 a (sS2 ha)
    obtain ⟨m', hm', e1', e2'⟩ := H2 a ha
    have a1 : ∀ w, Y.vA w (Y.pA m) = Y.vA w a := fun w => eqv.ev e1 (Y.iA w)
    have a2 : ∀ w, Y.vA w (Y.pA m') = Y.vA w a := fun w => eqv.ev e1' (Y.iA w)
    have b1 : Y.vB v (Y.pB m) = Y.vB v (Y.pB m0) := eqv.ev e2 (Y.iB v)
    have b2 : Y.vB v (Y.pB m') = Y.vB v (Y.pB m1) := eqv.ev e2' (Y.iB v)
    have P1 := h.P m hm.1.1; have P2 := h.P m' hm'.1.1
    rw [a1] at P1; rw [a2] at P2
    have g1 : ap (Y.vS v m) (t * (Y.vA p a + c)) := by
      have := (show ap (Y.vS v m / Y.vS p m) t from hm.2).mul P1; rwa [div_mul_cancel₀ _ P1.ne'] at this
    have g2 : ap (Y.vS v m') (t' * (Y.vA p a + c)) := by
      have := (show ap (Y.vS v m' / Y.vS p m') t' from hm'.2).mul P2; rwa [div_mul_cancel₀ _ P2.ne'] at this
    have p0 := P1.ne
    refine ⟨p0, ?_⟩
    have l1 : s (t - t') ≤ s t' := not_lt.mp hne
    have l2 : s (t - t') ≤ s t := not_lt.mp fun h3 => hne (ap.symm (show s t < s (t' - t) by rw [s_swap]; exact h3))
    have q1 : s ((t - t') * (Y.vA p a + c)) ≤ s (t * (Y.vA p a + c)) := (s_mul_le p0).mpr l2
    have q2 : s ((t - t') * (Y.vA p a + c)) ≤ s (t' * (Y.vA p a + c)) := (s_mul_le p0).mpr l1
    have eκ : κ = Y.vS v m - Y.vS v m' := by simp only [κ, vS]; rw [a1, a2, b1, b2]; ring
    refine ap.size (show s ((t - t') * (Y.vA p a + c)) < s (κ - (t - t') * (Y.vA p a + c)) from ?_)
    rw [eκ, show Y.vS v m - Y.vS v m' - (t - t') * (Y.vA p a + c) = (Y.vS v m - t * (Y.vA p a + c)) - (Y.vS v m' - t' * (Y.vA p a + c)) by ring]
    exact s_sub' (q1.trans_lt g1) (q2.trans_lt g2)
  obtain ⟨a0, ha0⟩ : S2.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h3 => hS2 (by rw [h3]; exact measure_empty)
  obtain ⟨m, hm, e1, _⟩ := H1 a0 (sS2 ha0)
  have tt : t - t' ≠ 0 := fun h3 => hne (by rw [sub_eq_zero.mp h3]; exact ap.rfl' (fun h4 => by
    have := (show ap (Y.vS v m / Y.vS p m) t from hm.2).ne; exact this ((sub_eq_zero.mp h3).trans h4)))
  refine hS2 (measure_mono_null (fun a ha => ?_) (h.smP m hm.1.1))
  show s (Y.vA p a + c) = s (Y.vA p (Y.pA m) + c)
  have a3 : Y.vA p (Y.pA m) = Y.vA p a0 := eqv.ev e1 (Y.iA p)
  rw [a3]
  have h5 := (key a ha).2.symm.trans (key a0 ha0).2
  rw [mul_comm, mul_comm (t - t')] at h5
  exact (s_mul_eq tt).mp h5

/-- hubs of `E`: a non-null set of hubs carries a non-null set of members -/
lemma Con.hubpos {E : Set (Pt Y.M)} (h : Y.Con E) : ∃ H : Set (Pt Y.X), MeasurableSet H ∧ (∀ m ∈ E, Y.pX m ∈ H) ∧
    ∀ T, MeasurableSet T → Y.mX (T ∩ H) ≠ 0 → Y.mM (E ∩ Y.pX ⁻¹' T) ≠ 0 := by
  obtain ⟨e, e0, he⟩ := h.hub
  refine ⟨{x | e ≤ Y.kx x E}, measurableSet_le measurable_const (Y.mkx h.mE), he, fun T mT hT => ?_⟩
  have := pos_slice Y.Z Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM h.mE (mT.inter (measurableSet_le measurable_const (Y.mkx h.mE))) hT
    fun x hx h3 => e0 (le_antisymm (hx.2.trans_eq h3) (by simp))
  exact fun h0 => this (measure_mono_null (Set.inter_subset_inter_right _ (Set.preimage_mono Set.inter_subset_left)) h0)

/-- a value that is `≈` a function of `a` -/
lemma Al.stepA {p q : Fin 4 → K} {c d : K} {E : Set (Pt Y.M)} (h : Y.Al p q c d E) (v : Fin 4 → K) (f : K) :
    ∀ᵐ m ∂Y.mM, m ∈ E → ap (Y.vS v m) (Y.vA v (Y.pA m) + f) → cl E p v (Y.pX m) := by
  obtain ⟨H, mH, hH, Hp⟩ := h.con.hubpos
  let τ : Pt Y.A → K := fun a => (Y.vA v a + f) / (Y.vA p a + c)
  have hτ : Int τ := ((Y.iA v).add (Int.const _)).div ((Y.iA p).add (Int.const _))
  have mE : MeasurableSet (E ∩ {m | ap (Y.rt v p (Y.pX m)) (τ (Y.pA m))}) := h.con.mE.inter (meas_ap (Y.irtm v p) (hτ.comp Y.a))
  have h1 := Y.cls_ax mE (fun a => {x | ap (Y.rt v p x) (τ a)} ∩ H) fun m hm a ha => by
    have e : τ (Y.pA m) = τ a := eqv.ev ha hτ
    exact ⟨by show ap _ _; rw [← e]; exact hm.2, hH m hm.1⟩
  filter_upwards [h1, Y.near_a v p hτ] with m h2 h3 hm h4
  have h5 : ap (Y.rt v p (Y.pX m)) (τ (Y.pA m)) := (h3 (h.nzp m hm)).2.ap (h4.div (h.P m hm))
  have h6 := Hp _ (meas_ap (Y.irt v p) (Int.const _)) (h2 ⟨hm, h5⟩)
  refine fun h0 => h6 (measure_mono_null (Set.inter_subset_inter_right _ (Set.preimage_mono fun x' (hx' : ap (Y.rt v p x') (τ (Y.pA m))) => ?_)) h0)
  exact hx'.trans h5.symm

/-- **step 3**: every form is a constant times `p` or a constant times `q` -/
theorem Al.step3 {p q : Fin 4 → K} {c d : K} {E : Set (Pt Y.M)} (h : Y.Al p q c d E) (v : Fin 4 → K) (nz : ∀ᵐ m ∂Y.mM, m ∈ E → Y.vX v (Y.pX m) ≠ 0) :
    ∀ᵐ m ∂Y.mM, m ∈ E → cl E p v (Y.pX m) ∨ cl E q v (Y.pX m) := by
  obtain ⟨f, g, k, hl⟩ := Y.lemC v
  have hA := ae_all_iff.mpr fun l => h.stepA v (f l)
  have hB : ∀ᵐ m ∂Y.mM, ∀ l, m ∈ E → ap (Y.vS v m) (Y.vB v (Y.pB m) + g l) → cl E q v (Y.pX m) := ae_all_iff.mpr fun l => by
    have := h.swap.stepA v (g l)
    simp only [swap_vS] at this; exact this
  -- one size: impossible
  obtain ⟨cp, hcp⟩ := Y.quX (Y.irt v p)
  obtain ⟨cq, hcq⟩ := Y.quX (Y.irt v q)
  have hC : ∀ l, ∀ᵐ m ∂Y.mM, m ∈ E → k l ≠ 0 → s (Y.vS v m) = s (k l) → (∃ i, s (Y.rt v p (Y.pX m)) = s (cp i)) ∧ ∃ i, s (Y.rt v q (Y.pX m)) = s (cq i) := fun l => by
    let τ : Pt Y.A → K := fun a => k l / (Y.vA p a + c)
    have hτ : Int τ := (Int.const _).div ((Y.iA p).add (Int.const _))
    let σ : Pt Y.B → K := fun b => k l / (Y.vB q b + d)
    have hσ : Int σ := (Int.const _).div ((Y.iB q).add (Int.const _))
    have m1 : MeasurableSet (E ∩ {m | s (Y.rt v p (Y.pX m)) = s (τ (Y.pA m))}) := h.con.mE.inter (meas_seq (Y.irtm v p) (hτ.comp Y.a))
    have m2 : MeasurableSet (E ∩ {m | s (Y.rt v q (Y.pX m)) = s (σ (Y.pB m))}) := h.con.mE.inter (meas_seq (Y.irtm v q) (hσ.comp Y.b))
    have h1 := Y.cls_ax m1 (fun a => {x | s (Y.rt v p x) = s (τ a)}) fun m hm a ha => by
      have e : τ (Y.pA m) = τ a := eqv.ev ha hτ
      show s _ = s _; rw [← e]; exact hm.2
    have h2 := Y.cls_bx m2 (fun a => {x | s (Y.rt v q x) = s (σ a)}) fun m hm a ha => by
      have e : σ (Y.pB m) = σ a := eqv.ev ha hσ
      show s _ = s _; rw [← e]; exact hm.2
    filter_upwards [h1, h2, Y.near_a v p hτ, Y.near v q hσ] with m h3 h4 h5 h6 hm k0 hs
    have P0 := (h.P m hm).ne; have Q0 := (h.Q m hm).ne
    have t0 : τ (Y.pA m) ≠ 0 := div_ne_zero k0 P0
    have u0 : σ (Y.pB m) ≠ 0 := div_ne_zero k0 Q0
    have e1 : s (Y.rt v p (Y.pX m)) = s (τ (Y.pA m)) := (h5 (h.nzp m hm)).2.size t0 (by simp only [τ]; rw [s_div, s_div, hs, (h.P m hm).size])
    have e2 : s (Y.rt v q (Y.pX m)) = s (σ (Y.pB m)) := (h6 (h.nzq m hm)).2.size u0 (by simp only [σ]; rw [s_div, s_div, hs, (h.Q m hm).size])
    obtain ⟨i, hi⟩ := hcp.shell 0 (t := s (τ (Y.pA m))) (fun h7 => t0 (s_top.mp h7)) (by simp only [sub_zero]; exact h3 ⟨hm, e1⟩)
    obtain ⟨j, hj⟩ := hcq.shell 0 (t := s (σ (Y.pB m))) (fun h7 => u0 (s_top.mp h7)) (by simp only [sub_zero]; exact h4 ⟨hm, e2⟩)
    rw [sub_zero] at hi hj
    exact ⟨⟨i, e1.trans hi.symm⟩, ⟨j, e2.trans hj.symm⟩⟩
  have hD : ∀ i j, ∀ᵐ m ∂Y.mM, m ∈ E → s (Y.rt p q (Y.pX m)) ≠ s (cq j / cp i) := fun i j => by
    by_cases hex : ∃ m0 ∈ E, s (Y.rt p q (Y.pX m0)) = s (cq j / cp i)
    · obtain ⟨m0, h0, h1⟩ := hex
      have := Y.pull_x0 (h.sm m0 h0)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m h2 _ h3
      exact h2 (h3.trans h1.symm)
    · push Not at hex
      exact ae_of_all _ fun m hm => hex m hm
  filter_upwards [hl, hA, hB, ae_all_iff.mpr hC, ae_all_iff.mpr fun i => ae_all_iff.mpr (hD i), nz, Y.sgn' v] with m h1 h2 h3 h4 h5 h6 h7 hm
  have v0 := h6 hm
  have s0 : Y.vS v m ≠ 0 := by
    rcases lt_or_gt_of_ne v0 with h8 | h8
    · exact (h7.2 h8).ne
    · exact (h7.1 h8).ne'
  rcases h1 s0 with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩
  · exact Or.inl (h2 l hm hl)
  · exact Or.inr (h3 l hm hl)
  · exfalso
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h4 l hm (fun h8 => s0 (s_top.mp (by rw [hl, h8]; exact s_top.mpr rfl))) hl
    refine h5 i j hm ?_
    rw [s_div, ← hi, ← hj, ← s_div]
    congr 1
    unfold rt
    have := h.nzp m hm; have := h.nzq m hm
    field_simp
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.Al.step3
