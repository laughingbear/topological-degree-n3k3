import Bend.LemC

/-!
# P1080, section 5: choice of the hubs (in place of the entropies), two members with the same `a`
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- measurable sets do not see changes on a set of indices outside `U` -/
lemma meas_inv {A : ℕ → Type} {T : Set (Pt A)} (hT : MeasurableSet T) {a a' : Pt A} (h : eqv a a') : a ∈ T ↔ a' ∈ T := by
  induction T, hT using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    obtain ⟨S, rfl⟩ := ht
    rw [mem_int, mem_int]
    exact eventually_congr (h.mono fun n hn => by rw [hn])
  | empty => simp
  | compl t _ ih => simp only [Set.mem_compl_iff, ih]
  | iUnion f _ ih => simp only [Set.mem_iUnion, ih]

lemma null_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : α → Prop} (h : ∀ᵐ m ∂μ, P m) {E : Set α} (hE : ∀ m ∈ E, ¬ P m) : μ E = 0 := measure_mono_null (show E ⊆ {a | ¬ P a} from fun m hm => hE m hm) (ae_iff.mp h)
lemma eqv.symm {A : ℕ → Type} {a a' : Pt A} (h : eqv a a') : eqv a' a := h.mono fun _ hn => hn.symm
lemma eqv.trans {A : ℕ → Type} {a a' a'' : Pt A} (h : eqv a a') (h' : eqv a' a'') : eqv a a'' := by filter_upwards [h, h'] with n h1 h2 using h1.trans h2
lemma meas_eqv {A M : ℕ → Type} (φ φ' : ∀ n, M n → A n) : MeasurableSet {m : Pt M | eqv (mp φ m) (mp φ' m)} := meas_int fun n => {m | φ n m = φ' n m}

section
variable (Z : Size) {A B M : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)] [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
variable {π : ∀ n, M n → A n} {ψ : ∀ n, M n → B n} (hA : ∀ n, Fintype.card (A n) ≤ Z.N n) (hB : ∀ n, Fintype.card (B n) ≤ Z.N n)
  (inj : ∀ n m m', π n m = π n m' → ψ n m = ψ n m' → m = m') (hM : ∀ n, Fintype.card (M n) ≤ Z.N n * Z.N n)

include hB inj in
lemma pull_le (T : Set (Pt A)) : loeb (uniM Z hM) (mp π ⁻¹' T) ≤ loeb (uni Z hA) T := by
  classical
  refine loeb_push_le π (fun n a => ?_) T
  have p : (0 : ℝ) < Z.N n := by exact_mod_cast Z.pos n
  simp only [push, uniM, uni]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) p, one_mul]
  have : #(univ.filter fun m => π n m = a) ≤ Fintype.card (B n) := card_le_card_of_injOn (ψ n) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' h =>
    inj n m m' ((mem_filter.mp hm).2.trans (mem_filter.mp hm').2.symm) h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this.trans (hB n)) p.le

/-- positive on the slices of a non-null set: not null -/
lemma pos_slice {E : Set (Pt M)} (hE : MeasurableSet E) {S : Set (Pt A)} (hS : MeasurableSet S) (h0 : loeb (uni Z hA) S ≠ 0)
    (h : ∀ a ∈ S, loeb ((fib Z π ψ hA hB inj hM).at a) E ≠ 0) : loeb (uniM Z hM) (E ∩ mp π ⁻¹' S) ≠ 0 := fun hc => by
  have := ((fib Z π ψ hA hB inj hM).null (hE.inter (meas_mp π hS))).mp hc
  refine h0 (measure_mono_null (t := {a | ¬ loeb ((fib Z π ψ hA hB inj hM).at a) (E ∩ mp π ⁻¹' S) = 0}) (fun a ha hz => ?_) (ae_iff.mp this))
  refine h a ha (measure_mono_null (fun m hm => ?_) (measure_union_null hz (fib_supp Z hA hB inj hM a)))
  by_cases e : ∀ᶠ n in (U : Filter ℕ), π n (m n) = a n
  · exact Or.inl ⟨hm, (meas_inv hS (a := mp π m) (a' := a) e).mpr ha⟩
  · exact Or.inr e

include hA hB inj in
/-- **many members with one second corner** -/
lemma cherry {E : Set (Pt M)} (hE : MeasurableSet E) {S : Set (Pt A)} (hS : MeasurableSet S) (h0 : loeb (uniM Z hM) (E ∩ mp π ⁻¹' S) ≠ 0) :
    ∃ m0 ∈ E, ∃ S1 ⊆ S, MeasurableSet S1 ∧ loeb (uni Z hA) S1 ≠ 0 ∧ ∀ a ∈ S1, ∃ m ∈ E, eqv (mp π m) a ∧ eqv (mp ψ m) (mp ψ m0) := by
  classical
  have mE := hE.inter (meas_mp π hS)
  have inj' : ∀ n m m', ψ n m = ψ n m' → π n m = π n m' → m = m' := fun n m m' h h' => inj n m m' h' h
  obtain ⟨m0, hm0, h1⟩ : ∃ m0 ∈ E ∩ mp π ⁻¹' S, loeb ((fib Z ψ π hB hA inj' hM).at (mp ψ m0)) (E ∩ mp π ⁻¹' S) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (null_ae (fib_pos Z hB hA inj' hM mE) fun m hm h => h hm (hc m hm))
  let σ : ∀ n, A n → M n := fun n a => if h : ∃ m, π n m = a ∧ ψ n m = ψ n (m0 n) then h.choose else Classical.arbitrary _
  let S1 : Set (Pt A) := {a | a ∈ S ∧ mp σ a ∈ E ∧ eqv (mp π (mp σ a)) a ∧ eqv (mp ψ (mp σ a)) (mp ψ m0)}
  have mS1 : MeasurableSet S1 := by
    show MeasurableSet (S ∩ (mp σ ⁻¹' E ∩ ({a | eqv (mp π (mp σ a)) a} ∩ {a | eqv (mp ψ (mp σ a)) (mp ψ m0)})))
    refine hS.inter ((meas_mp σ hE).inter (MeasurableSet.inter ?_ ?_))
    · exact meas_int fun n => {a | π n (σ n a) = a}
    · exact meas_int fun n => {a | ψ n (σ n a) = ψ n (m0 n)}
  refine ⟨m0, hm0.1, S1, fun a ha => ha.1, mS1, fun hz => h1 ?_, fun a ha => ⟨_, ha.2.1, ha.2.2⟩⟩
  have h2 := (fib_le Z hB hA inj' hM (mp ψ m0) S1).trans_eq hz
  refine measure_mono_null (fun m hm => ?_) (measure_union_null (nonpos_iff_eq_zero.mp h2) (fib_supp Z hB hA inj' hM (mp ψ m0)))
  by_cases e : ∀ᶠ n in (U : Filter ℕ), ψ n (m n) = mp ψ m0 n
  · left
    have key : eqv (mp σ (mp π m)) m := by
      filter_upwards [e] with n hn
      have h : ∃ m', π n m' = π n (m n) ∧ ψ n m' = ψ n (m0 n) := ⟨m n, rfl, hn⟩
      show σ n (π n (m n)) = m n
      simp only [σ]
      rw [dif_pos h]
      exact inj n _ _ h.choose_spec.1 (h.choose_spec.2.trans hn.symm)
    refine ⟨hm.2, (meas_inv hE key).mpr hm.1, ?_, ?_⟩
    · exact key.mono fun n hn => by show π n (mp σ (mp π m) n) = π n (m n); rw [hn]
    · filter_upwards [key, e] with n h3 h4
      show ψ n (mp σ (mp π m) n) = ψ n (m0 n); rw [h3]; exact h4
  · exact Or.inr e
end

namespace Sys
variable (Y : Sys)

lemma pull_x {P : Pt Y.X → Prop} (h : ∀ᵐ x ∂Y.mX, P x) : ∀ᵐ m ∂Y.mM, P (Y.pX m) :=
  nonpos_iff_eq_zero.mp ((pull_le Y.Z (π := Y.x) (ψ := Y.a) Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM _).trans_eq h)
lemma pull_x0 {T : Set (Pt Y.X)} (h : Y.mX T = 0) : Y.mM (Y.pX ⁻¹' T) = 0 :=
  nonpos_iff_eq_zero.mp ((pull_le Y.Z (π := Y.x) (ψ := Y.a) Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM _).trans_eq h)

lemma mpX : Measurable Y.pX := meas_mp _
lemma mpA : Measurable Y.pA := meas_mp _
lemma mpB : Measurable Y.pB := meas_mp _
lemma mka {E : Set (Pt Y.M)} (hE : MeasurableSet E) : Measurable fun a => Y.ka a E := ((fib Y.Z Y.a Y.b Y.cA Y.cB Y.ab Y.cM).fub hE).1
lemma mkb {E : Set (Pt Y.M)} (hE : MeasurableSet E) : Measurable fun a => Y.kb a E := ((fib Y.Z Y.b Y.a Y.cB Y.cA _ Y.cM).fub hE).1
lemma mkx {E : Set (Pt Y.M)} (hE : MeasurableSet E) : Measurable fun a => Y.kx a E := ((fib Y.Z Y.x Y.a Y.cX Y.cA _ Y.cM).fub hE).1

/-- a set of members in which every hub has many members, and any two sets of hubs have common `a` and common `b` -/
structure Con (E : Set (Pt Y.M)) : Prop where
  mE : MeasurableSet E
  pos : Y.mM E ≠ 0
  hub : ∃ e : ℝ≥0∞, e ≠ 0 ∧ ∀ m ∈ E, e ≤ Y.kx (Y.pX m) E
  a : ∀ T1 T2 : Set (Pt Y.X), MeasurableSet T1 → MeasurableSet T2 → Y.mM (E ∩ Y.pX ⁻¹' T1) ≠ 0 → Y.mM (E ∩ Y.pX ⁻¹' T2) ≠ 0 →
    Y.mA {a | Y.ka a (E ∩ Y.pX ⁻¹' T1) ≠ 0 ∧ Y.ka a (E ∩ Y.pX ⁻¹' T2) ≠ 0} ≠ 0
  b : ∀ T1 T2 : Set (Pt Y.X), MeasurableSet T1 → MeasurableSet T2 → Y.mM (E ∩ Y.pX ⁻¹' T1) ≠ 0 → Y.mM (E ∩ Y.pX ⁻¹' T2) ≠ 0 →
    Y.mB {a | Y.kb a (E ∩ Y.pX ⁻¹' T1) ≠ 0 ∧ Y.kb a (E ∩ Y.pX ⁻¹' T2) ≠ 0} ≠ 0

/-- the `a` used by the members in `E` -/
def used (E : Set (Pt Y.M)) : Set (Pt Y.A) := {a | Y.ka a E ≠ 0}
lemma mused {E : Set (Pt Y.M)} (hE : MeasurableSet E) : MeasurableSet (Y.used E) := (Y.mka hE) (measurableSet_singleton 0).compl

/-- a set of members with full hubs uses many `a` -/
lemma used_ge {E : Set (Pt Y.M)} (hE : MeasurableSet E) {e : ℝ≥0∞} (hub : ∀ m ∈ E, e ≤ Y.kx (Y.pX m) E) {T : Set (Pt Y.X)} (hT : MeasurableSet T)
    (h0 : Y.mM (E ∩ Y.pX ⁻¹' T) ≠ 0) : e ≤ Y.mA (Y.used (E ∩ Y.pX ⁻¹' T)) := by
  have mE := hE.inter (Y.mpX hT)
  have h1 : ∀ᵐ m ∂Y.mM, m ∈ E ∩ Y.pX ⁻¹' T → Y.pA m ∈ Y.used (E ∩ Y.pX ⁻¹' T) := fib_pos Y.Z Y.cA Y.cB Y.ab Y.cM mE
  have h2 := Y.pull_x ((fib Y.Z Y.x Y.a Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM).ae h1)
  obtain ⟨m, hm, h3⟩ : ∃ m ∈ E ∩ Y.pX ⁻¹' T, ∀ᵐ m' ∂(Y.kx (Y.pX m)), m' ∈ E ∩ Y.pX ⁻¹' T → Y.pA m' ∈ Y.used (E ∩ Y.pX ⁻¹' T) := by
    by_contra hc
    exact h0 (null_ae h2 fun m hm h => hc ⟨m, hm, h⟩)
  refine (hub m hm.1).trans (le_trans ?_ (fib_le Y.Z Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM (Y.pX m) _))
  refine measure_mono_ae ?_
  filter_upwards [h3, fib_supp Y.Z Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM (Y.pX m)] with m' h4 h5 h6
  exact h4 ⟨h6, (meas_inv hT (a := Y.pX m') (a' := Y.pX m) h5).mpr hm.2⟩

/-- **choice of the hubs** -/
theorem choose_hubs {E : Set (Pt Y.M)} (hE : MeasurableSet E) (h0 : Y.mM E ≠ 0) : ∃ E' ⊆ E, Y.Con E' := by
  classical
  -- hubs with many members
  let E2 : ℕ → Set (Pt Y.M) := fun k => {m | m ∈ E ∧ ((k : ℝ≥0∞) + 1)⁻¹ ≤ Y.kx (Y.pX m) E}
  have mE2 : ∀ k, MeasurableSet (E2 k) := fun k => hE.inter (measurableSet_le measurable_const ((Y.mkx hE).comp Y.mpX))
  obtain ⟨k, hk⟩ : ∃ k, Y.mM (E2 k) ≠ 0 := by
    by_contra hc; push Not at hc
    refine h0 (measure_mono_null (fun m hm => ?_) (measure_union_null (measure_iUnion_null hc)
      (ae_iff.mp (fib_pos Y.Z Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM hE))))
    by_cases h : Y.kx (Y.pX m) E = 0
    · exact Or.inr fun h' => h' hm h
    · left
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt h
      refine Set.mem_iUnion.mpr ⟨k, hm, le_trans (ENNReal.inv_le_inv.mpr le_self_add) hk.le⟩
  set e : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹ with he
  have e0 : e ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
  have hub2 : ∀ m ∈ E2 k, e ≤ Y.kx (Y.pX m) (E2 k) := fun m hm => by
    refine hm.2.trans (measure_mono_ae ?_)
    filter_upwards [fib_supp Y.Z Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM (Y.pX m)] with m' h1 h2
    refine ⟨h2, ?_⟩
    have : Y.kx (Y.pX m') = Y.kx (Y.pX m) := fib_congr Y.Z Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM h1
    rw [this]; exact hm.2
  let Φ : Set (Pt Y.X) → ℝ≥0∞ := fun T => Y.mA (Y.used (E2 k ∩ Y.pX ⁻¹' T)) + Y.mB (Y.swap.used (E2 k ∩ Y.pX ⁻¹' T))
  let I : ℝ≥0∞ := ⨅ T : {T : Set (Pt Y.X) // MeasurableSet T ∧ Y.mM (E2 k ∩ Y.pX ⁻¹' T) ≠ 0}, Φ T
  have Ifin : I ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := Φ Set.univ) (by simp only [Φ]; finiteness) ?_
    exact iInf_le (fun T : {T : Set (Pt Y.X) // MeasurableSet T ∧ Y.mM (E2 k ∩ Y.pX ⁻¹' T) ≠ 0} => Φ T) ⟨Set.univ, MeasurableSet.univ, by simpa using hk⟩
  obtain ⟨⟨T0, mT0, hT0⟩, hI⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right Ifin e0)
  have hI : Φ T0 < I + e := hI
  have mE' := (mE2 k).inter (Y.mpX mT0)
  have eq : ∀ T, E2 k ∩ Y.pX ⁻¹' T0 ∩ Y.pX ⁻¹' T = E2 k ∩ Y.pX ⁻¹' (T0 ∩ T) := fun T => by rw [Set.inter_assoc, ← Set.preimage_inter]
  have umono : ∀ (Y : Sys) (E E' : Set (Pt Y.M)), E ⊆ E' → Y.used E ⊆ Y.used E' := fun Y E E' h a ha h0 => ha (measure_mono_null h h0)
  -- one group cannot be split
  have split : ∀ (Y' : Sys) (E' E1 E1' : Set (Pt Y'.M)), MeasurableSet E1 → MeasurableSet E1' → E1 ⊆ E' → E1' ⊆ E' → e ≤ Y'.mA (Y'.used E1') →
      Y'.mA {a | Y'.ka a E1 ≠ 0 ∧ Y'.ka a E1' ≠ 0} = 0 → Y'.mA (Y'.used E1) + e ≤ Y'.mA (Y'.used E') := fun Y' E' E1 E1' m1 m2 s1 s2 h3 h4 => by
    calc _ ≤ Y'.mA (Y'.used E1) + Y'.mA (Y'.used E1') := by gcongr
      _ = Y'.mA (Y'.used E1 ∪ Y'.used E1') := (measure_union₀ (Y'.mused m2).nullMeasurableSet (show AEDisjoint _ (Y'.used E1) (Y'.used E1') from h4)).symm
      _ ≤ _ := measure_mono (Set.union_subset (umono _ _ _ s1) (umono _ _ _ s2))
  have low : ∀ T, MeasurableSet T → Y.mM (E2 k ∩ Y.pX ⁻¹' (T0 ∩ T)) ≠ 0 → I ≤ Φ (T0 ∩ T) := fun T hT h =>
    iInf_le (fun T : {T : Set (Pt Y.X) // MeasurableSet T ∧ Y.mM (E2 k ∩ Y.pX ⁻¹' T) ≠ 0} => Φ T) ⟨T0 ∩ T, mT0.inter hT, h⟩
  refine ⟨E2 k ∩ Y.pX ⁻¹' T0, fun m hm => hm.1.1, mE', hT0, ⟨e, e0, fun m hm => ?_⟩, fun T1 T2 m1 m2 h1 h2 hc => ?_, fun T1 T2 m1 m2 h1 h2 hc => ?_⟩
  · refine (hub2 m hm.1).trans (measure_mono_ae ?_)
    filter_upwards [fib_supp Y.Z Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM (Y.pX m)] with m' h1 h2
    exact ⟨h2, (meas_inv mT0 (a := Y.pX m') (a' := Y.pX m) h1).mpr hm.2⟩
  · rw [eq] at h1 h2; rw [eq, eq] at hc
    have := split Y (E2 k ∩ Y.pX ⁻¹' T0) _ _ ((mE2 k).inter (Y.mpX (mT0.inter m1))) ((mE2 k).inter (Y.mpX (mT0.inter m2)))
      (fun m hm => ⟨hm.1, hm.2.1⟩) (fun m hm => ⟨hm.1, hm.2.1⟩) (Y.used_ge (mE2 k) hub2 (mT0.inter m2) h2) hc
    refine absurd hI (not_lt.mpr ?_)
    calc I + e ≤ Φ (T0 ∩ T1) + e := by gcongr; exact low T1 m1 h1
      _ = (Y.mA (Y.used (E2 k ∩ Y.pX ⁻¹' (T0 ∩ T1))) + e) + Y.mB (Y.swap.used (E2 k ∩ Y.pX ⁻¹' (T0 ∩ T1))) := by simp only [Φ]; ring
      _ ≤ _ := add_le_add this (measure_mono (umono Y.swap (E2 k ∩ Y.pX ⁻¹' (T0 ∩ T1)) (E2 k ∩ Y.pX ⁻¹' T0) fun m hm => ⟨hm.1, hm.2.1⟩))
  · rw [eq] at h1 h2; rw [eq, eq] at hc
    have hub3 : ∀ m ∈ E2 k, e ≤ Y.swap.kx (Y.pX m) (E2 k) := fun m hm => by
      -- the slice over a hub does not depend on the second projection
      exact hub2 m hm
    have := split Y.swap (E2 k ∩ Y.pX ⁻¹' T0) _ _ ((mE2 k).inter (Y.mpX (mT0.inter m1))) ((mE2 k).inter (Y.mpX (mT0.inter m2)))
      (fun m hm => ⟨hm.1, hm.2.1⟩) (fun m hm => ⟨hm.1, hm.2.1⟩) (Y.swap.used_ge (mE2 k) hub3 (mT0.inter m2) h2) hc
    refine absurd hI (not_lt.mpr ?_)
    calc I + e ≤ Φ (T0 ∩ T1) + e := by gcongr; exact low T1 m1 h1
      _ = Y.mA (Y.used (E2 k ∩ Y.pX ⁻¹' (T0 ∩ T1))) + (Y.mB (Y.swap.used (E2 k ∩ Y.pX ⁻¹' (T0 ∩ T1))) + e) := by simp only [Φ]; ring
      _ ≤ _ := add_le_add (measure_mono (umono Y (E2 k ∩ Y.pX ⁻¹' (T0 ∩ T1)) (E2 k ∩ Y.pX ⁻¹' T0) fun m hm => ⟨hm.1, hm.2.1⟩)) this
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.choose_hubs
