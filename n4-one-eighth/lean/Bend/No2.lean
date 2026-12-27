import Bend.Fin2

/-!
# P1099: no non-null set of members in the normal form
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Two
variable {Y : Two}

/-- the `a` that are seen from `x` and `b`, far down for the form `y`; the `b` that are seen from `x` and `a`, far up -/
def SA (Y : Two) (S : ∀ n, Set (Y.M n)) (y : Fin 5 → K) (lam : K) (x : Pt Y.X) (b : Pt Y.B) : Set (Pt Y.A) :=
  {a' | pr x a' ∈ int (Y.Exa S) ∧ pr a' b ∈ int (Y.Eab S)} ∩ ({a' | |Y.a2 a'| ≤ Y.τ} ∩ {a' | s lam ≤ s (Y.fa y a')})
def SB (Y : Two) (S : ∀ n, Set (Y.M n)) (y : Fin 5 → K) (lam : K) (x : Pt Y.X) (a : Pt Y.A) : Set (Pt Y.B) :=
  {b' | pr x b' ∈ int (Y.Exb S) ∧ pr a b' ∈ int (Y.Eab S)} ∩ ({b' | |Y.b1 b'| ≤ Y.ε} ∩ (Y.NB y ∩ {b' | s (Y.fb y b') < s (Y.ε * lam)}))

set_option maxHeartbeats 1000000 in
/-- **almost no triangle** has both many `a` far down and many `b` far up -/
theorem half {S : ∀ n, Set (Y.M n)} {y h : Fin 5 → K} (G0 : Y.G.Nonempty) (hS : ∀ᵐ m ∂Y.mM, m ∈ int S → m ∈ Y.G ∧ Y.pA m ∈ Y.NA y ∧ Y.pB m ∈ Y.NB y)
    (nd : ∀ b b' a0, ¬ eqv b b' → Y.ND (Y.LT y h b b' a0)) (lam : K) :
    loeb (prW (uni Y.Z Y.cX) (prW (uni Y.Z Y.cA) (uni Y.Z Y.cB))) {z | z ∈ int (Y.Tr S) ∧ Y.mA (Y.SA S y lam (q1 z) (q2 (q2 z))) ≠ 0 ∧ Y.mB (Y.SB S y lam (q1 z) (q1 (q2 z))) ≠ 0} = 0 := by
  classical
  set uA := uni Y.Z Y.cA; set uB := uni Y.Z Y.cB; set uX := uni Y.Z Y.cX
  have te : s (1 : K) < s (Y.τ * Y.ε) := by
    obtain ⟨m, hm⟩ := G0
    have h1 := Y.tτ m hm; have h2 := Y.tε m hm
    refine h2.trans ?_
    rw [mul_comm, s_mul_lt Y.ε0.ne']; exact h1
  let C : ℕ → Type := fun n => (Y.B n × Y.B n) × Y.A n
  let Q : ℕ → Type := fun n => Y.X n × (Y.A n × Y.B n)
  let P : ℕ → Type := fun n => C n × Q n
  let wC := prW (prW uB uB) uA
  let wQ := prW uX (prW uA uB)
  -- the sets with parameters
  let MA : Set (Pt fun n => P n × Y.A n) := {q | pr (q1 (q2 (q1 q))) (q2 q) ∈ int (Y.Exa S) ∧ pr (q2 q) (q2 (q2 (q2 (q1 q)))) ∈ int (Y.Eab S)} ∩ ({q | |Y.a2 (q2 q)| ≤ Y.τ} ∩ {q | s lam ≤ s (Y.fa y (q2 q))})
  let MB : Set (Pt fun n => P n × Y.B n) := {q | pr (q1 (q2 (q1 q))) (q2 q) ∈ int (Y.Exb S) ∧ pr (q1 (q2 (q2 (q1 q)))) (q2 q) ∈ int (Y.Eab S)} ∩ ({q | |Y.b1 (q2 q)| ≤ Y.ε} ∩ ({q | q2 q ∈ Y.NB y} ∩ {q | s (Y.fb y (q2 q)) < s (Y.ε * lam)}))
  have mMA : MeasurableSet MA := ((meas_mp (fun n (q : P n × Y.A n) => (q.1.2.1, q.2)) (meas_int (Y.Exa S))).inter (meas_mp (fun n (q : P n × Y.A n) => (q.2, q.1.2.2.2)) (meas_int (Y.Eab S)))).inter
    ((meas_le ((Y.ia _).comp (fun n (q : P n × Y.A n) => q.2)).abs (Int.const _)).inter (meas_sle (Int.const _) ((Y.ia y).comp (fun n (q : P n × Y.A n) => q.2))))
  have mMB : MeasurableSet MB := ((meas_mp (fun n (q : P n × Y.B n) => (q.1.2.1, q.2)) (meas_int (Y.Exb S))).inter (meas_mp (fun n (q : P n × Y.B n) => (q.1.2.2.1, q.2)) (meas_int (Y.Eab S)))).inter
    ((meas_le ((Y.ib _).comp (fun n (q : P n × Y.B n) => q.2)).abs (Int.const _)).inter ((mq2 (mNB y)).inter (meas_slt ((Y.ib y).comp (fun n (q : P n × Y.B n) => q.2)) (Int.const _))))
  let GA : (Pt fun n => P n × Y.A n) → K := fun q => dt (Y.vB y h (q1 (q1 (q1 (q1 q))))) (Y.vB y h (q2 (q1 (q1 (q1 q))))) (Y.vA y h (q2 (q1 (q1 q)))) (Y.vA y h (q2 q))
  let GB : (Pt fun n => P n × Y.B n) → K := fun q => dt (Y.vB y h (q1 (q1 (q1 (q1 q))))) (Y.vB y h (q2 (q1 (q1 (q1 q))))) (Y.vA y h (q2 (q1 (q1 q)))) (Y.vB y h (q2 q))
  have iGA : Int GA := i4d (i4B (fun n (q : P n × Y.A n) => q.1.1.1.1)) (i4B (fun n (q : P n × Y.A n) => q.1.1.1.2)) (i4A (fun n (q : P n × Y.A n) => q.1.1.2)) (i4A (fun n (q : P n × Y.A n) => q.2))
  have iGB : Int GB := i4d (i4B (fun n (q : P n × Y.B n) => q.1.1.1.1)) (i4B (fun n (q : P n × Y.B n) => q.1.1.1.2)) (i4A (fun n (q : P n × Y.B n) => q.1.1.2)) (i4B (fun n (q : P n × Y.B n) => q.2))
  let φ : ∀ n, (P n × Y.A n) × Y.A n → P n × Y.A n := fun n q => (q.1.1, q.2)
  let EA : Set (Pt fun n => (P n × Y.A n) × Y.A n) := {q | q1 q ∈ MA → mp φ q ∈ MA → ap (GA (q1 q)) (GA (mp φ q))}
  have mEA : MeasurableSet EA := (mq1 mMA).imp ((meas_mp φ mMA).imp (meas_ap (iGA.comp (fun n (q : (P n × Y.A n) × Y.A n) => q.1)) (iGA.comp φ)))
  let AL : Set (Pt P) := {p | ∀ᵐ a ∂(loeb uA), pr p a ∈ {r : Pt fun n => P n × Y.A n | ∀ᵐ a' ∂(loeb uA), pr r a' ∈ EA}}
  let BL : Set (Pt P) := {p | ∀ᵐ u ∂(loeb uB), pr p u ∈ {r : Pt fun n => P n × Y.B n | ∀ᵐ u' ∂(loeb uB), pr r u' ∈ CS uB MB GB (Y.fb y)}}
  let GD : Set (Pt P) := {p | q2 p ∈ int (Y.Tr S) → p ∈ AL ∪ BL}
  have mGD : MeasurableSet GD := (mq2 (meas_int _)).imp ((mae uA (mae uA mEA)).union (mae uB (mae uB (mCS uB mMB iGB (Y.ib y)))))
  have eAL : ∀ T z, pr T z ∈ AL ↔ Y.Al y h (Y.SA S y lam (q1 z) (q2 (q2 z))) (q1 (q1 T)) (q2 (q1 T)) (q2 T) := fun T z => by
    simp only [Al, fa_LT]; exact Iff.rfl
  have eBL : ∀ T z, pr T z ∈ BL ↔ Y.Bl y h (Y.SB S y lam (q1 z) (q1 (q2 z))) (q1 (q1 T)) (q2 (q1 T)) (q2 T) := fun T z => by
    have e : Y.fb (Y.LT y h (q1 (q1 T)) (q2 (q1 T)) (q2 T)) = fun b => GB (pr (pr T z) b) := funext fun b => Y.fb_LT y h _ _ _ _
    simp only [Bl]; rw [e]; exact Iff.rfl
  -- for each form
  have each : ∀ T : Pt C, ¬ eqv (q1 (q1 T)) (q2 (q1 T)) → ∀ᵐ z ∂(loeb wQ), pr T z ∈ GD := fun T hT => by
    have mT : MeasurableSet {z : Pt Q | pr T z ∈ GD} := meas_pr1 T mGD
    refine (ae_pr uX (prW uA uB) mT).mp ?_
    filter_upwards [five (nd _ _ (q2 T) hT) hS] with x h1
    have mT2 : MeasurableSet {p : Pt fun n => Y.A n × Y.B n | pr x p ∈ {z : Pt Q | pr T z ∈ GD}} := meas_pr1 x mT
    refine (ae_pr uA uB mT2).mp ?_
    filter_upwards [h1] with a h2
    filter_upwards [h2] with b h3 hz
    have h4 := h3 (hz.mono fun n hn => hn.1) (hz.mono fun n hn => hn.2.1) (hz.mono fun n hn => hn.2.2)
    have key := cls_of (μA := Y.mA) (μB := Y.mB) (WA := Y.SA S y lam x b) (WB := Y.SB S y lam x a) (p := Y.a2) (q := Y.b1) (yA := Y.fa y) (yB := Y.fb y)
      (vA := Y.fa (Y.LT y h (q1 (q1 T)) (q2 (q1 T)) (q2 T))) (vB := Y.fb (Y.LT y h (q1 (q1 T)) (q2 (q1 T)) (q2 T))) (lam := lam) Y.ε0.ne' te
      (fun a' ha => ha.2.1) (fun a' ha => ha.2.2) (fun b' hb => hb.2.1) (fun b' hb => hb.2.2.2) (fun b' hb => measure_mono_null Set.inter_subset_right hb.2.2.1)
      (fun δ δ0 => by
        obtain ⟨k, l, c, c0, g1, g2⟩ := h4 δ δ0
        exact ⟨k, l, c, c0, (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)).trans g1, (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)).trans g2⟩)
    rcases key with h5 | h5
    · exact Or.inl ((eAL T (pr x (pr a b))).mpr h5)
    · exact Or.inr ((eBL T (pr x (pr a b))).mpr h5)
  have nT : ∀ᵐ T ∂(loeb wC), ¬ eqv (q1 (q1 T)) (q2 (q1 T)) := by
    have m1 : MeasurableSet {T : Pt C | ¬ eqv (q1 (q1 T)) (q2 (q1 T))} := (meas_eqv (fun n (q : C n) => q.1.1) (fun n (q : C n) => q.1.2)).compl
    refine (ae_pr (prW uB uB) uA m1).mp ?_
    have m2 : MeasurableSet {T : Pt fun n => Y.B n × Y.B n | ¬ eqv (q1 T) (q2 T)} := (meas_eqv (fun n (q : Y.B n × Y.B n) => q.1) (fun n (q : Y.B n × Y.B n) => q.2)).compl
    have : ∀ᵐ T ∂(loeb (prW uB uB)), T ∈ {T : Pt fun n => Y.B n × Y.B n | ¬ eqv (q1 T) (q2 T)} := by
      refine (ae_pr uB uB m2).mp (ae_of_all _ fun b => ?_)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (uni_point Y.Z Y.cB b)] with b' h1 h2 using h1 (eqv.symm h2)
    filter_upwards [this] with T hT; exact ae_of_all _ fun a => hT
  have sw := ae_swap wC wQ mGD (by filter_upwards [nT] with T hT using each T hT)
  refine null_ae sw fun z hz h1 => ?_
  obtain ⟨hz, A0, B0⟩ := hz
  have mSA : MeasurableSet (Y.SA S y lam (q1 z) (q2 (q2 z))) := meas_pr1 (pr (fun n => Classical.arbitrary (C n) : Pt C) z) mMA
  have mSB : MeasurableSet (Y.SB S y lam (q1 z) (q1 (q2 z))) := meas_pr1 (pr (fun n => Classical.arbitrary (C n) : Pt C) z) mMB
  refine fin (Y := Y) (y := y) (h := h) mSA mSB A0 B0 te (fun a' ha => ha.2.1) (fun a' ha => ha.2.2) (fun b' hb => hb.2.1) (fun b' hb => hb.2.2.2) (fun b' hb => measure_mono_null Set.inter_subset_right hb.2.2.1) ?_
  filter_upwards [h1] with T h2
  exact (h2 hz).imp (eAL T z).mp (eBL T z).mp

/-- **no members** -/
theorem no_two {S : ∀ n, Set (Y.M n)} {y h : Fin 5 → K} (hS : ∀ᵐ m ∂Y.mM, m ∈ int S → m ∈ Y.G ∧ Y.pA m ∈ Y.NA y ∧ Y.pB m ∈ Y.NB y)
    (nd : ∀ b b' a0, ¬ eqv b b' → Y.ND (Y.LT y h b b' a0)) (nd' : ∀ a a' b0, ¬ eqv a a' → Y.swap.ND (Y.swap.LT y h a a' b0)) : Y.mM (int S) = 0 := by
  classical
  by_contra hM
  have G0 : Y.G.Nonempty := by
    by_contra hc
    exact hM (null_ae hS fun m hm h1 => hc ⟨m, (h1 hm).1⟩)
  set uA := uni Y.Z Y.cA; set uB := uni Y.Z Y.cB; set uX := uni Y.Z Y.cX
  have te : s (1 : K) < s (Y.τ * Y.ε) := by
    obtain ⟨m, hm⟩ := G0
    have h1 := Y.tτ m hm; have h2 := Y.tε m hm
    refine h2.trans ?_
    rw [mul_comm, s_mul_lt Y.ε0.ne']; exact h1
  obtain ⟨c, hc⟩ := quant uA (Y.ia y).abs
  obtain ⟨d, hd⟩ := quant uB (Y.ib y).abs
  have hc : Qu Y.mA (fun a => |Y.fa y a|) c := hc
  have hd : Qu Y.mB (fun a => |Y.fb y a|) d := hd
  let Q : ℕ → Type := fun n => Y.X n × (Y.A n × Y.B n)
  let wQ : Wt Q := prW uX (prW uA uB)
  have b1 : ∀ᵐ z ∂(loeb wQ), ∀ l, ¬ (z ∈ int (Y.Tr S) ∧ Y.mA (Y.SA S y (c l) (q1 z) (q2 (q2 z))) ≠ 0 ∧ Y.mB (Y.SB S y (c l) (q1 z) (q1 (q2 z))) ≠ 0) :=
    ae_all_iff.mpr fun l => measure_eq_zero_iff_ae_notMem.mp (half G0 hS nd (c l))
  -- the same with `a` and `b` exchanged
  have hS' : ∀ᵐ m ∂Y.swap.mM, m ∈ int S → m ∈ Y.swap.G ∧ Y.swap.pA m ∈ Y.swap.NA y ∧ Y.swap.pB m ∈ Y.swap.NB y := by
    have : ∀ᵐ m ∂Y.mM, m ∈ int S → m ∈ Y.G ∧ Y.pB m ∈ Y.NB y ∧ Y.pA m ∈ Y.NA y := hS.mono fun m hm h1 => ⟨(hm h1).1, (hm h1).2.2, (hm h1).2.1⟩
    exact this
  let ee : ∀ n, Q n ≃ Y.X n × (Y.B n × Y.A n) := fun n => ⟨fun q => (q.1, q.2.2, q.2.1), fun q => (q.1, q.2.2, q.2.1), fun q => rfl, fun q => rfl⟩
  have b2 : ∀ᵐ z ∂(loeb wQ), ∀ l, ¬ (mp (fun n => ee n) z ∈ int (Y.swap.Tr S) ∧ Y.mB (Y.swap.SA S y (d l) (q1 z) (q1 (q2 z))) ≠ 0 ∧ Y.mA (Y.swap.SB S y (d l) (q1 z) (q2 (q2 z))) ≠ 0) :=
    ae_all_iff.mpr fun l => measure_eq_zero_iff_ae_notMem.mp (perm_null wQ (prW uX (prW uB uA)) ee (fun n q => by simp only [wQ, prW, ee, Equiv.coe_fn_mk]; ring) (half (Y := Y.swap) G0 hS' nd' (d l)))
  -- good corners
  obtain ⟨N, mN, N0, hN⟩ := ab_ae (S := S) (hS.and (edge (Y := Y) y y))
  let gA : Set (Pt Y.A) := {a | |Y.a2 a| ≤ Y.τ} ∩ (Y.NA y ∩ {a | Y.fa y a = 0}ᶜ)
  let gB : Set (Pt Y.B) := {a | |Y.b1 a| ≤ Y.ε} ∩ (Y.NB y ∩ {a | Y.fb y a = 0}ᶜ)
  have mgA : MeasurableSet gA := (meas_le (Y.ia _).abs (Int.const _)).inter ((mNA y).inter (meas_eq (Y.ia y) (Int.const _)).compl)
  have mgB : MeasurableSet gB := (meas_le (Y.ib _).abs (Int.const _)).inter ((mNB y).inter (meas_eq (Y.ib y) (Int.const _)).compl)
  have good : ∀ a b, pr a b ∈ int (Y.Eab S) → pr a b ∉ N → a ∈ gA ∧ b ∈ gB := fun a b h1 h2 => by
    obtain ⟨m, hm, ea, eb, h3, h4⟩ := hN a b h1 h2
    obtain ⟨g, g1, g2⟩ := h3 hm
    obtain ⟨w1, _, w2, _⟩ := h4 g ⟨g1, g1⟩ ⟨g2, g2⟩
    refine ⟨⟨?_, (meas_inv (mNA y) ea).mp g1, ?_⟩, ?_, (meas_inv (mNB y) eb).mp g2, ?_⟩
    · show |Y.fa Y.z2 a| ≤ _; rw [← ea.ev (Y.ia _)]; exact Y.aτ m g
    · show ¬ Y.fa y a = 0; rw [← ea.ev (Y.ia _)]; exact w1
    · show |Y.fb Y.z1 b| ≤ _; rw [← eb.ev (Y.ib _)]; exact Y.bε m g
    · show ¬ Y.fb y b = 0; rw [← eb.ev (Y.ib _)]; exact w2
  let T' : Set (Pt Q) := int (Y.Tr S) ∩ ({z | q1 (q2 z) ∈ gA} ∩ {z | q2 (q2 z) ∈ gB})
  have mT' : MeasurableSet T' := (meas_int _).inter ((meas_mp (fun n (q : Q n) => q.2.1) mgA).inter (meas_mp (fun n (q : Q n) => q.2.2) mgB))
  have zN : loeb wQ {z | q2 z ∈ N} = 0 := by
    refine ((sl1 uX (prW uA uB)).null (mq2 mN)).mpr (ae_of_all _ fun x => ?_)
    rw [sl1_at _ _ x (mq2 mN)]; exact N0
  have T0 : loeb wQ T' ≠ 0 := fun hz => tri hM (null_ae ((measure_eq_zero_iff_ae_notMem.mp hz).and (measure_eq_zero_iff_ae_notMem.mp zN)) fun z hz' h1 => h1.1 ⟨hz', good _ _ (hz'.mono fun n hn => hn.2.2) h1.2⟩)
  -- sections of `T'` are not null
  have secA : ∀ᵐ z ∂(loeb wQ), z ∈ T' → Y.mA {a' | pr (q1 z) (pr a' (q2 (q2 z))) ∈ T'} ≠ 0 := by
    let e : ∀ n, (Y.X n × Y.B n) × Y.A n ≃ Q n := fun n => ⟨fun q => (q.1.1, q.2, q.1.2), fun q => ((q.1, q.2.2), q.2.1), fun q => rfl, fun q => rfl⟩
    let e' : ∀ n, Q n ≃ (Y.X n × Y.B n) × Y.A n := fun n => (e n).symm
    let T2 : Set (Pt fun n => (Y.X n × Y.B n) × Y.A n) := mp (fun n => e n) ⁻¹' T'
    have mT2 : MeasurableSet T2 := meas_mp _ mT'
    let B2 : Set (Pt fun n => (Y.X n × Y.B n) × Y.A n) := T2 ∩ {q | loeb uA (pr (q1 q) ⁻¹' T2) = 0}
    have mB2 : MeasurableSet B2 := mT2.inter (mq1 ((meas_sec uA (prW uX uB) mT2) (measurableSet_singleton 0)))
    have z2 : loeb (prW (prW uX uB) uA) B2 = 0 := by
      refine ((sl1 (prW uX uB) uA).null mB2).mpr (ae_of_all _ fun p => ?_)
      rw [sl1_at _ _ p mB2]
      by_cases hp : loeb uA (pr p ⁻¹' T2) = 0
      · exact measure_mono_null (fun a ha => ha.1) hp
      · exact measure_mono_null (t := ∅) (fun a ha => hp ha.2) measure_empty
    have z3 := perm_null wQ (prW (prW uX uB) uA) e' (fun n q => by simp only [wQ, prW, e', e, Equiv.symm, Equiv.coe_fn_mk]; ring) z2
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp z3] with z h1 h2 h3 using h1 ⟨h2, h3⟩
  have secB : ∀ᵐ z ∂(loeb wQ), z ∈ T' → Y.mB {b' | pr (q1 z) (pr (q1 (q2 z)) b') ∈ T'} ≠ 0 := by
    let e : ∀ n, (Y.X n × Y.A n) × Y.B n ≃ Q n := fun n => ⟨fun q => (q.1.1, q.1.2, q.2), fun q => ((q.1, q.2.1), q.2.2), fun q => rfl, fun q => rfl⟩
    let e' : ∀ n, Q n ≃ (Y.X n × Y.A n) × Y.B n := fun n => (e n).symm
    let T2 : Set (Pt fun n => (Y.X n × Y.A n) × Y.B n) := mp (fun n => e n) ⁻¹' T'
    have mT2 : MeasurableSet T2 := meas_mp _ mT'
    let B2 : Set (Pt fun n => (Y.X n × Y.A n) × Y.B n) := T2 ∩ {q | loeb uB (pr (q1 q) ⁻¹' T2) = 0}
    have mB2 : MeasurableSet B2 := mT2.inter (mq1 ((meas_sec uB (prW uX uA) mT2) (measurableSet_singleton 0)))
    have z2 : loeb (prW (prW uX uA) uB) B2 = 0 := by
      refine ((sl1 (prW uX uA) uB).null mB2).mpr (ae_of_all _ fun p => ?_)
      rw [sl1_at _ _ p mB2]
      by_cases hp : loeb uB (pr p ⁻¹' T2) = 0
      · exact measure_mono_null (fun a ha => ha.1) hp
      · exact measure_mono_null (t := ∅) (fun a ha => hp ha.2) measure_empty
    have z3 := perm_null wQ (prW (prW uX uA) uB) e' (fun n q => by simp only [wQ, prW, e', e, Equiv.symm, Equiv.coe_fn_mk]; ring) z2
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp z3] with z h1 h2 h3 using h1 ⟨h2, h3⟩
  refine T0 (null_ae (b1.and (b2.and (secA.and secB))) fun z hz ⟨h1, h2, h3, h4⟩ => ?_)
  have h3 := h3 hz; have h4 := h4 hz
  set WA := {a' | pr (q1 z) (pr a' (q2 (q2 z))) ∈ T'} with hWA
  set WB := {b' | pr (q1 z) (pr (q1 (q2 z)) b') ∈ T'} with hWB
  have pA' : ∀ a ∈ WA, (pr (q1 z) a ∈ int (Y.Exa S) ∧ pr a (q2 (q2 z)) ∈ int (Y.Eab S)) ∧ a ∈ gA := fun a ha => ⟨⟨Eventually.mono ha.1 fun n hn => hn.1, Eventually.mono ha.1 fun n hn => hn.2.2⟩, ha.2.1⟩
  have pB' : ∀ b ∈ WB, (pr (q1 z) b ∈ int (Y.Exb S) ∧ pr (q1 (q2 z)) b ∈ int (Y.Eab S)) ∧ b ∈ gB := fun a ha => ⟨⟨Eventually.mono ha.1 fun n hn => hn.2.1, Eventually.mono ha.1 fun n hn => hn.2.2⟩, ha.2.2⟩
  -- a number with many `a` on both sides
  obtain ⟨l, l1, l2, l3⟩ : ∃ l, Y.mA (WA ∩ {a | |Y.fa y a| ≤ c l}) ≠ 0 ∧ Y.mA (WA ∩ {a | c l ≤ |Y.fa y a|}) ≠ 0 ∧ 0 < c l := by
    by_contra hcon; push Not at hcon
    let N1 : Set (Pt Y.A) := ⋃ l : {l // Y.mA (WA ∩ {a | |Y.fa y a| ≤ c l}) = 0}, WA ∩ {a | |Y.fa y a| ≤ c l}
    let N2 : Set (Pt Y.A) := ⋃ l : {l // Y.mA (WA ∩ {a | c l ≤ |Y.fa y a|}) = 0}, WA ∩ {a | c l ≤ |Y.fa y a|}
    have z1 : Y.mA (N1 ∪ N2) = 0 := measure_union_null (measure_iUnion_null fun l => l.2) (measure_iUnion_null fun l => l.2)
    obtain ⟨a1, k1, a2, k2, l, g1, g2⟩ := hc.btw (H := WA \ (N1 ∪ N2)) (by rwa [measure_sdiff_null z1])
    have g1 : |Y.fa y a1| ≤ c l := g1
    have g2 : c l ≤ |Y.fa y a2| := g2
    have n1 : Y.mA (WA ∩ {a | |Y.fa y a| ≤ c l}) ≠ 0 := fun hz => k1.2 (Or.inl (Set.mem_iUnion.mpr ⟨⟨l, hz⟩, k1.1, g1⟩))
    have n2 : Y.mA (WA ∩ {a | c l ≤ |Y.fa y a|}) ≠ 0 := fun hz => k2.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hz⟩, k2.1, g2⟩))
    exact absurd (hcon l n1 n2) (not_le.mpr ((abs_pos.mpr (pA' a1 k1.1).2.2.2).trans_le g1))
  by_cases hB : Y.mB (WB ∩ {b | s (Y.fb y b) < s (Y.ε * c l)}) = 0
  swap
  · refine h1 l ⟨hz.1, fun h5 => l1 (measure_mono_null (fun a ha => ?_) h5), fun h5 => hB (measure_mono_null (fun b hb => ?_) h5)⟩
    · obtain ⟨p1, p2⟩ := pA' a ha.1
      exact ⟨p1, p2.1, s_le_of_abs (by rw [abs_of_pos l3]; exact ha.2)⟩
    · obtain ⟨p1, p2⟩ := pB' b hb.1
      exact ⟨p1, p2.1, p2.2.1, hb.2⟩
  have hB1 : Y.mB (WB ∩ {b | s (Y.ε * c l) ≤ s (Y.fb y b)}) ≠ 0 := fun h5 => h4 (measure_mono_null (fun b hb => by
    rcases lt_or_ge (s (Y.fb y b)) (s (Y.ε * c l)) with h6 | h6
    · exact Or.inl ⟨hb, h6⟩
    · exact Or.inr ⟨hb, h6⟩) (measure_union_null hB h5))
  obtain ⟨j, j1, b2, hb2, j2⟩ := hd.lo hB1
  obtain ⟨b3, hb3⟩ : ∃ b3, b3 ∈ WB ∩ {b | s (Y.ε * c l) ≤ s (Y.fb y b)} ∩ {b | |Y.fb y b| ≤ d j} := by
    by_contra hcon; push Not at hcon
    exact j1 (by rw [Set.eq_empty_iff_forall_notMem.mpr hcon]; exact measure_empty)
  have dj : 0 ≤ d j := (abs_nonneg _).trans hb3.2
  have sd : s (Y.ε * c l) ≤ s (d j) := le_trans hb2.2 (s_le_of_abs (by rw [abs_of_nonneg dj]; exact j2))
  have flip : ∀ a b, pr a b ∈ int (Y.Eab S) → pr b a ∈ int (Y.swap.Eab S) := fun a b h => h.mono fun n ⟨m, h1, h2, h3⟩ => ⟨m, h1, h3, h2⟩
  refine h2 j ⟨hz.1.mono fun n hn => ⟨hn.2.1, hn.1, by obtain ⟨m, h1, h2, h3⟩ := hn.2.2; exact ⟨m, h1, h3, h2⟩⟩, fun h5 => j1 (measure_mono_null (fun b hb => ?_) h5), fun h5 => l2 (measure_mono_null (fun a ha => ?_) h5)⟩
  · obtain ⟨p1, p2⟩ := pB' b hb.1.1
    exact ⟨⟨p1.1, flip _ _ p1.2⟩, p2.1, s_le_of_abs (by rw [abs_of_nonneg dj]; exact hb.2)⟩
  · obtain ⟨p1, p2⟩ := pA' a ha.1
    refine ⟨⟨p1.1, flip _ _ p1.2⟩, p2.1, p2.2.1, ?_⟩
    show s (Y.fa y a) < s (Y.τ * d j)
    calc s (Y.fa y a) ≤ s (c l) := s_le_of_abs (by rw [abs_of_pos l3]; exact ha.2)
      _ < s (Y.τ * Y.ε * c l) := by have := (s_mul_lt (x := 1) l3.ne').mpr te; rwa [one_mul] at this
      _ ≤ _ := by rw [mul_assoc, s_mul, s_mul]; exact add_le_add_right sd _
end Two
end Shapes.Loeb
