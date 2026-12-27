import Bend.Beta2
import Bend.Energy

/-!
# P1080, section 6, steps 4 and 5: balls of hubs and boxes of pairs; one ball in which nothing can be gained by cutting
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Sys

/-- the situation after steps 2 and 3 -/
structure Rec (Y : Sys) (u w : Fin 4 → K) (G : Set (Pt Y.M)) (A1 : Set (Pt Y.A)) (B1 : Set (Pt Y.B)) (d : ℝ) : Prop where
  mG : MeasurableSet G
  mA : MeasurableSet A1
  mB : MeasurableSet B1
  G0 : Y.mM G ≠ 0
  inA : ∀ m ∈ G, Y.pA m ∈ A1
  inB : ∀ m ∈ G, Y.pB m ∈ B1
  pos : ∀ m ∈ G, 0 < Y.vX w (Y.pX m)
  beta : ∀ m ∈ G, Y.Beta (Y.rt u w) (Y.pX m)
  one : ∀ a ∈ A1, ∀ b ∈ B1, s (Y.vA w a + Y.vB w b) = s (1 : K)
  d0 : 0 < d
  dens : ∀ A' ⊆ A1, ∀ B' ⊆ B1, MeasurableSet A' → MeasurableSet B' → Y.mM.real (G ∩ (Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B')) ≤ d * (Y.mA.real A' * Y.mB.real B')

variable {Y : Sys} {u w : Fin 4 → K} {G : Set (Pt Y.M)} {A1 : Set (Pt Y.A)} {B1 : Set (Pt Y.B)} {d : ℝ}

lemma Rec.dens' (H : Y.Rec u w G A1 B1 d) {A' : Set (Pt Y.A)} {B' : Set (Pt Y.B)} (hA : A' ⊆ A1) (hB : B' ⊆ B1) (mA : MeasurableSet A') (mB : MeasurableSet B') :
    Y.mM (G ∩ (Y.pA ⁻¹' A' ∩ Y.pB ⁻¹' B')) ≤ ENNReal.ofReal d * (Y.mA A' * Y.mB B') := by
  have := ENNReal.ofReal_le_ofReal (H.dens A' hA B' hB mA mB)
  rwa [ENNReal.ofReal_mul H.d0.le, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal] at this

/-- **step 4**: the boxes of a ball `r - c << D` -/
theorem Rec.boxes (H : Y.Rec u w G A1 B1 d) (c D : K) (D0 : D ≠ 0) : ∃ (A' : ℕ → Set (Pt Y.A)) (B' : ℕ → Set (Pt Y.B)),
    (∀ l, MeasurableSet (A' l) ∧ MeasurableSet (B' l) ∧ A' l ⊆ A1 ∧ B' l ⊆ B1) ∧ Pairwise (Function.onFun Disjoint A') ∧ Pairwise (Function.onFun Disjoint B') ∧
    (∀ l, ∀ a ∈ A' l, ∀ b ∈ B' l, s D < s (Y.vA (u - c • w) a + Y.vB (u - c • w) b)) ∧
    ∀ᵐ m ∂Y.mM, m ∈ G → ((Y.rt u w (Y.pX m) ∈ Bal c D → ∃ l, Y.pA m ∈ A' l ∧ Y.pB m ∈ B' l) ∧
      ∀ l, Y.pA m ∈ A' l → Y.pB m ∈ B' l → Y.rt u w (Y.pX m) ∈ Bal c D) := by
  classical
  set v := u - c • w with hv
  obtain ⟨e, he⟩ := Y.quA (Y.iA v)
  let good : ℕ → Prop := fun l => ∀ l' < l, ¬ s D < s (e l - e l')
  let A' : ℕ → Set (Pt Y.A) := fun l => if good l then A1 ∩ {a | s D < s (Y.vA v a - e l)} else ∅
  let B' : ℕ → Set (Pt Y.B) := fun l => if good l then B1 ∩ {b | s D < s (Y.vB v b + e l)} else ∅
  have mA' : ∀ {l a}, a ∈ A' l ↔ good l ∧ a ∈ A1 ∧ s D < s (Y.vA v a - e l) := fun {l a} => by
    by_cases h : good l <;> simp [A', h]
  have mB' : ∀ {l b}, b ∈ B' l ↔ good l ∧ b ∈ B1 ∧ s D < s (Y.vB v b + e l) := fun {l a} => by
    by_cases h : good l <;> simp [B', h]
  have gd : ∀ l l', good l → good l' → l ≠ l' → ¬ s D < s (e l - e l') := fun l l' h h' hne => by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [s_swap]; exact h' l h1
    · exact h l' h1
  refine ⟨A', B', fun l => ⟨?_, ?_, fun a ha => (mA'.mp ha).2.1, fun b hb => (mB'.mp hb).2.1⟩, fun l l' hne => ?_, fun l l' hne => ?_, fun l a ha b hb => ?_, ?_⟩
  · by_cases h : good l
    · simp only [A', if_pos h]; exact H.mA.inter (meas_slt (Int.const _) ((Y.iA v).sub (Int.const _)))
    · simp only [A', if_neg h]; exact MeasurableSet.empty
  · by_cases h : good l
    · simp only [B', if_pos h]; exact H.mB.inter (meas_slt (Int.const _) ((Y.iB v).add (Int.const _)))
    · simp only [B', if_neg h]; exact MeasurableSet.empty
  · refine Set.disjoint_left.mpr fun a h1 h2 => ?_
    obtain ⟨g1, _, h1⟩ := mA'.mp h1; obtain ⟨g2, _, h2⟩ := mA'.mp h2
    refine gd l l' g1 g2 hne ?_
    rw [show e l - e l' = (Y.vA v a - e l') - (Y.vA v a - e l) by ring]; exact s_sub' h2 h1
  · refine Set.disjoint_left.mpr fun a h1 h2 => ?_
    obtain ⟨g1, _, h1⟩ := mB'.mp h1; obtain ⟨g2, _, h2⟩ := mB'.mp h2
    refine gd l l' g1 g2 hne ?_
    rw [show e l - e l' = (Y.vB v a + e l) - (Y.vB v a + e l') by ring]; exact s_sub' h1 h2
  · rw [show Y.vA v a + Y.vB v b = (Y.vA v a - e l) + (Y.vB v b + e l) by ring]
    exact s_add' (mA'.mp ha).2.2 (mB'.mp hb).2.2
  · have mE : MeasurableSet {m | m ∈ G ∧ s D < s (Y.vS v m)} := H.mG.inter (meas_slt (Int.const _) (Y.iS v))
    have h1 := Y.cls_ba mE (fun b => {a | s D < s (Y.vA v a + Y.vB v b)}) fun m hm b hb => by
      have eb : Y.vB v (Y.pB m) = Y.vB v b := eqv.ev hb (Y.iB v)
      show s D < s (Y.vA v (Y.pA m) + Y.vB v b)
      rw [← eb]; exact hm.2
    filter_upwards [h1, Y.near v w (τ := fun _ => D) (Int.const _)] with m h1 h2 hm
    have w0 := (H.pos m hm).ne'
    obtain ⟨s0, h2⟩ := h2 w0
    rw [hv, vX_ratio _ _ _ _ w0, ← hv] at h2
    have one : s (Y.vS w m) = s (1 : K) := H.one _ (H.inA m hm) _ (H.inB m hm)
    have key : s (Y.vS v m / Y.vS w m) = s (Y.vS v m) := by
      rw [s_div, one, ← s_div, div_one]
    have iff : Y.rt u w (Y.pX m) ∈ Bal c D ↔ s D < s (Y.vS v m) := by rw [← key]; exact (h2.sizes D0).1
    refine ⟨fun h => ?_, fun l ha hb => iff.mpr ?_⟩
    · have h3 := iff.mp h
      obtain ⟨l0, hl0⟩ := he.ball (-Y.vB v (Y.pB m)) (s D) (by simp only [sub_neg_eq_add]; exact h1 ⟨hm, h3⟩)
      have ex : ∃ l, s D < s (e l + Y.vB v (Y.pB m)) := ⟨l0, by rwa [sub_neg_eq_add] at hl0⟩
      have hl := Nat.find_spec ex
      have hg : good (Nat.find ex) := fun l' hl' h4 => Nat.find_min ex hl' (by
        rw [show e l' + Y.vB v (Y.pB m) = (e (Nat.find ex) + Y.vB v (Y.pB m)) - (e (Nat.find ex) - e l') by ring]; exact s_sub' hl h4)
      refine ⟨Nat.find ex, mA'.mpr ⟨hg, H.inA m hm, ?_⟩, mB'.mpr ⟨hg, H.inB m hm, by rw [add_comm]; exact hl⟩⟩
      rw [show Y.vA v (Y.pA m) - e (Nat.find ex) = Y.vS v m - (e (Nat.find ex) + Y.vB v (Y.pB m)) by unfold vS; ring]
      exact s_sub' h3 hl
    · obtain ⟨-, -, h5⟩ := mA'.mp ha; obtain ⟨-, -, h6⟩ := mB'.mp hb
      rw [show Y.vS v m = (Y.vA v (Y.pA m) - e l) + (Y.vB v (Y.pB m) + e l) by unfold vS; ring]
      exact s_add' h5 h6

/-- the functions "how many members of `T` over `a`" -/
noncomputable def dA (Y : Sys) (T : Set (Pt Y.M)) (a : Pt Y.A) : ℝ := (Y.ka a).real T
noncomputable def dB (Y : Sys) (T : Set (Pt Y.M)) (a : Pt Y.B) : ℝ := (Y.kb a).real T
instance (a : Pt Y.A) : IsFiniteMeasure (Y.ka a) := by unfold ka; infer_instance
instance (a : Pt Y.B) : IsFiniteMeasure (Y.kb a) := by unfold kb; infer_instance

lemma dA_nn (T a) : 0 ≤ Y.dA T a := measureReal_nonneg
lemma dA_le (T a) : Y.dA T a ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans (loeb_le_one _))
lemma dA_meas {T : Set (Pt Y.M)} (hT : MeasurableSet T) : Measurable (Y.dA T) := (Y.mka hT).ennreal_toReal
lemma dA_int {T : Set (Pt Y.M)} (hT : MeasurableSet T) : ∫ a, Y.dA T a ∂Y.mA = Y.mM.real T := by
  have h := ((fib Y.Z Y.a Y.b Y.cA Y.cB Y.ab Y.cM).fub hT).2
  change ∫⁻ a, Y.ka a T ∂Y.mA = Y.mM _ at h
  rw [Measure.real, ← h]
  exact integral_toReal (Y.mka hT).aemeasurable (ae_of_all _ fun a => measure_lt_top _ _)
lemma dA_X (T : Set (Pt Y.X)) (a) : Y.dA (Y.pX ⁻¹' T) a ≤ Y.mX.real T := ENNReal.toReal_mono (measure_ne_top _ _) (fib_le Y.Z (π := Y.a) (ψ := Y.x) Y.cA Y.cX Y.ax Y.cM a _)
/-- bounded measurable functions are integrable -/
lemma bdd_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ a, |f a| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)
lemma dA_ig {T : Set (Pt Y.M)} (hT : MeasurableSet T) : Integrable (Y.dA T) Y.mA := bdd_int (dA_meas hT) (C := 1) fun a => by rw [abs_of_nonneg (dA_nn _ _)]; exact dA_le _ _
lemma dA_ig2 {T : Set (Pt Y.M)} (hT : MeasurableSet T) : Integrable (fun a => Y.dA T a ^ 2) Y.mA := bdd_int ((dA_meas hT).pow_const 2) (C := 1) fun a => by
  rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (dA_nn _ _) (dA_le _ _)

/-- the gain of a set of members of `G` -/
noncomputable def en (Y : Sys) (T : Set (Pt Y.M)) : ℝ := (∫ a, Y.dA T a ^ 2 ∂Y.mA + ∫ b, Y.dB T b ^ 2 ∂Y.mB) / Y.mM.real T

lemma en_nn (T) : 0 ≤ Y.en T := div_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) measureReal_nonneg

lemma sq_le {T : Set (Pt Y.M)} (hT : MeasurableSet T) {V : Set (Pt Y.X)} (h : T ⊆ Y.pX ⁻¹' V) : ∫ a, Y.dA T a ^ 2 ∂Y.mA ≤ Y.mX.real V * Y.mM.real T := by
  rw [← dA_int hT, ← integral_const_mul]
  refine integral_mono (dA_ig2 hT) ((dA_ig hT).const_mul _) fun a => ?_
  show Y.dA T a ^ 2 ≤ Y.mX.real V * Y.dA T a
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((measureReal_mono h).trans (dA_X V a)) (dA_nn _ _)

lemma en_le {T : Set (Pt Y.M)} (hT : MeasurableSet T) {V : Set (Pt Y.X)} (h : T ⊆ Y.pX ⁻¹' V) : Y.en T ≤ 2 * Y.mX.real V := by
  unfold en
  refine div_le_of_le_mul₀ measureReal_nonneg (by positivity) ?_
  have h1 := sq_le hT h
  have h2 : ∫ b, Y.dB T b ^ 2 ∂Y.mB ≤ Y.mX.real V * Y.mM.real T := sq_le (Y := Y.swap) hT h
  linarith

/-- **step 5**: one ball in which almost nothing is gained by cutting, and whose boxes are nearly as dense as possible -/
theorem Rec.ball (H : Y.Rec u w G A1 B1 d) {e η : ℝ} (e0 : 0 < e) (η0 : 0 ≤ η) (hη : 4 * η ≤ e) (hd : d * (Y.mA.real A1 * Y.mB.real B1) ≤ (1 + η) * Y.mM.real G) :
    ∃ V : ℕ → Set K, (∀ i, ∃ c D, V i = Bal c D) ∧ Lam (Y.mM.restrict G) (fun i => Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)) ∧
      (∀ i j, 0 < Y.mM.real (G ∩ Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)) → 0 < Y.mM.real (G ∩ Y.pX ⁻¹' (Y.rt u w ⁻¹' V j)) →
        Disjoint (Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)) (Y.pX ⁻¹' (Y.rt u w ⁻¹' V j)) → Disjoint (V i) (V j)) ∧
      ∃ i, ∃ (A' : ℕ → Set (Pt Y.A)) (B' : ℕ → Set (Pt Y.B)), 0 < Y.mM.real (G ∩ Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)) ∧
        (∀ l, MeasurableSet (A' l) ∧ MeasurableSet (B' l) ∧ A' l ⊆ A1 ∧ B' l ⊆ B1) ∧ Pairwise (Function.onFun Disjoint A') ∧ Pairwise (Function.onFun Disjoint B') ∧
        (∀ᵐ m ∂Y.mM, m ∈ G → Y.rt u w (Y.pX m) ∈ V i → ∃ l, Y.pA m ∈ A' l ∧ Y.pB m ∈ B' l) ∧
        ENNReal.ofReal d * ∑' l, Y.mA (A' l) * Y.mB (B' l) ≤ ENNReal.ofReal ((1 + e) * Y.mM.real (G ∩ Y.pX ⁻¹' (Y.rt u w ⁻¹' V i))) ∧
        ∀ J : Finset ℕ, Dis (fun i => Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)) J → (∀ j ∈ J, 0 < Y.mM.real (G ∩ Y.pX ⁻¹' (Y.rt u w ⁻¹' V j)) ∧ Y.pX ⁻¹' (Y.rt u w ⁻¹' V j) ⊆ Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)) →
          ∑ j ∈ J, Y.en (G ∩ Y.pX ⁻¹' (Y.rt u w ⁻¹' V j)) ≤ Y.en (G ∩ Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)) + e * Y.mM.real (G ∩ Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)) := by
  classical
  have iρ : Int (Y.rt u w) := Y.irt u w
  obtain ⟨c, hc⟩ := Y.quX iρ
  have uX : Y.mX Set.univ ≠ 0 := fun h => H.G0 (measure_mono_null (fun m _ => Set.mem_univ (Y.pX m)) (Y.pull_x0 h))
  let cc : ℕ → K := fun i => c i.unpair.1
  let DD : ℕ → K := fun i => c i.unpair.2 - c i.unpair.1
  let V : ℕ → Set K := fun i => Bal (cc i) (DD i)
  let N : ℕ → Set (Pt Y.M) := fun i => Y.pX ⁻¹' (Y.rt u w ⁻¹' V i)
  have mV : ∀ i, MeasurableSet (Y.rt u w ⁻¹' V i) := fun i => meas_slt (Int.const _) (iρ.sub (Int.const _))
  have mN : ∀ i, MeasurableSet (N i) := fun i => Y.mpX (mV i)
  have νr : ∀ i, (Y.mM.restrict G).real (N i) = Y.mM.real (G ∩ N i) := fun i => by rw [measureReal_restrict_apply (mN i), Set.inter_comm]
  have hL : Lam (Y.mM.restrict G) N := by
    refine ⟨mN, fun i j => ?_, ?_⟩
    · rcases Bal.lam (cc i) (DD i) (cc j) (DD j) with h | h | h
      · exact Or.inl fun m hm => h hm
      · exact Or.inr (Or.inl fun m hm => h hm)
      · exact Or.inr (Or.inr (Set.disjoint_left.mpr fun m h1 h2 => Set.disjoint_left.mp h h1 h2))
    · refine (ae_restrict_iff' H.mG).mpr (ae_of_all _ fun m hm e e0 => ?_)
      obtain ⟨l, j, h1, h2⟩ := (H.beta m hm).ball iρ hc uX e0
      refine ⟨Nat.pair l j, by simpa [N, V, cc, DD] using h1, ?_⟩
      rw [νr]
      refine (measureReal_mono Set.inter_subset_right).trans (le_trans ?_ h2)
      have e1 : V (Nat.pair l j) = Bal (c l) (c j - c l) := by simp [V, cc, DD]
      rw [← e1]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (pull_le Y.Z (π := Y.x) (ψ := Y.a) Y.cX Y.cA (fun n m m' h h' => Y.ax n m m' h' h) Y.cM (Y.rt u w ⁻¹' V (Nat.pair l j)))
  have hV : ∀ i j, 0 < Y.mM.real (G ∩ N i) → 0 < Y.mM.real (G ∩ N j) → Disjoint (N i) (N j) → Disjoint (V i) (V j) := fun i j h1 h2 h3 => by
    have ne : ∀ {i}, 0 < Y.mM.real (G ∩ N i) → ∃ m, m ∈ N i := fun {i} h => by
      by_contra hc; push Not at hc
      rw [show G ∩ N i = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun m hm => hc m hm.2, measureReal_empty] at h; exact lt_irrefl _ h
    rcases Bal.lam (cc i) (DD i) (cc j) (DD j) with h | h | h
    · obtain ⟨m, hm⟩ := ne h1; exact absurd (h hm) fun h' => Set.disjoint_left.mp h3 hm h'
    · obtain ⟨m, hm⟩ := ne h2; exact absurd (h hm) fun h' => Set.disjoint_left.mp h3 h' hm
    · exact h
  -- boxes
  have bx : ∀ i, ∃ (A' : ℕ → Set (Pt Y.A)) (B' : ℕ → Set (Pt Y.B)),
      (∀ l, MeasurableSet (A' l) ∧ MeasurableSet (B' l) ∧ A' l ⊆ A1 ∧ B' l ⊆ B1) ∧ Pairwise (Function.onFun Disjoint A') ∧ Pairwise (Function.onFun Disjoint B') ∧
      (∀ l, ∀ a ∈ A' l, ∀ b ∈ B' l, (Y.vA u a + Y.vB u b) / (Y.vA w a + Y.vB w b) ∈ V i) ∧
      ∀ᵐ m ∂Y.mM, m ∈ G → Y.rt u w (Y.pX m) ∈ V i → ∃ l, Y.pA m ∈ A' l ∧ Y.pB m ∈ B' l := fun i => by
    by_cases D0 : DD i = 0
    · have : V i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => by
        have hz : s (DD i) < s (z - cc i) := hz
        rw [D0, s_top.mpr rfl] at hz; exact not_top_lt hz
      refine ⟨fun _ => ∅, fun _ => ∅, fun l => ⟨MeasurableSet.empty, MeasurableSet.empty, Set.empty_subset _, Set.empty_subset _⟩, fun _ _ _ => Set.disjoint_empty _, fun _ _ _ => Set.disjoint_empty _,
        fun l a ha => absurd ha (Set.notMem_empty _), ae_of_all _ fun m _ hm => ?_⟩
      rw [this] at hm; exact absurd hm (Set.notMem_empty _)
    · obtain ⟨A', B', h1, h2, h3, h4, h5⟩ := H.boxes (cc i) (DD i) D0
      refine ⟨A', B', h1, h2, h3, fun l a ha b hb => ?_, h5.mono fun m hm hG => (hm hG).1⟩
      have h6 := H.one a ((h1 l).2.2.1 ha) b ((h1 l).2.2.2 hb)
      have h7 := h4 l a ha b hb
      have w0 : Y.vA w a + Y.vB w b ≠ 0 := fun e => by
        rw [e, s_top.mpr rfl] at h6; exact one_ne_zero (s_top.mp h6.symm)
      show s (DD i) < s (_ - cc i)
      have : (Y.vA u a + Y.vB u b) / (Y.vA w a + Y.vB w b) - cc i = (Y.vA (u - cc i • w) a + Y.vB (u - cc i • w) b) / (Y.vA w a + Y.vB w b) := by
        rw [vA_sub, vB_sub]; field_simp; ring
      rw [this, s_div, h6, ← s_div, div_one]; exact h7
  choose A' B' b1 b2 b3 b4 b5 using bx
  let P := Y.mA.prod Y.mB
  let R : ℕ → Set (Pt Y.A × Pt Y.B) := fun i => ⋃ l, A' i l ×ˢ B' i l
  have mR : ∀ i, MeasurableSet (R i) := fun i => MeasurableSet.iUnion fun l => (b1 i l).1.prod (b1 i l).2.1
  have PR : ∀ i, P (R i) = ∑' l, Y.mA (A' i l) * Y.mB (B' i l) := fun i => by
    have : Pairwise (Function.onFun Disjoint fun l => A' i l ×ˢ B' i l) := fun l l' h => Set.disjoint_left.mpr fun p h1 h2 => Set.disjoint_left.mp (b2 i h) (Set.mem_prod.mp h1).1 (Set.mem_prod.mp h2).1
    simp only [R]
    rw [measure_iUnion this fun l => (b1 i l).1.prod (b1 i l).2.1]
    simp only [P, Measure.prod_prod]
  let ρ : ℕ → ℝ := fun i => d * P.real (R i)
  have hρ1 : ∀ i, (Y.mM.restrict G).real (N i) ≤ ρ i := fun i => by
    rw [νr]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg H.d0.le measureReal_nonneg) ?_
    simp only [ρ]
    rw [ENNReal.ofReal_mul H.d0.le, ofReal_measureReal, PR, ← ENNReal.tsum_mul_left]
    calc Y.mM (G ∩ N i) ≤ Y.mM (⋃ l, G ∩ (Y.pA ⁻¹' A' i l ∩ Y.pB ⁻¹' B' i l)) := measure_mono_ae (by
          filter_upwards [b5 i] with m hm h
          obtain ⟨l, h1, h2⟩ := hm h.1 h.2
          exact Set.mem_iUnion.mpr ⟨l, h.1, h1, h2⟩)
      _ ≤ ∑' l, Y.mM (G ∩ (Y.pA ⁻¹' A' i l ∩ Y.pB ⁻¹' B' i l)) := measure_iUnion_le _
      _ ≤ _ := ENNReal.tsum_le_tsum fun l => H.dens' (b1 i l).2.2.1 (b1 i l).2.2.2 (b1 i l).1 (b1 i l).2.1
  have pw : ∀ J : Finset ℕ, Dis N J → (∀ j ∈ J, 0 < (Y.mM.restrict G).real (N j)) → ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (V i) (V j) := fun J hJ hp i hi j hj hij =>
    hV i j (by rw [← νr]; exact hp i hi) (by rw [← νr]; exact hp j hj) (hJ i hi j hj hij)
  have u0 : 0 < Y.mM.real G := ENNReal.toReal_pos H.G0 (measure_ne_top _ _)
  have uu : (Y.mM.restrict G).real Set.univ = Y.mM.real G := by simp
  have mX1 : Y.mX.real Set.univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (loeb_le_one _)
  obtain ⟨i, g1, g2, g3⟩ := hL.good (fun i => Y.en (G ∩ N i)) ρ (C := 2) (C0 := d * (Y.mA.real A1 * Y.mB.real B1)) (η := η * Y.mM.real G) (e := e) (fun i => en_nn _)
    (fun J hJ => by
      let J' := J.filter fun j => 0 < (Y.mM.restrict G).real (N j)
      have h1 : ∑ j ∈ J, Y.en (G ∩ N j) = ∑ j ∈ J', Y.en (G ∩ N j) := by
        refine (sum_subset (filter_subset _ _) fun j hj hj' => ?_).symm
        have h0 : ¬ 0 < (Y.mM.restrict G).real (N j) := fun h => hj' (mem_filter.mpr ⟨hj, h⟩)
        have : Y.mM.real (G ∩ N j) = 0 := by rw [← νr]; exact le_antisymm (not_lt.mp h0) measureReal_nonneg
        simp only [en, this, div_zero]
      have h2 := pw J' (fun a ha b hb hab => hJ a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab) fun j hj => (mem_filter.mp hj).2
      rw [h1]
      calc _ ≤ ∑ j ∈ J', 2 * Y.mX.real (Y.rt u w ⁻¹' V j) := sum_le_sum fun j _ => en_le (H.mG.inter (mN j)) Set.inter_subset_right
        _ = 2 * Y.mX.real (⋃ j ∈ J', Y.rt u w ⁻¹' V j) := by
          rw [← mul_sum, measureReal_biUnion_finset (fun a ha b hb hab => ?_) fun j _ => mV j]
          exact Set.disjoint_left.mpr fun x h3 h4 => Set.disjoint_left.mp (h2 a ha b hb hab) h3 h4
        _ ≤ 2 * 1 := by gcongr; exact (measureReal_mono (Set.subset_univ _)).trans mX1
        _ = 2 := mul_one _)
    hρ1
    (fun J hJ hp => by
      have h2 := pw J hJ hp
      calc _ = d * P.real (⋃ j ∈ J, R j) := by
            rw [measureReal_biUnion_finset (fun a ha b hb hab => ?_) fun j _ => mR j, mul_sum]
            refine Set.disjoint_left.mpr fun p h3 h4 => ?_
            obtain ⟨l, h3⟩ := Set.mem_iUnion.mp h3; obtain ⟨l', h4⟩ := Set.mem_iUnion.mp h4
            exact Set.disjoint_left.mp (h2 a ha b hb hab) (b4 a l _ h3.1 _ h3.2) (b4 b l' _ h4.1 _ h4.2)
        _ ≤ d * P.real (A1 ×ˢ B1) := by
            refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) H.d0.le
            refine Set.iUnion₂_subset fun j _ => Set.iUnion_subset fun l => Set.prod_mono (b1 j l).2.2.1 (b1 j l).2.2.2
        _ = _ := by rw [measureReal_prod_prod])
    e0 (by rw [uu]; exact u0) (by rw [uu]; linarith) (by rw [uu]; nlinarith) (by positivity)
  refine ⟨V, fun i => ⟨_, _, rfl⟩, hL, hV, i, A' i, B' i, by rw [← νr]; exact g1, b1 i, b2 i, b3 i, b5 i, ?_, fun J hJ hj => ?_⟩
  · rw [← PR, ← ofReal_measureReal (μ := P) (s := R i), ← ENNReal.ofReal_mul H.d0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := g2; rw [νr] at this; exact this
  · have := g3 J hJ fun j h => ⟨by rw [νr]; exact (hj j h).1, (hj j h).2⟩
    rw [νr] at this; exact this
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.Rec.boxes
#print axioms Shapes.Loeb.Sys.Rec.ball
