import Bend.Alpha6
import Bend.Beta5

/-!
# P1080, Lemma T (types of hubs) and the nonstandard forms of Theorems 12, 13 and 14
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Sys
variable {Y : Sys}

/-- **Lemma T**: every hub is of type (alpha), (beta) or (gamma) -/
lemma types {g : Pt Y.X → K} {c : ℕ → K} (hc : Qu Y.mX g c) (x : Pt Y.X) (h1 : ∀ l, g x ≠ c l) (h2 : Y.mX {x' | g x' = g x} = 0) :
    (∃ l, Y.mX {x' | s (g x' - c l) = s (g x - c l)} = 0) ∨ Y.Beta g x ∨
      ∃ l l', c l' - c l ≠ 0 ∧ s (g x - c l) = s (c l' - c l) ∧ Y.mX {x' | s (c l' - c l) < s (g x' - g x)} = 0 := by
  by_cases hα : ∃ l, Y.mX {x' | s (g x' - c l) = s (g x - c l)} = 0
  · exact Or.inl hα
  by_cases hβ : Y.Beta g x
  · exact Or.inr (Or.inl hβ)
  refine Or.inr (Or.inr ?_)
  push Not at hα
  simp only [Beta, not_forall, not_not] at hβ
  obtain ⟨D, h3, h4⟩ := hβ
  have Dt : D ≠ ⊤ := fun e => h3 (measure_mono_null (fun x' hx => by
    rw [e, Set.mem_setOf_eq, top_le_iff, s_top, sub_eq_zero] at hx; exact hx) h2)
  obtain ⟨l, hl⟩ := hc.cball (g x) D h3
  have h5 : s (g x - c l) = D := by
    refine le_antisymm (not_lt.mp fun h6 => hα l (measure_mono_null (fun x' hx => ?_) h4)) (by rw [s_swap]; exact hl)
    have hx : s (g x' - c l) = s (g x - c l) := hx
    show D < s (g x' - g x)
    rw [show g x' - g x = (g x' - c l) - (g x - c l) by ring]
    exact s_sub' (by rw [hx]; exact h6) h6
  obtain ⟨l', hl'⟩ := hc.shell (c l) Dt (by rw [← h5]; exact hα l)
  exact ⟨l, l', fun e => Dt (by rw [← hl', e]; exact s_top.mpr rfl), by rw [hl', h5], by rw [hl']; exact h4⟩

/-- the hub ratio takes different values at different hubs -/
def Inj (Y : Sys) (g : Pt Y.X → K) : Prop := ∀ x x', g x = g x' → eqv x x'

lemma Inj.null {g : Pt Y.X → K} (h : Y.Inj g) (z : K) : Y.mX {x | g x = z} = 0 := by
  by_cases hz : ∃ x0, g x0 = z
  · obtain ⟨x0, h0⟩ := hz
    exact measure_mono_null (fun x hx => h x x0 ((hx : g x = z).trans h0.symm)) (uni_point Y.Z Y.cX x0)
  · have : {x | g x = z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hz ⟨x, hx⟩
    rw [this]; exact measure_empty

/-- **type (gamma) carries almost all members** (the nonstandard form of Theorem 14) -/
theorem gamma {u w : Fin 4 → K} (hw : ∀ x, Y.vX w x ≠ 0) (inj : Y.Inj (Y.rt u w)) {E : Set (Pt Y.M)} (hE : MeasurableSet E) (h0 : Y.mM E ≠ 0) :
    ∃ c D : K, D ≠ 0 ∧ ∃ E' ⊆ E, MeasurableSet E' ∧ Y.mM E' ≠ 0 ∧ ∀ m ∈ E', s (Y.rt u w (Y.pX m) - c) = s D ∧ Y.mX {x' | s D < s (Y.rt u w x' - Y.rt u w (Y.pX m))} = 0 := by
  classical
  set g := Y.rt u w with hg
  have ig : Int g := Y.irt u w
  obtain ⟨c, hc⟩ := Y.quX ig
  -- the three kinds of sets
  let Sα : ℕ → Set (Pt Y.M) := fun l => {m | Y.mX {x' | s (g x' - c l) = s (g (Y.pX m) - c l)} = 0}
  let Sγ : ℕ × ℕ → Set (Pt Y.M) := fun p => {m | s (g (Y.pX m) - c p.1) = s (c p.2 - c p.1) ∧ Y.mX {x' | s (c p.2 - c p.1) < s (g x' - g (Y.pX m))} = 0}
  have gen : ∀ m, m ∈ E → (∀ l, g (Y.pX m) ≠ c l) → (∃ l, m ∈ Sα l) ∨ Y.Beta g (Y.pX m) ∨ ∃ p : ℕ × ℕ, c p.2 - c p.1 ≠ 0 ∧ m ∈ Sγ p := fun m _ h => by
    rcases types hc (Y.pX m) h (inj.null _) with h1 | h1 | ⟨l, l', h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨(l, l'), h1.1, h1.2⟩)
  have ne : ∀ᵐ m ∂Y.mM, ∀ l, g (Y.pX m) ≠ c l := ae_all_iff.mpr fun l => measure_eq_zero_iff_ae_notMem.mp (Y.pull_x0 (inj.null (c l)))
  -- measurability
  have sec : ∀ {T : Set (Pt fun n => Y.X n × Y.X n)}, MeasurableSet T → MeasurableSet {m : Pt Y.M | Y.mX (pr (Y.pX m) ⁻¹' T) = 0} := fun {T} hT =>
    ((meas_sec (uni Y.Z Y.cX) (uni Y.Z Y.cX) hT).comp Y.mpX) (measurableSet_singleton 0)
  have g1 : Int fun q : Pt (fun n => Y.X n × Y.X n) => g (mp (fun _ p => p.1) q) := ig.comp _
  have g2 : Int fun q : Pt (fun n => Y.X n × Y.X n) => g (mp (fun _ p => p.2) q) := ig.comp _
  have mSα : ∀ l, MeasurableSet (Sα l) := fun l => sec (T := {q | s (g (mp (fun _ p => p.2) q) - c l) = s (g (mp (fun _ p => p.1) q) - c l)}) (meas_seq (g2.sub (Int.const _)) (g1.sub (Int.const _)))
  have mSγ : ∀ p, MeasurableSet (Sγ p) := fun p => (meas_seq ((ig.comp Y.x).sub (Int.const _)) (Int.const _)).inter
    (sec (T := {q | s (c p.2 - c p.1) < s (g (mp (fun _ p => p.2) q) - g (mp (fun _ p => p.1) q))}) (meas_slt (Int.const _) (g2.sub g1)))
  by_contra hcon
  push Not at hcon
  have zα : ∀ l, Y.mM (E ∩ {m | g (Y.pX m) ≠ c l} ∩ Sα l) = 0 := fun l => by
    have r : ∀ x, Y.rt (u - c l • w) w x = g x - c l := fun x => vX_ratio u w (c l) x (hw x)
    refine alpha Y (u - c l • w) w ((hE.inter (meas_eq (ig.comp Y.x) (Int.const _)).compl).inter (mSα l)) (fun m hm h => hm.1.2 ?_) (fun m _ => hw _) fun m hm => ?_
    · have := r (Y.pX m); rw [rt, h, zero_div] at this; exact (sub_eq_zero.mp this.symm)
    · simp only [r]; exact hm.2
  have zγ : ∀ p : ℕ × ℕ, c p.2 - c p.1 ≠ 0 → Y.mM (E ∩ Sγ p) = 0 := fun p hp => by
    by_contra h
    obtain ⟨m, hm, h1⟩ := hcon (c p.1) (c p.2 - c p.1) hp (E ∩ Sγ p) Set.inter_subset_left (hE.inter (mSγ p)) h
    exact h1 hm.2.1 hm.2.2
  obtain ⟨E', E'E, mE', E'0, hE'⟩ := trim (P := fun m => Y.Beta g (Y.pX m)) hE h0 (by
    have a1 : ∀ᵐ m ∂Y.mM, ∀ l, m ∉ E ∩ {m | g (Y.pX m) ≠ c l} ∩ Sα l := ae_all_iff.mpr fun l => measure_eq_zero_iff_ae_notMem.mp (zα l)
    have a2 : ∀ᵐ m ∂Y.mM, ∀ p : ℕ × ℕ, c p.2 - c p.1 ≠ 0 → m ∉ E ∩ Sγ p := ae_all_iff.mpr fun p => by
      by_cases hp : c p.2 - c p.1 ≠ 0
      · exact (measure_eq_zero_iff_ae_notMem.mp (zγ p hp)).mono fun m hm _ => hm
      · exact ae_of_all _ fun m h => absurd h hp
    filter_upwards [ne, a1, a2] with m h1 h2 h3 hm
    rcases gen m hm h1 with ⟨l, h⟩ | h | ⟨p, hp, h⟩
    · exact absurd ⟨⟨hm, h1 l⟩, h⟩ (h2 l)
    · exact h
    · exact absurd ⟨hm, h⟩ (h3 p hp))
  exact E'0 (beta Y mE' (fun m _ => hw _) hE')

/-- *atomic* in the limit: in every window almost every point lies in a clump -/
def At {P : ℕ → Type} [∀ n, Fintype (P n)] [∀ n, Nonempty (P n)] (μ : Measure (Pt P)) (g : Pt P → K) : Prop :=
  ∀ c D : K, D ≠ 0 → μ {x | s D ≤ s (g x - c) ∧ μ {x' | s D < s (g x' - g x)} = 0} = 0

/-- **Theorem 12 in the limit** -/
theorem thm12 {u w : Fin 4 → K} (hw : ∀ x, Y.vX w x ≠ 0) (inj : Y.Inj (Y.rt u w)) (hat : At Y.mX (Y.rt u w)) : Y.mM Set.univ = 0 := by
  by_contra h0
  obtain ⟨c, D, D0, E', -, -, h1, h2⟩ := gamma hw inj MeasurableSet.univ h0
  exact h1 (measure_mono_null (t := Y.pX ⁻¹' {x | s D ≤ s (Y.rt u w x - c) ∧ Y.mX {x' | s D < s (Y.rt u w x' - Y.rt u w x)} = 0}) (fun m hm => ⟨(h2 m hm).1.ge, (h2 m hm).2⟩) (Y.pull_x0 (hat c D D0)))

/-! ### Theorem 13 -/

/-- **Remark C'** -/
lemma lemC' (h : ∀ v, At Y.mA (Y.vA v)) (v : Fin 4 → K) : ∃ f g : ℕ → K, ∀ᵐ m ∂Y.mM, Y.vS v m ≠ 0 →
    (∃ l, ap (Y.vS v m) (Y.vA v (Y.pA m) + f l)) ∨ ∃ l, ap (Y.vS v m) (Y.vB v (Y.pB m) + g l) := by
  obtain ⟨f, g, k, h1⟩ := Y.lemC v
  obtain ⟨p, hp⟩ := Y.quA (Y.iA v)
  have h2 : ∀ᵐ m ∂Y.mM, ∀ l, s (Y.vS v m) = s (k l) → Y.mA {a | s (k l) ≤ s (Y.vA v a + Y.vB v (Y.pB m))} ≠ 0 := ae_all_iff.mpr fun l =>
    Y.cls_ba (E := {m | s (Y.vS v m) = s (k l)}) (meas_seq (Y.iS v) (Int.const _)) (fun b => {a | s (k l) ≤ s (Y.vA v a + Y.vB v b)}) fun m hm b hb => by
      have e : Y.vB v (Y.pB m) = Y.vB v b := eqv.ev hb (Y.iB v)
      show s (k l) ≤ s (Y.vA v (Y.pA m) + Y.vB v b)
      rw [← e]; exact (hm : s (Y.vS v m) = s (k l)).ge
  have h3 : ∀ᵐ m ∂Y.mM, ∀ l l', k l ≠ 0 → s (k l) ≤ s (Y.vA v (Y.pA m) - p l') → Y.mA {a' | s (k l) < s (Y.vA v a' - Y.vA v (Y.pA m))} ≠ 0 :=
    ae_all_iff.mpr fun l => ae_all_iff.mpr fun l' => by
      by_cases k0 : k l = 0
      · exact ae_of_all _ fun m h => absurd k0 h
      have : Y.mM (Y.pA ⁻¹' {x | s (k l) ≤ s (Y.vA v x - p l') ∧ Y.mA {x' | s (k l) < s (Y.vA v x' - Y.vA v x)} = 0}) = 0 :=
        nonpos_iff_eq_zero.mp ((pull_le Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM _).trans_eq (h v (p l') (k l) k0))
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm _ h4 h5 using hm ⟨h4, h5⟩
  refine ⟨f, fun i => if i % 2 = 0 then g (i / 2) else p (i / 2), ?_⟩
  filter_upwards [h1, h2, h3] with m h1 h2 h3 h0
  rcases h1 h0 with h4 | ⟨l, h4⟩ | ⟨l, h4⟩
  · exact Or.inl h4
  · refine Or.inr ⟨2 * l, ?_⟩
    simpa using h4
  · right
    have k0 : k l ≠ 0 := fun e => h0 (s_top.mp (by rw [h4, e]; exact s_top.mpr rfl))
    obtain ⟨l', hl'⟩ := hp.cball (-Y.vB v (Y.pB m)) (s (k l)) (by simp only [sub_neg_eq_add]; exact h2 l h4)
    rw [sub_neg_eq_add] at hl'
    have h5 : s (k l) ≤ s (Y.vA v (Y.pA m) - p l') := by
      rw [show Y.vA v (Y.pA m) - p l' = Y.vS v m - (p l' + Y.vB v (Y.pB m)) by unfold vS; ring]; exact s_sub h4.ge hl'
    obtain ⟨j, hj⟩ := hp.ball (Y.vA v (Y.pA m)) (s (k l)) (h3 l l' k0 h5)
    refine ⟨2 * j + 1, ?_⟩
    have e : (if (2 * j + 1) % 2 = 0 then g ((2 * j + 1) / 2) else p ((2 * j + 1) / 2)) = p j := by
      rw [if_neg (by omega)]; congr 1; omega
    rw [e, show Y.vB v (Y.pB m) + p j = Y.vS v m + (p j - Y.vA v (Y.pA m)) by unfold vS; ring]
    exact (ap_of_lt (by rw [h4]; exact hj)).symm

/-- not both values are functions of `b`, up to `≈` -/
lemma nb_ap (p q : Fin 4 → K) {E : Set (Pt Y.M)} (hE : MeasurableSet E) (nz : ∀ m ∈ E, Y.vX q (Y.pX m) ≠ 0)
    (sm : ∀ m ∈ E, Y.mX {x | ap (Y.rt p q x) (Y.rt p q (Y.pX m))} = 0) {τ : Pt Y.B → K} (hτ : Int τ) :
    ∀ᵐ m ∂Y.mM, m ∈ E → ¬ ap (Y.vS p m / Y.vS q m) (τ (Y.pB m)) := by
  have mE : MeasurableSet (E ∩ {m | ap (Y.rt p q (Y.pX m)) (τ (Y.pB m))}) := hE.inter (meas_ap (Y.irtm p q) (hτ.comp Y.b))
  have h1 := Y.cls_bx mE (fun b => {x | ap (Y.rt p q x) (τ b)}) fun m hm b hb => by
    have e : τ (Y.pB m) = τ b := eqv.ev hb hτ
    show ap (Y.rt p q (Y.pX m)) (τ b); rw [← e]; exact hm.2
  filter_upwards [h1, Y.near p q hτ] with m h2 h3 hm hs
  have h4 : ap (Y.rt p q (Y.pX m)) (τ (Y.pB m)) := (h3 (nz m hm)).2.ap hs
  exact h2 ⟨hm, h4⟩ (measure_mono_null (fun x hx => ap.trans hx h4.symm) (sm m hm))
lemma na_ap (p q : Fin 4 → K) {E : Set (Pt Y.M)} (hE : MeasurableSet E) (nz : ∀ m ∈ E, Y.vX q (Y.pX m) ≠ 0)
    (sm : ∀ m ∈ E, Y.mX {x | ap (Y.rt p q x) (Y.rt p q (Y.pX m))} = 0) {τ : Pt Y.A → K} (hτ : Int τ) :
    ∀ᵐ m ∂Y.mM, m ∈ E → ¬ ap (Y.vS p m / Y.vS q m) (τ (Y.pA m)) := by
  have := nb_ap (Y := Y.swap) p q hE nz sm (τ := τ) hτ
  simp only [swap_vS] at this
  exact this

/-- a function of `a` that has the size of a function of `b` is constant up to `≈`, from a countable list -/
lemma const_a (h : ∀ v, At Y.mA (Y.vA v)) (v : Fin 4 → K) (f : K) {τ : Pt Y.B → K} (hτ : Int τ) :
    ∃ e : ℕ → K, ∀ᵐ m ∂Y.mM, Y.vA v (Y.pA m) + f ≠ 0 → s (Y.vA v (Y.pA m) + f) = s (τ (Y.pB m)) → ∃ j, ap (Y.vA v (Y.pA m) + f) (e j) := by
  obtain ⟨p, hp⟩ := Y.quA (Y.iA v)
  refine ⟨fun j => p j + f, ?_⟩
  have h1 := Y.cls_ba (E := {m | s (Y.vA v (Y.pA m) + f) = s (τ (Y.pB m))}) (meas_seq (((Y.iA v).comp Y.a).add (Int.const _)) (hτ.comp Y.b)) (fun b => {a | s (Y.vA v a + f) = s (τ b)}) fun m hm b hb => by
    have e : τ (Y.pB m) = τ b := eqv.ev hb hτ
    show s (Y.vA v (Y.pA m) + f) = s (τ b)
    rw [← e]; exact hm
  have h3 : ∀ᵐ m ∂Y.mM, ∀ l, p l + f ≠ 0 → s (p l + f) ≤ s (Y.vA v (Y.pA m) - -f) → Y.mA {a' | s (p l + f) < s (Y.vA v a' - Y.vA v (Y.pA m))} ≠ 0 :=
    ae_all_iff.mpr fun l => by
      by_cases k0 : p l + f = 0
      · exact ae_of_all _ fun m h => absurd k0 h
      have : Y.mM (Y.pA ⁻¹' {x | s (p l + f) ≤ s (Y.vA v x - -f) ∧ Y.mA {x' | s (p l + f) < s (Y.vA v x' - Y.vA v x)} = 0}) = 0 :=
        nonpos_iff_eq_zero.mp ((pull_le Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM _).trans_eq (h v (-f) (p l + f) k0))
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm _ h4 h5 using hm ⟨h4, h5⟩
  filter_upwards [h1, h3] with m h1 h3 h0 hs
  have t0 : s (τ (Y.pB m)) ≠ ⊤ := by rw [← hs]; exact fun e => h0 (s_top.mp e)
  obtain ⟨l, hl⟩ := hp.shell (-f) t0 (by simp only [sub_neg_eq_add]; exact h1 hs)
  rw [sub_neg_eq_add] at hl
  have k0 : p l + f ≠ 0 := fun e => t0 (by rw [← hl, e]; exact s_top.mpr rfl)
  obtain ⟨j, hj⟩ := hp.ball (Y.vA v (Y.pA m)) (s (p l + f)) (h3 l k0 (by rw [sub_neg_eq_add, hl, hs]))
  refine ⟨j, ?_⟩
  show ap _ (p j + f)
  rw [show p j + f = (Y.vA v (Y.pA m) + f) + (p j - Y.vA v (Y.pA m)) by ring]
  exact (ap_of_lt (by rw [hs, ← hl]; exact hj)).symm

/-- **Theorem 13 in the limit** (for the `a`) -/
theorem thm13 {u w : Fin 4 → K} (hw : ∀ x, Y.vX w x ≠ 0) (inj : Y.Inj (Y.rt u w)) (h : ∀ v, At Y.mA (Y.vA v)) : Y.mM Set.univ = 0 := by
  classical
  by_contra h0
  obtain ⟨c, D, D0, E, -, mE, E0, hE⟩ := gamma hw inj MeasurableSet.univ h0
  let p := u - c • w
  let q := D • w
  have hq : ∀ x, Y.vX q x ≠ 0 := fun x => by rw [show Y.vX q x = D * Y.vX w x from vX_smul _ _ _]; exact mul_ne_zero D0 (hw x)
  have r : ∀ x, Y.rt p q x = (Y.rt u w x - c) / D := fun x => by
    rw [← vX_ratio u w c x (hw x)]
    show Y.vX p x / Y.vX (D • w) x = _
    rw [vX_smul, div_div, mul_comm D]
  have s1 : ∀ m ∈ E, s (Y.rt p q (Y.pX m)) = s (1 : K) := fun m hm => by rw [r, s_div, (hE m hm).1, ← s_div, div_self D0]
  have sm : ∀ m ∈ E, Y.mX {x | ap (Y.rt p q x) (Y.rt p q (Y.pX m))} = 0 := fun m hm => measure_mono_null (fun x hx => by
    have hx : s (Y.rt p q (Y.pX m)) < s (Y.rt p q x - Y.rt p q (Y.pX m)) := hx
    rw [s1 m hm, r, r, ← sub_div, sub_sub_sub_cancel_right] at hx
    show s D < s (Y.rt u w x - Y.rt u w (Y.pX m))
    have := (s_mul_lt D0).mpr hx
    rwa [one_mul, div_mul_cancel₀ _ D0] at this) (hE m hm).2
  obtain ⟨fp, gp, hp'⟩ := lemC' h p
  obtain ⟨fq, gq, hq'⟩ := lemC' h q
  have aa : ∀ᵐ m ∂Y.mM, ∀ l l', m ∈ E → ¬ ap (Y.vS p m / Y.vS q m) ((Y.vA p (Y.pA m) + fp l) / (Y.vA q (Y.pA m) + fq l')) := ae_all_iff.mpr fun l => ae_all_iff.mpr fun l' =>
    na_ap p q mE (fun m _ => hq _) sm (τ := fun a => (Y.vA p a + fp l) / (Y.vA q a + fq l')) (((Y.iA p).add (Int.const _)).div ((Y.iA q).add (Int.const _)))
  have bb : ∀ᵐ m ∂Y.mM, ∀ l l', m ∈ E → ¬ ap (Y.vS p m / Y.vS q m) ((Y.vB p (Y.pB m) + gp l) / (Y.vB q (Y.pB m) + gq l')) := ae_all_iff.mpr fun l => ae_all_iff.mpr fun l' =>
    nb_ap p q mE (fun m _ => hq _) sm (τ := fun a => (Y.vB p a + gp l) / (Y.vB q a + gq l')) (((Y.iB p).add (Int.const _)).div ((Y.iB q).add (Int.const _)))
  choose e1 he1 using fun l l' => const_a h p (fp l) (τ := fun b => Y.vB q b + gq l') ((Y.iB q).add (Int.const _))
  choose e2 he2 using fun l l' => const_a h q (fq l) (τ := fun b => Y.vB p b + gp l') ((Y.iB p).add (Int.const _))
  have c1 : ∀ᵐ m ∂Y.mM, ∀ l l' j, m ∈ E → ¬ ap (Y.vS p m / Y.vS q m) (e1 l l' j / (Y.vB q (Y.pB m) + gq l')) := ae_all_iff.mpr fun l => ae_all_iff.mpr fun l' => ae_all_iff.mpr fun j =>
    nb_ap p q mE (fun m _ => hq _) sm (τ := fun a => e1 l l' j / (Y.vB q a + gq l')) ((Int.const _).div ((Y.iB q).add (Int.const _)))
  have c2 : ∀ᵐ m ∂Y.mM, ∀ l l' j, m ∈ E → ¬ ap (Y.vS p m / Y.vS q m) ((Y.vB p (Y.pB m) + gp l') / e2 l l' j) := ae_all_iff.mpr fun l => ae_all_iff.mpr fun l' => ae_all_iff.mpr fun j =>
    nb_ap p q mE (fun m _ => hq _) sm (τ := fun a => (Y.vB p a + gp l') / e2 l l' j) (((Y.iB p).add (Int.const _)).div (Int.const _))
  have he1' := ae_all_iff.mpr fun l => ae_all_iff.mpr fun l' => he1 l l'
  have he2' := ae_all_iff.mpr fun l => ae_all_iff.mpr fun l' => he2 l l'
  refine E0 (null_ae (hp'.and (hq'.and (aa.and (bb.and (c1.and (c2.and (he1'.and (he2'.and (Y.near p q (τ := fun _ => 1) (Int.const _))))))))) ) ?_)
  rintro m hm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨q0, n1⟩ := h9 (hq _)
  have sz : s (Y.vS p m / Y.vS q m) = s (1 : K) := (n1.sizes one_ne_zero).2 (s1 m hm)
  have p0 : Y.vS p m ≠ 0 := fun e => by
    rw [e, zero_div, s_top.mpr rfl] at sz; exact one_ne_zero (s_top.mp sz.symm)
  have sz' : s (Y.vS p m) = s (Y.vS q m) := by
    have := (s_mul_eq q0).mpr sz; rwa [div_mul_cancel₀ _ q0, one_mul] at this
  rcases h1 p0 with ⟨l, hl⟩ | ⟨l, hl⟩ <;> rcases h2 q0 with ⟨l', hl'⟩ | ⟨l', hl'⟩
  · exact h3 l l' hm (hl.div hl')
  · obtain ⟨j, hj⟩ := h7 l l' hl.ne (by rw [← hl.size, sz', hl'.size])
    exact h5 l l' j hm ((hl.trans hj).div hl')
  · obtain ⟨j, hj⟩ := h8 l' l hl'.ne (by rw [← hl'.size, ← sz', hl.size])
    exact h6 l' l j hm (hl.div (hl'.trans hj))
  · exact h4 l l' hm (hl.div hl')
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.gamma
#print axioms Shapes.Loeb.Sys.thm13
