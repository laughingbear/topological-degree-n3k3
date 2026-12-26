import LeanShapes.Hole
import LeanShapes.Point
import LeanShapes.Lower

/-!
# Second task, part 5: `12 |deg| ≤ 2n² - 7n` for every shape with `n ≥ 6` corners, and `c* ≤ 1/6`
-/
open Finset Filter Topology TwoPolygons

namespace Shapes

/-! ## General position by a small change of the map -/

section generic
variable {X : Finset V5}

abbrev PX (X : Finset V5) := (X → V4) × V4

open Classical in
/-- the vertex map given by a point of the parameter space -/
noncomputable def mapOf (θ : PX X) (a : V5) : V4 := if h : a ∈ X then θ.1 ⟨a, h⟩ else 0

lemma mapOf_mem (θ : PX X) {a : V5} (h : a ∈ X) : mapOf θ a = θ.1 ⟨a, h⟩ := dif_pos h

lemma an_mapOf (a : V5) : An (fun θ : PX X => mapOf θ a) := by
  by_cases h : a ∈ X
  · simp only [mapOf_mem _ h]; exact An.lin (by fun_prop) fun _ _ _ => rfl
  · have : (fun θ : PX X => mapOf θ a) = fun _ => 0 := by funext θ; exact dif_neg h
    rw [this]; exact ⟨continuous_const, fun _ _ _ _ => analyticAt_const⟩

lemma an_x : An (fun θ : PX X => θ.2) := An.lin (by fun_prop) fun _ _ _ => rfl
lemma an_const (z : V4) : An (fun _ : PX X => z) := ⟨continuous_const, fun _ _ _ _ => analyticAt_const⟩

lemma cov_stable' {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {a b c d : E → V4} (ha : An a) (hb : An b) (hc : An c) (hd : An d) {z : V4} {x : E}
    (r : Reg (a x) (b x) (c x) (d x) z) : ∀ᶠ y in 𝓝 x, cov (a y) (b y) (c y) (d y) z = cov (a x) (b x) (c x) (d x) z := by
  have hz : An (fun _ : E => z) := ⟨continuous_const, fun _ _ _ _ => analyticAt_const⟩
  have n0 := nb_ev ha hb hc hd r.h0
  have n1 := nb_ev hz hb hc hd r.h1
  have n2 := nb_ev ha hz hc hd r.h2
  have n3 := nb_ev ha hb hz hd r.h3
  have n4 := nb_ev ha hb hc hz r.h4
  filter_upwards [n0, n1, n2, n3, n4] with θ m0 m1 m2 m3 m4
  rw [cov_eq ⟨m0.1, m1.1, m2.1, m3.1, m4.1⟩, cov_eq r, m0.2, m1.2, m2.2, m3.2, m4.2]

/-- total general position of the map `C` on `X`, the counting point `z` and an extra point `x` -/
structure Tot (X : Finset V5) (C : V5 → V4) (x z : V4) : Prop where
  t4 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → D (C a) (C b) (C c) (C d) ≠ 0
  tz : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → D z (C a) (C b) (C c) ≠ 0
  tx : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → D x (C a) (C b) (C c) ≠ 0
  txz : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → D x z (C a) (C b) ≠ 0

lemma OD_imp {E : Type*} [TopologicalSpace E] {p : Prop} {S : E → Prop} (h : p → OD {x | S x}) : OD {x | p → S x} := by
  by_cases hp : p
  · convert h hp using 1; ext x; simp [hp]
  · convert OD.univ (E := E) using 1; ext x; simp [hp]

lemma OD_ball {E J : Type*} [TopologicalSpace E] (X : Finset J) {S : J → E → Prop} (h : ∀ a ∈ X, OD {x | S a x}) :
    OD {x | ∀ a ∈ X, S a x} := OD.ball X h

/-- general maps are dense -/
lemma OD_tot {z p q r : V4} (hz : D z p q r ≠ 0) : OD {θ : PX X | Tot X (mapOf θ) θ.2 z} := by
  classical
  have wit : ∀ g : V5 → V4, ∀ w : V4, ∀ a ∈ X, mapOf ((fun a : X => g a), w) a = g a := fun g w a ha => by
    rw [mapOf_mem _ ha]
  have e4 : D e0 TwoPolygons.e1 TwoPolygons.e2 e3 ≠ 0 := by
    simp [D_eq, e0, TwoPolygons.e1, TwoPolygons.e2, e3]
  have s1 : OD {θ : PX X | ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      D (mapOf θ a) (mapOf θ b) (mapOf θ c) (mapOf θ d) ≠ 0} := by
    refine OD_ball X fun a ha => OD_ball X fun b hb => OD_ball X fun c hc => OD_ball X fun d hd => ?_
    refine OD_imp fun h1 => OD_imp fun h2 => OD_imp fun h3 => OD_imp fun h4 => OD_imp fun h5 => OD_imp fun h6 => ?_
    let g : V5 → V4 := fun x => if x = a then e0 else if x = b then TwoPolygons.e1 else if x = c then TwoPolygons.e2 else e3
    refine OD_D (an_mapOf a) (an_mapOf b) (an_mapOf c) (an_mapOf d) ⟨((fun a : X => g a), 0), ?_⟩
    rw [wit g 0 a ha, wit g 0 b hb, wit g 0 c hc, wit g 0 d hd]
    simpa [g, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm] using e4
  have s2 : OD {θ : PX X | ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c →
      D z (mapOf θ a) (mapOf θ b) (mapOf θ c) ≠ 0} := by
    refine OD_ball X fun a ha => OD_ball X fun b hb => OD_ball X fun c hc => ?_
    refine OD_imp fun h1 => OD_imp fun h2 => OD_imp fun h3 => ?_
    let g : V5 → V4 := fun x => if x = a then p else if x = b then q else r
    refine OD_D (an_const z) (an_mapOf a) (an_mapOf b) (an_mapOf c) ⟨((fun a : X => g a), 0), ?_⟩
    rw [wit g 0 a ha, wit g 0 b hb, wit g 0 c hc]
    simpa [g, h1.symm, h2.symm, h3.symm] using hz
  have s3 : OD {θ : PX X | ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c →
      D θ.2 (mapOf θ a) (mapOf θ b) (mapOf θ c) ≠ 0} := by
    refine OD_ball X fun a ha => OD_ball X fun b hb => OD_ball X fun c hc => ?_
    refine OD_imp fun h1 => OD_imp fun h2 => OD_imp fun h3 => ?_
    let g : V5 → V4 := fun x => if x = a then p else if x = b then q else r
    refine OD_D an_x (an_mapOf a) (an_mapOf b) (an_mapOf c) ⟨((fun a : X => g a), z), ?_⟩
    rw [wit g z a ha, wit g z b hb, wit g z c hc]
    simpa [g, h1.symm, h2.symm, h3.symm] using hz
  have s4 : OD {θ : PX X | ∀ a ∈ X, ∀ b ∈ X, a ≠ b → D θ.2 z (mapOf θ a) (mapOf θ b) ≠ 0} := by
    refine OD_ball X fun a ha => OD_ball X fun b hb => OD_imp fun h1 => ?_
    let g : V5 → V4 := fun x => if x = a then q else r
    refine OD_D an_x (an_const z) (an_mapOf a) (an_mapOf b) ⟨((fun a : X => g a), p), ?_⟩
    rw [wit g p a ha, wit g p b hb]
    have : D p z q r ≠ 0 := by rw [D_swap12]; exact neg_ne_zero.mpr hz
    simpa [g, h1.symm] using this
  have := s1.inter (s2.inter (s3.inter s4))
  convert this using 1
  ext θ
  exact ⟨fun h => ⟨h.t4, h.tz, h.tx, h.txz⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Every general vertex map can be replaced by a totally general one with the same degree. -/
lemma exists_total (hX : Config X) (h5 : 5 ≤ X.card) (hall : (surf X hX h5).verts = X) {C : V5 → V4} {z : V4}
    (hC : General X C z) : ∃ C' x, Tot X C' x z ∧ shapeDegree X hX h5 C' z = shapeDegree X hX h5 C z := by
  classical
  obtain ⟨t, ht⟩ : (surf X hX h5).facets.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : (surf X hX h5).verts = ∅ := by unfold Surface.verts; rw [h]; rfl
    rw [hall] at this; rw [this] at h5; simp at h5
  obtain ⟨w, _, hw⟩ := Surface.exists_enum ht
  have hz := (hC (w 0) (w 1) (w 2) (w 3) (by rw [hw]; exact mem_facets.mp ht)).h1
  let θ0 : PX X := ((fun a : X => C a), 0)
  have e0 : ∀ a ∈ X, mapOf θ0 a = C a := fun a ha => by rw [mapOf_mem _ ha]
  have hmem : ∀ f ∈ (surf X hX h5).flags, ∀ i, f i ∈ X := by
    intro f hf i
    have h := (mem_facets.mp (Surface.mem_flags.mp hf)).1
    apply h; fin_cases i <;> simp
  have ev : ∀ᶠ θ in 𝓝 θ0, ∀ f ∈ (surf X hX h5).flags,
      cov (mapOf θ (f 0)) (mapOf θ (f 1)) (mapOf θ (f 2)) (mapOf θ (f 3)) z
        = cov (mapOf θ0 (f 0)) (mapOf θ0 (f 1)) (mapOf θ0 (f 2)) (mapOf θ0 (f 3)) z := by
    rw [Filter.eventually_all_finset]
    intro f hf
    refine cov_stable' (an_mapOf _) (an_mapOf _) (an_mapOf _) (an_mapOf _) ?_
    rw [e0 _ (hmem f hf 0), e0 _ (hmem f hf 1), e0 _ (hmem f hf 2), e0 _ (hmem f hf 3)]
    exact hC _ _ _ _ (mem_facets.mp (Surface.mem_flags.mp hf))
  obtain ⟨θ, h1, h2⟩ := ((mem_closure_iff_frequently.mp ((OD_tot (X := X) hz).2 θ0)).and_eventually ev).exists
  refine ⟨mapOf θ, θ.2, h1, ?_⟩
  have a := Surface.degree_flags (orient X hX h5) (mapOf θ) z
  have b := Surface.degree_flags (orient X hX h5) C z
  have c : ∑ f ∈ (surf X hX h5).flags, Surface.Q (orient X hX h5) (mapOf θ) z f
      = ∑ f ∈ (surf X hX h5).flags, Surface.Q (orient X hX h5) C z f := by
    refine sum_congr rfl fun f hf => ?_
    unfold Surface.Q
    rw [h2 f hf, e0 _ (hmem f hf 0), e0 _ (hmem f hf 1), e0 _ (hmem f hf 2), e0 _ (hmem f hf 3)]
  rw [c, ← b] at a
  unfold shapeDegree
  linarith

end generic

/-! ## The sum -/

section main
variable {X : Finset V5} (hX : Config X) (h6 : 6 ≤ X.card) (h5 : 5 ≤ X.card) (hall : (surf X hX h5).verts = X)

open Classical in
/-- one corner -/
lemma one_corner {C : V5 → V4} {x u : V4} (T : Tot X C x u) {v : V5} (hv : v ∈ X) (h6 : 6 ≤ X.card)
    (hall : (surf X hX h5).verts = X) :
    24 * ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v),
        Surface.sg (orient X hX h5) f * phi (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) u ≤
      48 * (((surf X hX h5).edges.filter fun e => v ∈ e).card
        + ((X.powersetCard 2).filter fun e => EdgeOf (X.erase v) e ∧ ¬ EdgeOf X e).card - 3)
      + 4 * ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v), Surface.ss (orient X hX h5) C f := by
  have hX' := hX.mono (erase_subset v X)
  have h5' := erase_card5 h6 hv
  have fm : ∀ f, (surf (X.erase v) hX' h5').IsFlag f → (∀ i, f i ∈ X ∧ f i ≠ v) ∧ Function.Injective f := by
    intro f hf
    have hsub := (mem_facets.mp hf).1
    refine ⟨fun i => ?_, hf.inj⟩
    have : f i ∈ X.erase v := by apply hsub; fin_cases i <;> simp
    exact ⟨(mem_erase.mp this).2, (mem_erase.mp this).1⟩
  have cb := Surface.corner_bound (orient X hX h5) (orient (X.erase v) hX' h5') (v := v) (C := C) (u := u)
    (fun f hf hfv => keep_flag hX h6 hv hf hfv) (fun f hf i => new_flag_ne hX h6 hv hf i)
    (fun f hf => by
      obtain ⟨m, inj⟩ := fm f hf
      exact T.t4 _ (m 0).1 _ (m 1).1 _ (m 2).1 _ (m 3).1 (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
        (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)))
    (fun f hf => by
      obtain ⟨m, inj⟩ := fm f hf
      exact T.t4 _ hv _ (m 1).1 _ (m 2).1 _ (m 3).1 (m 1).2.symm (m 2).2.symm (m 3).2.symm
        (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)))
    (fun f hf => by
      obtain ⟨m, inj⟩ := fm f hf
      rw [D_swap12]
      exact neg_ne_zero.mpr (T.tz _ hv _ (m 2).1 _ (m 3).1 (m 2).2.symm (m 3).2.symm (inj.ne (by decide))))
  have hc := hole_count hX h6 hv hall
  have e1 : ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v),
        Surface.sg (orient X hX h5) f * phi (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) u
      = ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v),
        Surface.sg (orient X hX h5) f * phi (C v) (C (f 1)) (C (f 2)) (C (f 3)) u :=
    sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
  have e2 : ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v), Surface.ss (orient X hX h5) C f
      = ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v), Surface.sg (orient X hX h5) f *
        (SignType.sign (D (C v) (C (f 1)) (C (f 2)) (C (f 3))) : ℤ) :=
    sum_congr rfl fun f hf => by unfold Surface.ss; rw [(mem_filter.mp hf).2]
  rw [e1, e2]
  convert cb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℤ) ≤ 2)) _) using 1
  ring

/-- `12 deg ≤ 2n² - 7n` in total general position -/
lemma twelve_total {C : V5 → V4} {x z : V4} (T : Tot X C x z) (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) :
    12 * shapeDegree X hX h5 C z ≤ 2 * (X.card : ℤ) ^ 2 - 7 * X.card := by
  classical
  set K := surf X hX h5 with hK
  set o := orient X hX h5 with ho
  have Tn : Tot X C x (-z) := by
    refine ⟨T.t4, fun a ha b hb c hc h1 h2 h3 => ?_, T.tx, fun a ha b hb h1 => ?_⟩
    · rw [D_neg1]; exact neg_ne_zero.mpr (T.tz a ha b hb c hc h1 h2 h3)
    · rw [D_neg2]; exact neg_ne_zero.mpr (T.txz a ha b hb h1)
  have gx : ∀ u, Tot X C x u → Surface.Gx K C x u := by
    intro u T
    have h : ∀ a b c d, ({a, b, c, d} : Finset V5) ∈ K.facets → (a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X) ∧
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
      intro a b c d hf
      have hs := (mem_facets.mp hf).1
      exact ⟨⟨hs (by simp), hs (by simp), hs (by simp), hs (by simp)⟩, Surface.facet_ne hf⟩
    constructor <;> intro a b c d hf <;> obtain ⟨⟨m1, m2, m3, m4⟩, n1, n2, n3, n4, n5, n6⟩ := h a b c d hf
    · exact T.t4 a m1 b m2 c m3 d m4 n1 n2 n3 n4 n5 n6
    · exact T.tx a m1 b m2 c m3 n1 n2 n4
    · exact T.tz a m1 b m2 c m3 n1 n2 n4
    · exact T.txz a m1 b m2 n1
  have g1 := gx z T
  have g2 := gx (-z) Tn
  -- the degree at `z` and at `-z`
  have dd : Surface.degree o C (-z) = Surface.degree o C z := Surface.degree_indep o g2 g1
  have pb := Surface.point_bound o (C := C) (u := z) (fun f hf => g1.h0 _ _ _ _ hf) (fun f hf => by
    have : ({f 1, f 2, f 3, f 0} : Finset V5) ∈ K.facets := by
      have e : ({f 1, f 2, f 3, f 0} : Finset V5) = {f 0, f 1, f 2, f 3} := by reord
      rw [e]; exact hf
    exact g1.hu _ _ _ _ this)
  rw [dd] at pb
  have f0 : ∀ f ∈ K.flags, f 0 ∈ X := fun f hf => (mem_facets.mp (Surface.mem_flags.mp hf)).1 (by simp)
  -- sum over the corners
  have sumup : ∀ u, Tot X C x u → 24 * Surface.AA o C u ≤ 48 * (2 * K.edges.card
      + 4 * ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e).card - 3 * X.card) + 4 * ∑ f ∈ K.flags, Surface.ss o C f := by
    intro u T
    have h := sum_le_sum fun v hv => one_corner hX h5 T hv h6 hall
    simp only [← mul_sum, sum_add_distrib, sum_sub_distrib] at h
    rw [sum_fiberwise_of_maps_to f0, sum_fiberwise_of_maps_to f0] at h
    have s1 : ∑ v ∈ X, (K.edges.filter fun e => v ∈ e).card = 2 * K.edges.card := by
      have := sum_edges_at K; rwa [hall] at this
    have s2 := sum_missing hX h6
    have s1' : ∑ v ∈ X, ((K.edges.filter fun e => v ∈ e).card : ℤ) = 2 * K.edges.card := by exact_mod_cast s1
    have s2' : ∑ v ∈ X, (((X.powersetCard 2).filter fun e => EdgeOf (X.erase v) e ∧ ¬ EdgeOf X e).card : ℤ)
        ≤ 4 * ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e).card := by exact_mod_cast s2
    rw [sum_const, nsmul_eq_mul] at h
    change 24 * Surface.AA o C u ≤ _ at h
    linarith
  have b1 := sumup z T
  have b2 := sumup (-z) Tn
  have b3 := Surface.sum_ss o (C := C) fun f hf => g1.h0 _ _ _ _ hf
  have b4 := Surface.card_flags (K := K)
  have b5 := euler hX h5
  rw [hall] at b5
  change K.edges.card = K.facets.card + X.card at b5
  -- edges and missing pairs together
  have b6 : K.edges.card + ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e).card = X.card.choose 2 := by
    rw [← card_powersetCard, ← card_filter_add_card_filter_not (s := X.powersetCard 2) (fun e => EdgeOf X e)]
    congr 2
    ext e
    rw [mem_filter, mem_powersetCard]
    constructor
    · intro he
      have he := mem_edges_surf.mp he
      obtain ⟨t, ht, het, h2⟩ := he
      exact ⟨⟨het.trans ht.1, h2⟩, t, ht, het, h2⟩
    · rintro ⟨_, he⟩; exact mem_edges_surf.mpr he
  have b7 : 2 * (X.card.choose 2 : ℤ) = (X.card : ℤ) ^ 2 - X.card := by
    have h1 : ((X.card.choose 2 : ℕ) : ℚ) = X.card * (X.card - 1) / 2 := Nat.cast_choose_two ℚ X.card
    have h2 : (2 : ℚ) * (X.card.choose 2 : ℕ) = (X.card : ℚ) ^ 2 - X.card := by rw [h1]; ring
    exact_mod_cast h2
  have b5' : (K.edges.card : ℤ) = K.facets.card + X.card := by exact_mod_cast b5
  have b6' : (K.edges.card : ℤ) + ((X.powersetCard 2).filter fun e => ¬ EdgeOf X e).card = X.card.choose 2 := by
    exact_mod_cast b6
  have b8 : (0 : ℤ) ≤ Surface.negF o C := Nat.cast_nonneg _
  rw [b3, b4] at b1 b2
  change 12 * Surface.degree o C z ≤ _
  linarith

/-- reflection of 4-space -/
def refl4 (a : V4) : V4 := ![- a 0, a 1, a 2, a 3]

lemma D_refl (a b c d : V4) : D (refl4 a) (refl4 b) (refl4 c) (refl4 d) = - D a b c d := by
  simp only [D_eq, refl4, Matrix.cons_val]; ring

lemma refl4_refl4 (a : V4) : refl4 (refl4 a) = a := by
  funext i; fin_cases i <;> simp [refl4]

lemma refl4_comb (α β γ δ : ℝ) (a b c d : V4) : refl4 (α • a + β • b + γ • c + δ • d)
    = α • refl4 a + β • refl4 b + γ • refl4 c + δ • refl4 d := by
  funext i; fin_cases i <;> simp [refl4] <;> ring

lemma cov_refl (a b c d z : V4) : cov (refl4 a) (refl4 b) (refl4 c) (refl4 d) (refl4 z) = - cov a b c d z := by
  classical
  have h : Covers (refl4 a) (refl4 b) (refl4 c) (refl4 d) (refl4 z) ↔ Covers a b c d z := by
    constructor
    · rintro ⟨α, β, γ, δ, h1, h2, h3, h4, h⟩
      refine ⟨α, β, γ, δ, h1, h2, h3, h4, ?_⟩
      have := congrArg refl4 h
      rwa [refl4_comb, refl4_refl4, refl4_refl4, refl4_refl4, refl4_refl4, refl4_refl4] at this
    · rintro ⟨α, β, γ, δ, h1, h2, h3, h4, h⟩
      exact ⟨α, β, γ, δ, h1, h2, h3, h4, by rw [h, refl4_comb]⟩
  unfold cov
  rw [D_refl, sgn_neg]
  by_cases hc : Covers a b c d z
  · rw [ite_eq_left (h.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt h.mp hc), ite_eq_right hc, neg_zero]

lemma degree_refl (C : V5 → V4) (z : V4) :
    shapeDegree X hX h5 (fun a => refl4 (C a)) (refl4 z) = - shapeDegree X hX h5 C z := by
  have a := Surface.degree_flags (orient X hX h5) (fun a => refl4 (C a)) (refl4 z)
  have b := Surface.degree_flags (orient X hX h5) C z
  have c : ∑ f ∈ (surf X hX h5).flags, Surface.Q (orient X hX h5) (fun a => refl4 (C a)) (refl4 z) f
      = - ∑ f ∈ (surf X hX h5).flags, Surface.Q (orient X hX h5) C z f := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun f _ => ?_
    unfold Surface.Q; rw [cov_refl]; ring
  rw [c, ← b] at a
  unfold shapeDegree
  linarith

lemma General.refl {C : V5 → V4} {z : V4} (h : General X C z) : General X (fun a => refl4 (C a)) (refl4 z) := by
  intro a b c d ht
  obtain ⟨h0, h1, h2, h3, h4⟩ := h a b c d ht
  constructor <;> rw [D_refl] <;> apply neg_ne_zero.mpr <;> assumption

/-- **The new bound, explicit**: `12 |deg| ≤ 2n² - 7n` for every convex shape with `n ≥ 6` corners, every vertex map in
general position and every counting point.  No open hypothesis. -/
theorem twelve_degree_le (h6 : 6 ≤ X.card) (hall : (surf X hX h5).verts = X) {C : V5 → V4} {z : V4} (hC : General X C z) :
    12 * |shapeDegree X hX h5 C z| ≤ 2 * (X.card : ℤ) ^ 2 - 7 * X.card := by
  have one : ∀ (C : V5 → V4) (z : V4), General X C z → 12 * shapeDegree X hX h5 C z ≤ 2 * (X.card : ℤ) ^ 2 - 7 * X.card := by
    intro C z hC
    obtain ⟨C', x, T, e⟩ := exists_total hX h5 hall hC
    rw [← e]; exact twelve_total hX h5 T h6 hall
  have a := one C z hC
  have b := one _ _ hC.refl
  rw [degree_refl hX h5] at b
  rcases abs_cases (shapeDegree X hX h5 C z) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

end main

theorem maxDeg_le_sixth {n : ℕ} (hn : 6 ≤ n) : 12 * (maxDeg n : ℝ) ≤ 2 * (n : ℝ) ^ 2 - 7 * n := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have : (maxDeg n : ℝ) ≤ (2 * (n : ℝ) ^ 2 - 7 * n) / 12 := by
    refine maxDeg_le_of (by nlinarith) fun k hk => ?_
    obtain ⟨X, hX, h5, C, z, rfl, h2, h3, rfl⟩ := hk
    have := twelve_degree_le hX h5 hn h2 h3
    have t : (12 : ℝ) * |(shapeDegree X hX h5 C z : ℝ)| ≤ 2 * (X.card : ℝ) ^ 2 - 7 * X.card := by exact_mod_cast this
    rw [Nat.cast_natAbs, Int.cast_abs]; linarith
  linarith

/-- **`c* ≤ 1/6`** for all convex shapes, with no hypothesis. -/
theorem cstar_le_sixth : cstar ≤ 1 / 6 := by
  refine limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (a := 0) (Frequently.of_forall fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  have h := maxDeg_le_sixth hn
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- What is known without any hypothesis. -/
theorem cstar_bounds : 1 / 8 ≤ cstar ∧ cstar ≤ 1 / 6 := ⟨le_cstar, cstar_le_sixth⟩

end Shapes
