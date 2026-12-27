import Bend.Box21

/-!
# P1082: the contradiction in the limit
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
namespace Ctx
variable {Y : Ctx} {u : Fin 5 → Fin 5 → K}

/-- finite corners of a group -/
def fiS (f : Fin 5 → K) (S : ∀ i, Set (Pt (Y.P i))) (i : Fin 3) : Set (Pt (Y.P i)) := S i ∩ {y | Fi (Y.val i f y)}
/-- corners of a group on one real form -/
def pc (u : Fin 5 → Fin 5 → K) (f : Fin 5 → K) (S : ∀ i, Set (Pt (Y.P i))) (r : Fin 5 → ℝ) (i : Fin 3) : Set (Pt (Y.P i)) := fiS f S i ∩ {y | st (Y.val i f y) = dot r (Y.ub u i y)}

lemma mfiS {f : Fin 5 → K} {S : ∀ i, Set (Pt (Y.P i))} (mS : ∀ i, MeasurableSet (S i)) (i) : MeasurableSet (fiS f S i) := (mS i).inter (meas_fi (Y.iv i f))
lemma mpc {f : Fin 5 → K} {S : ∀ i, Set (Pt (Y.P i))} (mS : ∀ i, MeasurableSet (S i)) (r) (i) : MeasurableSet (pc u f S r i) :=
  (mfiS mS i).inter (measurableSet_eq_fun (meas_st (Y.iv i f)) (mub' u i r))

/-- **the gap**: the part of the box with finite values is nearly all of it -/
theorem gap_box {d : ℕ} {G : Set (Pt Y.M)} {V} (h : Y.Gd d u G V) {S : ∀ i, Set (Pt (Y.P i))} {ρ κ : ℝ} (hS : ∀ i, MeasurableSet (S i) ∧ S i ⊆ Y.used G i) (w : 0 < W S) (ρ0 : 0 < ρ)
    (κ1 : κ ≤ 0.0005) (near : (1 - κ) * (ρ * W S) ≤ Y.mM.real (bx G S)) (all : ∀ T : ∀ i, Set (Pt (Y.P i)), (∀ i, MeasurableSet (T i) ∧ T i ⊆ Y.used G i) → Y.mM.real (bx G T) ≤ ρ * W T)
    (f : Fin 5 → K) (big : 0.9995 * Y.mM.real (bx G S) ≤ Y.mM.real (bx G (fiS f S))) : Y.mM.real (bx G S) ≤ Y.mM.real (bx G (fiS f S)) + 5 * κ * (ρ * W S) := by
  classical
  have mS := fun i => (hS i).1
  have α := W_pos w
  have mF := mfiS (f := f) mS
  let N : ∀ i, Set (Pt (Y.P i)) := fun i => S i \ fiS f S i
  have mN : ∀ i, MeasurableSet (N i) := fun i => (mS i).diff (mF i)
  -- the four other kinds
  let T1 : ∀ i, Set (Pt (Y.P i)) := fun i => if i = 0 then fiS f S i else N i
  let T2 : ∀ i, Set (Pt (Y.P i)) := fun i => if i = 1 then fiS f S i else N i
  let T3 : ∀ i, Set (Pt (Y.P i)) := fun i => if i = 2 then fiS f S i else N i
  have good : ∀ T : ∀ i, Set (Pt (Y.P i)), (∀ i, T i = fiS f S i ∨ T i = N i) → ∀ i, MeasurableSet (T i) ∧ T i ⊆ Y.used G i := fun T hT i => by
    rcases hT i with e | e <;> rw [e]
    · exact ⟨mF i, Set.inter_subset_left.trans (hS i).2⟩
    · exact ⟨mN i, Set.sdiff_subset.trans (hS i).2⟩
  have g1 := good T1 fun i => by simp only [T1]; split_ifs <;> simp
  have g2 := good T2 fun i => by simp only [T2]; split_ifs <;> simp
  have g3 := good T3 fun i => by simp only [T3]; split_ifs <;> simp
  have g4 := good N fun i => Or.inr rfl
  have g0 := good (fiS f S) fun i => Or.inl rfl
  have cov : ∀ᵐ m ∂Y.mM, m ∈ bx G S → m ∈ bx G (fiS f S) ∪ (bx G T1 ∪ bx G T2 ∪ bx G T3 ∪ bx G N) := by
    filter_upwards [fi_third Y u f] with m hm ⟨hG, hs⟩
    have third := hm (h.fin m hG) (h.par m hG)
    have a : ∀ i, Fi (Y.val i f (Y.pi i m)) → Y.pi i m ∈ fiS f S i := fun i h => ⟨hs i, h⟩
    have b : ∀ i, ¬ Fi (Y.val i f (Y.pi i m)) → Y.pi i m ∈ N i := fun i h => ⟨hs i, fun h' => h h'.2⟩
    by_cases f0 : Fi (Y.val 0 f (Y.pi 0 m)) <;> by_cases f1 : Fi (Y.val 1 f (Y.pi 1 m)) <;> by_cases f2 : Fi (Y.val 2 f (Y.pi 2 m))
    · exact Or.inl ⟨hG, fun i => a i (third 0 1 (by decide) f0 f1 i)⟩
    · exact absurd (third 0 1 (by decide) f0 f1 2) f2
    · exact absurd (third 0 2 (by decide) f0 f2 1) f1
    · refine Or.inr (Or.inl (Or.inl (Or.inl ⟨hG, fun i => ?_⟩))); fin_cases i; exacts [a 0 f0, b 1 f1, b 2 f2]
    · exact absurd (third 1 2 (by decide) f1 f2 0) f0
    · refine Or.inr (Or.inl (Or.inl (Or.inr ⟨hG, fun i => ?_⟩))); fin_cases i; exacts [b 0 f0, a 1 f1, b 2 f2]
    · refine Or.inr (Or.inl (Or.inr ⟨hG, fun i => ?_⟩)); fin_cases i; exacts [b 0 f0, b 1 f1, a 2 f2]
    · refine Or.inr (Or.inr ⟨hG, fun i => ?_⟩); fin_cases i; exacts [b 0 f0, b 1 f1, b 2 f2]
  have sum : Y.mM.real (bx G S) ≤ Y.mM.real (bx G (fiS f S)) + (Y.mM.real (bx G T1) + Y.mM.real (bx G T2) + Y.mM.real (bx G T3) + Y.mM.real (bx G N)) := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae cov)).trans ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
    refine (measureReal_union_le _ _).trans (add_le_add_left ?_ _)
    refine (measureReal_union_le _ _).trans (add_le_add_left ?_ _)
    exact measureReal_union_le _ _
  -- ratios
  let s : Fin 3 → ℝ := fun i => (Y.mu i).real (fiS f S i) / (Y.mu i).real (S i)
  have s0 : ∀ i, 0 ≤ s i := fun i => by positivity
  have s1 : ∀ i, s i ≤ 1 := fun i => (div_le_one (α i)).mpr (measureReal_mono Set.inter_subset_left)
  have sN : ∀ i, (Y.mu i).real (N i) / (Y.mu i).real (S i) = 1 - s i := fun i => by
    have : (Y.mu i).real (N i) = (Y.mu i).real (S i) - (Y.mu i).real (fiS f S i) := measureReal_sdiff Set.inter_subset_left (mF i)
    rw [this, sub_div, div_self (α i).ne']
  have r0 : W (fiS f S) = W S * om (s 0 * s 1 * s 2) := W_ratio α
  have r1 : W T1 = W S * om (s 0 * (1 - s 1) * (1 - s 2)) := by rw [W_ratio α, ← sN 1, ← sN 2]; rfl
  have r2 : W T2 = W S * om ((1 - s 0) * s 1 * (1 - s 2)) := by rw [W_ratio α, ← sN 0, ← sN 2]; rfl
  have r3 : W T3 = W S * om ((1 - s 0) * (1 - s 1) * s 2) := by rw [W_ratio α, ← sN 0, ← sN 1]; rfl
  have r4 : W N = W S * om ((1 - s 0) * (1 - s 1) * (1 - s 2)) := by rw [W_ratio α, ← sN 0, ← sN 1, ← sN 2]
  have b0 := all _ g0; have b1 := all _ g1; have b2 := all _ g2; have b3 := all _ g3; have b4 := all _ g4
  rw [r0] at b0; rw [r1] at b1; rw [r2] at b2; rw [r3] at b3; rw [r4] at b4
  set Q := ρ * W S with hQ
  have Q0 : 0 < Q := mul_pos ρ0 w
  rw [← mul_assoc, ← hQ] at b0 b1 b2 b3 b4
  have key := gap (κ := κ) (s0 0) (s1 0) (s0 1) (s1 1) (s0 2) (s1 2) (by
      refine le_of_mul_le_mul_left ?_ Q0
      nlinarith) (by
      refine le_of_mul_le_mul_left ?_ Q0
      nlinarith)
  have := mul_le_mul_of_nonneg_left key Q0.le
  nlinarith

/-- parts of a box on real forms: the groups -/
lemma grp {d : ℕ} {G : Set (Pt Y.M)} {V} (h : Y.Gd d u G V) {S : ∀ i, Set (Pt (Y.P i))} (hS : ∀ i, MeasurableSet (S i) ∧ S i ⊆ Y.used G i) (w : 0 < W S) (f : Fin 5 → K) (J : Finset (Fin 5 → ℝ)) (i : Fin 3) :
    Grp J (fun r => pc u f S r i) fun r => (Y.mu i).real (pc u f S r i) / (Y.mu i).real (S i) := by
  classical
  refine ⟨fun r _ => by positivity, fun r _ r' _ e => by show _ / _ = _ / _; rw [show pc u f S r i = pc u f S r' i from e], fun T _ inj => ?_⟩
  rw [← sum_div, div_le_one (W_pos w i)]
  have mp := fun r => mpc (u := u) (f := f) (fun i => (hS i).1) r i
  have dis : Set.Pairwise (T : Set (Fin 5 → ℝ)) (Function.onFun (AEDisjoint (Y.mu i)) fun r => pc u f S r i) := fun r hr r' hr' ne => by
    by_contra hh
    have o := h.used_thin (c := r - r') ((mp r).inter (mp r')) (Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans (hS i).2))) hh fun y hy => by
      rw [sub_eq_add_neg, dot_add, dot_neg, ← hy.1.2, ← hy.2.2]; ring
    refine ne (inj hr hr' (Set.ext fun y => ?_))
    have eq : y ∈ fiS f S i → dot r (Y.ub u i y) = dot r' (Y.ub u i y) := fun hy => by
      have := o _ (h.used_mem ((hS i).2 hy.1)).1; rw [sub_eq_add_neg, dot_add, dot_neg] at this; linarith
    exact ⟨fun hy => ⟨hy.1, hy.2.trans (eq hy.1)⟩, fun hy => ⟨hy.1, hy.2.trans (eq hy.1).symm⟩⟩
  have := measure_biUnion_finset₀ dis fun r _ => (mp r).nullMeasurableSet
  have e : ∑ r ∈ T, (Y.mu i).real (pc u f S r i) = (Y.mu i).real (⋃ r ∈ T, pc u f S r i) := by
    rw [Measure.real, this, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]; rfl
  rw [e]; exact measureReal_mono (Set.iUnion₂_subset fun r _ => Set.inter_subset_left.trans Set.inter_subset_left)

/-- the same part for two forms: they agree on the subspace -/
lemma pc_eq {d : ℕ} {G : Set (Pt Y.M)} {V} (h : Y.Gd d u G V) {S : ∀ i, Set (Pt (Y.P i))} (hS : ∀ i, MeasurableSet (S i) ∧ S i ⊆ Y.used G i) {f : Fin 5 → K} {i : Fin 3} {r r' : Fin 5 → ℝ}
    (e : pc u f S r i = pc u f S r' i) (h0 : Y.mu i (pc u f S r i) ≠ 0) : ∀ v ∈ V i, dot r v = dot r' v := fun v hv => by
  have := h.used_thin (c := r - r') (mpc (u := u) (f := f) (fun i => (hS i).1) r i) (Set.inter_subset_left.trans (Set.inter_subset_left.trans (hS i).2)) h0 (fun y hy => by
    have hy' := e ▸ hy
    rw [sub_eq_add_neg, dot_add, dot_neg, ← hy.2, ← hy'.2]; ring) v hv
  rw [sub_eq_add_neg, dot_add, dot_neg] at this; linarith

set_option maxHeartbeats 2000000 in
/-- **there is no such limit** -/
theorem no_ctx {d0 : ℕ} {u0 : Fin 5 → Fin 5 → K} {G0 : Set (Pt Y.M)} (H : Y.Pre d0 u0 G0) : False := by
  classical
  obtain ⟨d, u, G1, h1, d3, mx⟩ := exists_max H
  obtain ⟨G, V, h⟩ := exists_Gd h1
  -- numbers
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / 1000000 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c ^ 2 / 8000 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = δ ^ 2 / 1000 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ, hc]; norm_num
  have δs : δ ≤ 1 / 1000000 := by rw [hδ, hc]; norm_num
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κδ : κ ≤ δ / 1000 := by rw [hκ]; nlinarith
  obtain ⟨S, ρ, hS, w, ρ0, near, all⟩ := best h.mG h.G0 κ0 (by linarith : κ < 1)
  have mS := fun i => (hS i).1
  set Q := ρ * W S with hQ
  have Q0 : 0 < Q := mul_pos ρ0 w
  have mB := mbx h.mG mS
  have νp : 0 < Y.mM.real (bx G S) := lt_of_lt_of_le (mul_pos (by linarith) Q0) near
  have νne : Y.mM (bx G S) ≠ 0 := fun hz => by rw [Measure.real, hz] at νp; exact lt_irrefl _ νp
  obtain ⟨j, cc, dj, cj, big, small⟩ := select d3 h.det mB νne fun m hm => h.fin m hm.1
  set f := ∑ k, cc k • u k with hf
  have eF : bx G S ∩ {m | ∀ i, Fi (Y.val i f (Y.pi i m))} = bx G (fiS f S) := Set.ext fun m =>
    ⟨fun hm => ⟨hm.1.1, fun i => ⟨hm.1.2 i, hm.2 i⟩⟩, fun hm => ⟨⟨hm.1, fun i => (hm.2 i).1⟩, fun i => (hm.2 i).2⟩⟩
  have eP : ∀ r, bx G S ∩ {m | ∀ i, Fi (Y.val i f (Y.pi i m)) ∧ st (Y.val i f (Y.pi i m)) = dot r (Y.ub u i (Y.pi i m))} = bx G (pc u f S r) := fun r => Set.ext fun m =>
    ⟨fun hm => ⟨hm.1.1, fun i => ⟨⟨hm.1.2 i, (hm.2 i).1⟩, (hm.2 i).2⟩⟩, fun hm => ⟨⟨hm.1, fun i => (hm.2 i).1.1⟩, fun i => ⟨(hm.2 i).1.2, (hm.2 i).2⟩⟩⟩
  rw [eF] at big
  have g := gap_box h hS w ρ0 (by linarith) near all f big
  have mF := mbx h.mG (mfiS (f := f) mS)
  have sF : bx G (fiS f S) ⊆ G := Set.inter_subset_left
  -- cover by real forms
  obtain ⟨J0, hJ0⟩ := exhaust (μ := Y.mM) mF (ι := {r : Fin 5 → ℝ // ∀ k : Fin 5, d ≤ k → r k = 0}) (fun r => {m | ∀ i, st (Y.val i f (Y.pi i m)) = dot r.1 (Y.ub u i (Y.pi i m))})
    (fun r => by simp only [Set.setOf_forall]; exact MeasurableSet.iInter fun i => measurableSet_eq_fun (meas_st (Y.ivm i f)) (mdot u i r.1))
    (fun E sE mE E0 => by
      obtain ⟨r, hr, h0⟩ := (h.toBase).ext mx dj cj (sE.trans sF) mE E0 fun m hm i => ((sE hm).2 i).2
      exact ⟨⟨r, hr⟩, h0⟩) (mul_pos κ0 Q0)
  let J1 : Finset (Fin 5 → ℝ) := J0.image Subtype.val
  have J1s : ∀ r ∈ J1, ∀ k : Fin 5, d ≤ k → r k = 0 := fun r hr => by obtain ⟨r', _, rfl⟩ := mem_image.mp hr; exact r'.2
  let ν : (Fin 5 → ℝ) → ℝ := fun r => Y.mM.real (bx G (pc u f S r))
  let J := J1.filter fun r => 0 < ν r
  have Js : ∀ r ∈ J, ∀ k : Fin 5, d ≤ k → r k = 0 := fun r hr => J1s r (mem_filter.mp hr).1
  have goodP : ∀ r i, MeasurableSet (pc u f S r i) ∧ pc u f S r i ⊆ Y.used G i := fun r i => ⟨mpc mS r i, Set.inter_subset_left.trans (Set.inter_subset_left.trans (hS i).2)⟩
  have tot : (1 - 7 * κ) * Q ≤ ∑ r ∈ J, ν r := by
    have a1 : ∑ r ∈ J1, ν r = ∑ r ∈ J, ν r := (sum_filter_of_ne fun r _ hr => lt_of_le_of_ne measureReal_nonneg (Ne.symm hr)).symm
    have a2 : Y.mM.real (bx G (fiS f S)) ≤ ∑ r ∈ J1, ν r + κ * Q := by
      have s : bx G (fiS f S) ⊆ (⋃ r ∈ J1, bx G (pc u f S r)) ∪ (bx G (fiS f S) \ ⋃ r ∈ J0, {m | ∀ i, st (Y.val i f (Y.pi i m)) = dot r.1 (Y.ub u i (Y.pi i m))}) := fun m hm => by
        by_cases hh : m ∈ ⋃ r ∈ J0, {m | ∀ i, st (Y.val i f (Y.pi i m)) = dot r.1 (Y.ub u i (Y.pi i m))}
        · obtain ⟨r, hr, h2⟩ := Set.mem_iUnion₂.mp hh
          exact Or.inl (Set.mem_iUnion₂.mpr ⟨r.1, mem_image_of_mem _ hr, hm.1, fun i => ⟨hm.2 i, h2 i⟩⟩)
        · exact Or.inr ⟨hm, hh⟩
      refine (measureReal_mono s).trans ((measureReal_union_le _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _) hJ0))
    rw [← a1]; nlinarith
  -- the weights
  let a : Fin 3 → (Fin 5 → ℝ) → ℝ := fun i r => (Y.mu i).real (pc u f S r i) / (Y.mu i).real (S i)
  have ga := fun i => grp h hS w f J i
  have a0 : ∀ i r, 0 ≤ a i r := fun i r => by positivity
  have νle : ∀ r, ν r ≤ Q * om (a 0 r * a 1 r * a 2 r) := fun r => by
    have := all _ (goodP r); rw [W_ratio (W_pos w), ← mul_assoc] at this; exact this
  have omt : 1 - 7 * κ ≤ ∑ r ∈ J, om (a 0 r * a 1 r * a 2 r) := by
    refine le_of_mul_le_mul_left ?_ Q0
    rw [mul_sum]; exact (by linarith : Q * (1 - 7 * κ) ≤ ∑ r ∈ J, ν r).trans (sum_le_sum fun r _ => νle r)
  have posi : ∀ r ∈ J, ∀ i, Y.mu i (pc u f S r i) ≠ 0 := fun r hr i hz => by
    have h1 := (mem_filter.mp hr).2
    have h2 := bx_le (G := G) fun i => (goodP r i).1
    have := W_pos (h1.trans_le h2) i
    rw [Measure.real, hz] at this; exact lt_irrefl _ this
  have ag : ∀ {i} {r r' : Fin 5 → ℝ}, r ∈ J → pc u f S r i = pc u f S r' i → ∀ v ∈ V i, dot r v = dot r' v := fun hr e => pc_eq h hS e (posi _ hr _)
  have inj : ∀ {i i' : Fin 3}, i ≠ i' → ∀ r ∈ J, ∀ r' ∈ J, pc u f S r i = pc u f S r' i → pc u f S r i' = pc u f S r' i' → r = r' := fun {i i'} hi r hr r' hr' e e' => by
    have := h.two hi (c := r - r') (fun k hk => by rw [Pi.sub_apply, Js r hr k hk, Js r' hr' k hk, sub_self])
      (fun v hv => by rw [sub_eq_add_neg, dot_add, dot_neg, ag hr e v hv]; ring) fun v hv => by rw [sub_eq_add_neg, dot_add, dot_neg, ag hr e' v hv]; ring
    exact sub_eq_zero.mp this
  have p01 := (ga 0).sum_le (ga 1) (inj (by decide)); have p02 := (ga 0).sum_le (ga 2) (inj (by decide)); have p12 := (ga 1).sum_le (ga 2) (inj (by decide))
  have p10 := (ga 1).sum_le (ga 0) (inj (by decide))
  have κ7 : 7 * κ ≤ δ ^ 2 / 16 := by rw [hκ]; nlinarith [sq_nonneg δ]
  have c10 : ∀ r, a 1 r * a 0 r = a 0 r * a 1 r := fun r => mul_comm _ _
  have n1 : ∑ r ∈ J, |a 0 r * a 1 r - a 0 r * a 2 r| ≤ δ := near1 (fun r _ => a0 0 r) (fun r _ => a0 1 r) (fun r _ => a0 2 r) p01 p02 p12 δ0 κ7 omt
  have n2 : ∑ r ∈ J, |a 1 r * a 0 r - a 1 r * a 2 r| ≤ δ := near1 (fun r _ => a0 1 r) (fun r _ => a0 0 r) (fun r _ => a0 2 r) p10 p12 p02 δ0 κ7 (by simp only [c10]; exact omt)
  have t1 : 1 - δ ≤ ∑ r ∈ J, a 0 r * a 1 r := by
    have : 3 * ∑ r ∈ J, om (a 0 r * a 1 r * a 2 r) ≤ ∑ r ∈ J, a 0 r * a 1 r + ∑ r ∈ J, a 0 r * a 2 r + ∑ r ∈ J, a 1 r * a 2 r := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_le_sum fun r _ => om_le' (a0 0 r) (a0 1 r) (a0 2 r)
    linarith
  have t1' : 1 - δ ≤ ∑ r ∈ J, a 1 r * a 0 r := by simp only [c10]; exact t1
  have n1' : ∑ r ∈ J, |a 1 r * a 0 r - a 0 r * a 2 r| ≤ δ := by simp only [c10]; exact n1
  have n2' : ∑ r ∈ J, |a 0 r * a 1 r - a 1 r * a 2 r| ≤ δ := by have := n2; simp only [c10] at this; exact this
  -- the order of the real numbers
  have o0 : ∀ e ∈ V 0, ∃ z, wt J (fun r => a 0 r * a 1 r) (fun r => dot r e ≠ z) ≤ 5 * c := fun e he => by
    obtain ⟨b, hb, x, hx, ex⟩ := h.sup (i := 1) (j := 2) (by decide) (v := e) fun k hk => h.supp he hk
    refine conc (ga 0) (ga 1) (ga 2) (inj (by decide)) (inj (by decide)) (inj (by decide)) (by rw [hc]; norm_num) (by rw [hc]; norm_num) hδ.le t1 n1 n2'
      (i := fun r => dot r e) (j := fun r => - dot r b) (k := fun r => dot r x) (fun r hr r' _ q => ag hr q e he) (fun r hr r' _ q => by rw [ag hr q b hb]) (fun r hr r' _ q => ag hr q x hx) fun r _ => ?_
    show dot r x = dot r e + -dot r b
    rw [← ex, dot_comm r (b + x), dot_add, dot_comm b, dot_comm x]; ring
  have o1 : ∀ e ∈ V 1, ∃ z, wt J (fun r => a 0 r * a 1 r) (fun r => dot r e ≠ z) ≤ 5 * c := fun e he => by
    obtain ⟨b, hb, x, hx, ex⟩ := h.sup (i := 0) (j := 2) (by decide) (v := e) fun k hk => h.supp he hk
    have := conc (ga 1) (ga 0) (ga 2) (inj (by decide)) (inj (by decide)) (inj (by decide)) (c := c) (δ := δ) (by rw [hc]; norm_num) (by rw [hc]; norm_num) hδ.le t1' n2 n1'
      (i := fun r => dot r e) (j := fun r => - dot r b) (k := fun r => dot r x) (fun r hr r' _ q => ag hr q e he) (fun r hr r' _ q => by rw [ag hr q b hb]) (fun r hr r' _ q => ag hr q x hx) fun r _ => by
        show dot r x = dot r e + -dot r b
        rw [← ex, dot_comm r (b + x), dot_add, dot_comm b, dot_comm x]; ring
    have cm : (fun r => a 0 r * a 1 r) = fun r => a 1 r * a 0 r := funext fun r => mul_comm _ _
    rw [cm]; exact this
  have w0 : ∀ r ∈ J, 0 ≤ a 0 r * a 1 r := fun r _ => mul_nonneg (a0 0 r) (a0 1 r)
  -- all coordinates
  have oc : ∀ k : Fin 5, ∃ z, wt J (fun r => a 0 r * a 1 r) (fun r => r k ≠ z) ≤ 10 * c := fun k => by
    by_cases hk : d ≤ (k : ℕ)
    · refine ⟨0, le_trans (le_of_eq (sum_eq_zero fun r hr => if_neg (not_not.mpr (Js r hr k hk)))) (by rw [hc]; norm_num)⟩
    · obtain ⟨p, hp, q, hq, e⟩ := h.sup (i := 0) (j := 1) (by decide) (v := Pi.single k 1) fun k' hk' => Pi.single_eq_of_ne (fun e => hk (by rw [← e]; exact hk')) _
      obtain ⟨z1, h1⟩ := o0 p hp
      obtain ⟨z2, h2⟩ := o1 q hq
      refine ⟨z1 + z2, ?_⟩
      have : wt J (fun r => a 0 r * a 1 r) (fun r => r k ≠ z1 + z2) ≤ wt J (fun r => a 0 r * a 1 r) fun r => dot r p ≠ z1 ∨ dot r q ≠ z2 := wt_mono w0 fun r _ hr => by
        by_contra hh; push Not at hh
        refine hr ?_
        have e1 : dot r (Pi.single k 1) = r k := by simp [dot, Pi.single_apply]
        rw [← e1, ← e, dot_comm, dot_add, dot_comm p, dot_comm q, hh.1, hh.2]
      have := wt_or w0 (fun r => dot r p ≠ z1) fun r => dot r q ≠ z2
      linarith
  choose z hz using oc
  have o5 : wt J (fun r => a 0 r * a 1 r) (fun r => r ≠ z) ≤ 50 * c := by
    have a1 : wt J (fun r => a 0 r * a 1 r) (fun r => r ≠ z) ≤ wt J (fun r => a 0 r * a 1 r) fun r => r 0 ≠ z 0 ∨ r 1 ≠ z 1 ∨ r 2 ≠ z 2 ∨ r 3 ≠ z 3 ∨ r 4 ≠ z 4 := wt_mono w0 fun r _ hr => by
      by_contra hh; push Not at hh
      obtain ⟨b0, b1, b2, b3, b4⟩ := hh
      refine hr (funext fun k => ?_); fin_cases k; exacts [b0, b1, b2, b3, b4]
    have a2 := wt_or w0 (fun r => r 0 ≠ z 0) fun r => r 1 ≠ z 1 ∨ r 2 ≠ z 2 ∨ r 3 ≠ z 3 ∨ r 4 ≠ z 4
    have a3 := wt_or w0 (fun r => r 1 ≠ z 1) fun r => r 2 ≠ z 2 ∨ r 3 ≠ z 3 ∨ r 4 ≠ z 4
    have a4 := wt_or w0 (fun r => r 2 ≠ z 2) fun r => r 3 ≠ z 3 ∨ r 4 ≠ z 4
    have a5 := wt_or w0 (fun r => r 3 ≠ z 3) fun r => r 4 ≠ z 4
    have := hz 0; have := hz 1; have := hz 2; have := hz 3; have := hz 4
    linarith
  -- one form holds nearly all
  have e1 : ∑ r ∈ J, ν r ≤ ν z + ∑ r ∈ J.filter (fun r => r ≠ z), ν r := by
    rw [← sum_filter_add_sum_filter_not J fun r => r ≠ z, add_comm]
    refine add_le_add_left ?_ _
    have : J.filter (fun r => ¬ r ≠ z) ⊆ {z} := fun r hr => mem_singleton.mpr (not_not.mp (mem_filter.mp hr).2)
    exact (sum_le_sum_of_subset_of_nonneg this fun _ _ _ => measureReal_nonneg).trans (by rw [sum_singleton])
  have e2 : ∑ r ∈ J.filter (fun r => r ≠ z), ν r ≤ Q * (50 * c + δ) := by
    refine (sum_le_sum fun r _ => νle r).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ Q0.le
    have b1 : 3 * ∑ r ∈ J.filter (fun r => r ≠ z), om (a 0 r * a 1 r * a 2 r) ≤ ∑ r ∈ J.filter (fun r => r ≠ z), (3 * (a 0 r * a 1 r) + |a 0 r * a 1 r - a 0 r * a 2 r| + |a 1 r * a 0 r - a 1 r * a 2 r|) := by
      rw [mul_sum]; refine sum_le_sum fun r _ => ?_
      have := om_le' (a0 0 r) (a0 1 r) (a0 2 r)
      have h1 := (abs_le.mp (le_refl |a 0 r * a 1 r - a 0 r * a 2 r|)).1
      have h2 := (abs_le.mp (le_refl |a 1 r * a 0 r - a 1 r * a 2 r|)).1
      linarith [mul_comm (a 1 r) (a 0 r)]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at b1
    have b2 : ∑ r ∈ J.filter (fun r => r ≠ z), a 0 r * a 1 r = wt J (fun r => a 0 r * a 1 r) fun r => r ≠ z := by unfold wt; rw [sum_filter]; exact sum_congr rfl fun _ _ => by congr
    have b3 := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun r => r ≠ z) J) (f := fun r => |a 0 r * a 1 r - a 0 r * a 2 r|) fun _ _ _ => abs_nonneg _).trans n1
    have b4 := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun r => r ≠ z) J) (f := fun r => |a 1 r * a 0 r - a 1 r * a 2 r|) fun _ _ _ => abs_nonneg _).trans n2
    rw [b2] at b1; linarith
  have zJ : z ∈ J := by
    by_contra hh
    have : wt J (fun r => a 0 r * a 1 r) (fun r => r ≠ z) = ∑ r ∈ J, a 0 r * a 1 r := sum_congr rfl fun r hr => if_pos fun e => hh (by rw [← e]; exact hr)
    rw [this] at o5; rw [hc] at o5; linarith
  have fin := small z (Js z zJ)
  rw [eP] at fin
  have top := all S hS
  have c50 : 50 * c = 1 / 20000 := by rw [hc]; norm_num
  rw [c50] at e2
  change ν z ≤ _ at fin
  nlinarith
end Ctx
end Shapes.Loeb
#print axioms Shapes.Loeb.Ctx.no_ctx
