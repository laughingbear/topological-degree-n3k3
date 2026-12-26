import LeanShapes.Transport

/-!
# Lemma 1 of P672: the size of the cross coordinates does not matter
The coordinates `z1, z2` of P672 are replaced by two linear functions `u, v`.  The hypothesis
"max |a2| · max |b1| ≤ k0" reads, without any normalisation of the vectors,
`|v a| · |u b| ≤ k0 · (u a) · (v b)` for all `a` in `A`, `b` in `B`, with `u > 0` on `A` and `v > 0` on `B`.
-/
open Finset Filter Topology

namespace Shapes

/-- Two independent linear functions are the first two coordinates of an invertible linear map. -/
lemma exists_equiv_of_pair {u v : V5 →ₗ[ℝ] ℝ} (h : LinearIndependent ℝ ![u, v]) :
    ∃ g : V5 ≃ₗ[ℝ] V5, ∀ x, g x 0 = u x ∧ g x 1 = v x := by
  have hd : Module.finrank ℝ (Module.Dual ℝ V5) = 5 := by
    rw [Subspace.dual_finrank_eq]; simp
  have step : ∀ {m : ℕ} (w : Fin m → Module.Dual ℝ V5), LinearIndependent ℝ w → m < 5 →
      ∃ x, LinearIndependent ℝ (Fin.snoc w x : Fin (m + 1) → Module.Dual ℝ V5) := fun w hw hm =>
    exists_linearIndependent_snoc_of_lt_finrank hw (by rw [hd]; exact hm)
  obtain ⟨w1, h1⟩ := step _ h (by norm_num)
  obtain ⟨w2, h2⟩ := step _ h1 (by norm_num)
  obtain ⟨w3, h3⟩ := step _ h2 (by norm_num)
  set W : Fin 5 → Module.Dual ℝ V5 := Fin.snoc (Fin.snoc (Fin.snoc ![u, v] w1) w2) w3 with hW
  have hs : Submodule.span ℝ (Set.range W) = ⊤ :=
    h3.span_eq_top_of_card_eq_finrank (by rw [hd]; simp)
  let G : V5 →ₗ[ℝ] V5 := LinearMap.pi W
  have hG : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ x]
    intro φ
    have : φ ∈ Submodule.span ℝ (Set.range W) := hs ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem φ hφ => obtain ⟨i, rfl⟩ := hφ; exact congrFun hx i
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
    | smul r a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
  refine ⟨LinearEquiv.ofInjectiveEndo G hG, fun x => ⟨?_, ?_⟩⟩
  · change W 0 x = u x
    rfl
  · change W 1 x = v x
    rfl

lemma nhds_box {e : V5} {O : Set V5} (hO : O ∈ 𝓝 e) : ∃ r > 0, ∀ x : V5, (∀ i, |x i - e i| < r) → x ∈ O := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hO
  exact ⟨r, hr, fun x hx => h (by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    exact fun i => by rw [Real.dist_eq]; exact hx i)⟩

/-- Squashing step: if `V` is small against `U` on `A`, and `U` small against `V` on `B`, then the other three
coordinates can be squashed (by a factor that depends on the configuration) and both groups fall into their
neighbourhoods. -/
lemma card_le_lam2_of_forms {O₁ O₂ : Set V5} {r : ℝ} (hr : 0 < r)
    (hO₁ : ∀ x : V5, (∀ i, |x i - e1 i| < r) → x ∈ O₁) (hO₂ : ∀ x : V5, (∀ i, |x i - e2 i| < r) → x ∈ O₂)
    {n : ℕ} {X A B : Finset V5} {T : Finset (Finset V5)} (hX : Config X)
    (hn : X.card ≤ n) (hA : A ⊆ X) (hB : B ⊆ X) (hAB : Disjoint A B) (hT : LinFam X T)
    (h21 : ∀ t ∈ T, TwoOne A B t) {U V : V5 →ₗ[ℝ] ℝ} (hUV : LinearIndependent ℝ ![U, V])
    (hUA : ∀ a ∈ A, 0 < U a) (hVB : ∀ b ∈ B, 0 < V b)
    (hVA : ∀ a ∈ A, |V a| < r * U a) (hUB : ∀ b ∈ B, |U b| < r * V b) : T.card ≤ lam2 O₁ O₂ n := by
  classical
  obtain ⟨g, hg⟩ := exists_equiv_of_pair hUV
  let c : V5 → ℝ := fun x => if x ∈ A then (U x)⁻¹ else (V x)⁻¹
  have hcA : ∀ x ∈ A, c x = (U x)⁻¹ := fun x hx => ite_eq_left hx
  have hcB : ∀ x ∈ B, c x = (V x)⁻¹ := fun x hx => ite_eq_right fun h => disjoint_left.mp hAB h hx
  have hcA' : ∀ x ∈ A, 0 < c x := fun x hx => by rw [hcA x hx]; exact inv_pos.mpr (hUA x hx)
  have hcB' : ∀ x ∈ B, 0 < c x := fun x hx => by rw [hcB x hx]; exact inv_pos.mpr (hVB x hx)
  set R : ℝ := 1 + ∑ x ∈ A ∪ B, ∑ i, |c x * g x i| with hR
  have hR0 : 0 < R := by positivity
  have hRx : ∀ x ∈ A ∪ B, ∀ i, |c x * g x i| < R := fun x hx i => by
    have h1 : |c x * g x i| ≤ ∑ i, |c x * g x i| :=
      single_le_sum (f := fun i => |c x * g x i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have h2 : ∑ i, |c x * g x i| ≤ ∑ x ∈ A ∪ B, ∑ i, |c x * g x i| :=
      single_le_sum (f := fun x => ∑ i, |c x * g x i|) (fun _ _ => by positivity) hx
    linarith
  have hd : 0 < r / R := div_pos hr hR0
  let k : Fin 5 → ℝ := ![1, 1, r / R, r / R, r / R]
  have hk : ∀ i, k i ≠ 0 := by
    intro i; fin_cases i <;> simp [k, hr.ne', hR0.ne']
  let G : V5 ≃ₗ[ℝ] V5 := g.trans (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (k i) (hk i))
  have hG : ∀ x i, G x i = k i * g x i := fun x i => rfl
  have small : ∀ x ∈ A ∪ B, |c x * (r / R * g x 2)| < r ∧ |c x * (r / R * g x 3)| < r ∧ |c x * (r / R * g x 4)| < r := by
    intro x hx
    have : ∀ i, |c x * (r / R * g x i)| < r := fun i => by
      rw [show c x * (r / R * g x i) = r / R * (c x * g x i) by ring, abs_mul, abs_of_pos hd]
      calc r / R * |c x * g x i| < r / R * R := mul_lt_mul_of_pos_left (hRx x hx i) hd
        _ = r := div_mul_cancel₀ r hR0.ne'
    exact ⟨this 2, this 3, this 4⟩
  refine card_le_lam2 hX hn hA hB hT h21 G c hcA' hcB' (fun x hx => hO₁ _ ?_) (fun x hx => hO₂ _ ?_)
  · obtain ⟨s1, s2, s3⟩ := small x (mem_union_left _ hx)
    have hU := hUA x hx
    have a0 : c x * g x 0 = 1 := by rw [(hg x).1, hcA x hx]; exact inv_mul_cancel₀ hU.ne'
    have a1 : |c x * g x 1| < r := by
      rw [(hg x).2, hcA x hx, abs_mul, abs_of_pos (inv_pos.mpr hU), inv_mul_lt_iff₀ hU, mul_comm]
      exact hVA x hx
    intro i
    fin_cases i <;> simp [hG, k, e1, a0, a1, s1, s2, s3, hr, -abs_mul]
  · obtain ⟨s1, s2, s3⟩ := small x (mem_union_right _ hx)
    have hU := hVB x hx
    have a0 : c x * g x 1 = 1 := by rw [(hg x).2, hcB x hx]; exact inv_mul_cancel₀ hU.ne'
    have a1 : |c x * g x 0| < r := by
      rw [(hg x).1, hcB x hx, abs_mul, abs_of_pos (inv_pos.mpr hU), inv_mul_lt_iff₀ hU, mul_comm]
      exact hUB x hx
    intro i
    fin_cases i <;> simp [hG, k, e2, a0, a1, s1, s2, s3, hr, -abs_mul]

/-- The rescaling of `u` against `v` in Lemma 1. -/
lemma exists_rescale {k0 : ℝ} (hk : 0 < k0) {A B : Finset V5} {u v : V5 →ₗ[ℝ] ℝ}
    (hu : ∀ a ∈ A, 0 < u a) (hv : ∀ b ∈ B, 0 < v b)
    (h : ∀ a ∈ A, ∀ b ∈ B, |v a| * |u b| ≤ k0 * (u a * v b)) :
    ∃ t > 0, (∀ a ∈ A, |v a| ≤ t * u a) ∧ ∀ b ∈ B, t * |u b| ≤ k0 * v b := by
  by_cases h0 : ∀ b ∈ B, u b = 0
  · refine ⟨1 + ∑ a ∈ A, |v a| / u a, ?_, fun a ha => ?_, fun b hb => ?_⟩
    · have : 0 ≤ ∑ a ∈ A, |v a| / u a := sum_nonneg fun a ha => div_nonneg (abs_nonneg _) (hu a ha).le
      linarith
    · have h1 : |v a| / u a ≤ ∑ a ∈ A, |v a| / u a :=
        single_le_sum (f := fun a => |v a| / u a) (fun a ha => div_nonneg (abs_nonneg _) (hu a ha).le) ha
      rw [← div_le_iff₀ (hu a ha)]; linarith
    · rw [h0 b hb, abs_zero, mul_zero]; exact (mul_pos hk (hv b hb)).le
  · push Not at h0
    obtain ⟨b1, hb1, hb1'⟩ := h0
    obtain ⟨b0, hb0, hmax⟩ := exists_max_image B (fun b => |u b| / v b) ⟨b1, hb1⟩
    have hp : 0 < |u b0| / v b0 := lt_of_lt_of_le (div_pos (abs_pos.mpr hb1') (hv b1 hb1)) (hmax b1 hb1)
    have hub : 0 < |u b0| := by
      by_contra hh
      have : |u b0| = 0 := le_antisymm (not_lt.mp hh) (abs_nonneg _)
      rw [this, zero_div] at hp; exact lt_irrefl _ hp
    refine ⟨k0 / (|u b0| / v b0), div_pos hk hp, fun a ha => ?_, fun b hb => ?_⟩
    · have := h a ha b0 hb0
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hub]
      linarith
    · have := hmax b hb
      rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hk.le
      calc |u b| = v b * (|u b| / v b) := by rw [mul_div_cancel₀ _ (hv b hb).ne']
        _ ≤ v b * (|u b0| / v b0) := mul_le_mul_of_nonneg_left this (hv b hb).le

/-- **Lemma 1 of P672.**  For `0 < k0 < 1` there is a number `M`, depending only on `k0` and the two
neighbourhoods, such that an edge-disjoint family of faces with two corners in `A` and one in `B` has at most
`M · lam2 O₁ O₂ n` members, whenever `|v a|·|u b| ≤ k0·(u a)(v b)` on `A × B`. -/
theorem lemma1 {O₁ O₂ : Set V5} (hO₁ : O₁ ∈ 𝓝 e1) (hO₂ : O₂ ∈ 𝓝 e2) {k0 : ℝ} (hk : 0 < k0) (hk1 : k0 < 1) :
    ∃ M : ℕ, ∀ (n : ℕ) (X A B : Finset V5) (T : Finset (Finset V5)) (u v : V5 →ₗ[ℝ] ℝ), Config X →
      X.card ≤ n → A ⊆ X → B ⊆ X → Disjoint A B → LinFam X T → (∀ t ∈ T, TwoOne A B t) →
      LinearIndependent ℝ ![u, v] → (∀ a ∈ A, 0 < u a) → (∀ b ∈ B, 0 < v b) →
      (∀ a ∈ A, ∀ b ∈ B, |v a| * |u b| ≤ k0 * (u a * v b)) → T.card ≤ M * lam2 O₁ O₂ n := by
  classical
  obtain ⟨r1, hr1, h1⟩ := nhds_box hO₁
  obtain ⟨r2, hr2, h2⟩ := nhds_box hO₂
  set r := min r1 r2 with hrdef
  have hr : 0 < r := lt_min hr1 hr2
  have h1 : ∀ x : V5, (∀ i, |x i - e1 i| < r) → x ∈ O₁ := fun x hx =>
    h1 x fun i => (hx i).trans_le (min_le_left _ _)
  have h2 : ∀ x : V5, (∀ i, |x i - e2 i| < r) → x ∈ O₂ := fun x hx =>
    h2 x fun i => (hx i).trans_le (min_le_right _ _)
  set s := (1 - k0) * r / 2 with hs
  have hs0 : 0 < s := by have : 0 < 1 - k0 := by linarith
                         positivity
  set δ := r * s / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨⌊2 * k0 / δ⌋₊ + 1, ?_⟩
  intro n X A B T u v hX hn hA hB hAB hT h21 huv hu hv hprod
  obtain ⟨t, ht, htA, htB⟩ := exists_rescale hk hu hv hprod
  -- the class of a vector `b`
  let j : V5 → ℕ := fun b => ⌊(t * u b / v b + k0) / δ⌋₊
  have hrange : ∀ b ∈ B, -k0 ≤ t * u b / v b ∧ t * u b / v b ≤ k0 := fun b hb => by
    rw [← abs_le, abs_div, abs_mul, abs_of_pos ht, abs_of_pos (hv b hb), div_le_iff₀ (hv b hb)]
    exact htB b hb
  have hj : ∀ b ∈ B, j b < ⌊2 * k0 / δ⌋₊ + 1 := fun b hb => by
    have := hrange b hb
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hδ0.le))
  let Tj : ℕ → Finset (Finset V5) := fun i => T.filter fun t => TwoOne A (B.filter fun b => j b = i) t
  have hcover : T ⊆ (range (⌊2 * k0 / δ⌋₊ + 1)).biUnion Tj := by
    intro t ht
    obtain ⟨a, ha, a', ha', b, hb, e⟩ := h21 t ht
    exact mem_biUnion.mpr ⟨j b, mem_range.mpr (hj b hb),
      mem_filter.mpr ⟨ht, a, ha, a', ha', b, mem_filter.mpr ⟨hb, rfl⟩, e⟩⟩
  have hone : ∀ i, (Tj i).card ≤ lam2 O₁ O₂ n := by
    intro i
    rcases (B.filter fun b => j b = i).eq_empty_or_nonempty with he | ⟨b0, hb0⟩
    · have : Tj i = ∅ := by
        rw [filter_eq_empty_iff]
        rintro t _ ⟨a, _, a', _, b, hb, _⟩
        rw [he] at hb; simp at hb
      rw [this]; simp
    · -- centre of the class
      set c : ℝ := i * δ - k0 with hc
      have hfl : ∀ b ∈ B.filter (fun b => j b = i), c ≤ t * u b / v b ∧ t * u b / v b < c + δ := by
        intro b hb
        obtain ⟨hb, hbi⟩ := mem_filter.mp hb
        have h0 : 0 ≤ (t * u b / v b + k0) / δ := div_nonneg (by linarith [(hrange b hb).1]) hδ0.le
        have l1 := Nat.floor_le h0
        have l2 := Nat.lt_floor_add_one ((t * u b / v b + k0) / δ)
        change ⌊(t * u b / v b + k0) / δ⌋₊ = i at hbi
        rw [hbi] at l1 l2
        rw [le_div_iff₀ hδ0] at l1
        rw [div_lt_iff₀ hδ0] at l2
        constructor <;> linarith
      have hcabs : |c| ≤ k0 := by
        rw [abs_le]
        have : 0 ≤ (i : ℝ) * δ := by positivity
        exact ⟨by linarith, (hfl b0 hb0).1.trans (hrange b0 (mem_filter.mp hb0).1).2⟩
      let U : V5 →ₗ[ℝ] ℝ := t • u - c • v
      let V : V5 →ₗ[ℝ] ℝ := s • v
      have eU : ∀ x, U x = t * u x - c * v x := fun x => rfl
      have eV : ∀ x, V x = s * v x := fun x => rfl
      have hUV : LinearIndependent ℝ ![U, V] := by
        rw [LinearIndependent.pair_iff] at huv ⊢
        intro p q hpq
        have := huv (p * t) (q * s - p * c) (by
          rw [← hpq]; simp only [U, V]; module)
        have hp : p = 0 := (mul_eq_zero.mp this.1).resolve_right ht.ne'
        refine ⟨hp, ?_⟩
        have h3 := this.2
        rw [hp, zero_mul, sub_zero] at h3
        exact (mul_eq_zero.mp h3).resolve_right hs0.ne'
      have hUA : ∀ a ∈ A, (1 - k0) * (t * u a) ≤ U a := fun a ha => by
        rw [eU]
        have : c * v a ≤ k0 * (t * u a) := calc
          c * v a ≤ |c * v a| := le_abs_self _
          _ = |c| * |v a| := abs_mul _ _
          _ ≤ k0 * (t * u a) := mul_le_mul hcabs (htA a ha) (abs_nonneg _) hk.le
        linarith
      have hpos : ∀ a ∈ A, 0 < (1 - k0) * (t * u a) := fun a ha =>
        mul_pos (by linarith) (mul_pos ht (hu a ha))
      refine card_le_lam2_of_forms hr h1 h2 (T := Tj i) hX hn hA ((filter_subset _ B).trans hB)
        (disjoint_of_subset_right (filter_subset _ B) hAB)
        (hT.mono subset_rfl (filter_subset _ _) fun t ht => (hT.face t (mem_filter.mp ht).1).1)
        (fun t ht => (mem_filter.mp ht).2) hUV (fun a ha => (hpos a ha).trans_le (hUA a ha))
        (fun b hb => ?_) (fun a ha => ?_) (fun b hb => ?_)
      · rw [eV]; exact mul_pos hs0 (hv b (mem_filter.mp hb).1)
      · rw [eV, abs_mul, abs_of_pos hs0]
        calc s * |v a| ≤ s * (t * u a) := mul_le_mul_of_nonneg_left (htA a ha) hs0.le
          _ = r / 2 * ((1 - k0) * (t * u a)) := by rw [hs]; ring
          _ < r * ((1 - k0) * (t * u a)) := mul_lt_mul_of_pos_right (by linarith) (hpos a ha)
          _ ≤ r * U a := mul_le_mul_of_nonneg_left (hUA a ha) hr.le
      · have hvb := hv b (mem_filter.mp hb).1
        obtain ⟨l1, l2⟩ := hfl b hb
        rw [le_div_iff₀ hvb] at l1
        rw [div_lt_iff₀ hvb] at l2
        rw [eU, eV, abs_of_nonneg (by linarith)]
        have : δ * v b < r * (s * v b) := by
          rw [hδ]; have : 0 < r * s * v b := by positivity
          linarith
        linarith
  calc T.card ≤ ((range (⌊2 * k0 / δ⌋₊ + 1)).biUnion Tj).card := card_le_card hcover
    _ ≤ ∑ i ∈ range (⌊2 * k0 / δ⌋₊ + 1), (Tj i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range (⌊2 * k0 / δ⌋₊ + 1), lam2 O₁ O₂ n := sum_le_sum fun i _ => hone i
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

end Shapes
