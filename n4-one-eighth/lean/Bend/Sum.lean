import Bend.Lin

/-!
# Theorem 4 of P1062 in the sum form of P1063 (points of `ℝ^4`, no choice of coordinates)
-/
open Finset Filter Topology
namespace Shapes.Bend

variable {A B X : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq X]

/-- member in the sum form: `u · a = -κ`, `u · b = κ`, `u · x = 0`, and `>` at all the others (hubs: at those of `Y`) -/
structure SMem (Y : Finset X) (a : A → V4) (b : B → V4) (x : X → V4) (m : A × B × X) (u : V4 →ₗ[ℝ] ℝ) (κ : ℝ) : Prop where
  a0 : u (a m.1) + κ = 0
  b0 : u (b m.2.1) - κ = 0
  x0 : u (x m.2.2) = 0
  ap : ∀ i, i ≠ m.1 → 0 < u (a i) + κ
  bp : ∀ i, i ≠ m.2.1 → 0 < u (b i) - κ
  xY : m.2.2 ∈ Y
  xp : ∀ i ∈ Y, i ≠ m.2.2 → 0 < u (x i)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq X] in
lemma NoShare.mono {F G : Finset (A × B × X)} (h : NoShare F) (s : G ⊆ F) : NoShare G := fun m hm m' hm' => h m (s hm) m' (s hm')

/-- adapted coordinates: second coordinate `v`, fourth coordinate `l` -/
lemma basis (v l : V4 →ₗ[ℝ] ℝ) {x h : V4} (h1 : v x < 0) (h2 : 0 < v h) (h3 : 0 < l x) (h4 : 0 < l h) (U : Finset (V4 →ₗ[ℝ] ℝ)) (hU : ∀ u ∈ U, ¬ ∀ z, v z = 0 → l z = 0 → u z = 0) :
    ∃ (e1 e2 e3 e4 : V4) (c1 c3 : V4 → ℝ), (∀ z, z = c1 z • e1 + v z • e2 + c3 z • e3 + l z • e4) ∧ ∀ u ∈ U, u e3 ≠ 0 := by
  have d0 : l h * v x - l x * v h < 0 := by nlinarith [mul_pos h4 (neg_pos.mpr h1), mul_pos h3 h2]
  let e2 : V4 := (l h * v x - l x * v h)⁻¹ • (l h • x - l x • h)
  let e4 : V4 := (l h * v x - l x * v h)⁻¹ • (v x • h - v h • x)
  have v2 : v e2 = 1 := by simp only [e2, map_smul, map_sub, smul_eq_mul]; exact inv_mul_cancel₀ d0.ne
  have l2 : l e2 = 0 := by simp only [e2, map_smul, map_sub, smul_eq_mul]; ring
  have v4 : v e4 = 0 := by simp only [e4, map_smul, map_sub, smul_eq_mul]; ring
  have l4 : l e4 = 1 := by simp only [e4, map_smul, map_sub, smul_eq_mul]; rw [show v x * l h - v h * l x = l h * v x - l x * v h by ring]; exact inv_mul_cancel₀ d0.ne
  let φ : V4 →ₗ[ℝ] ℝ × ℝ := v.prod l
  have sur : Function.Surjective φ := fun w => ⟨w.1 • e2 + w.2 • e4, by
    ext <;> simp [φ, v2, l2, v4, l4]⟩
  have dim : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr sur, finrank_top] at this
    simp only [Module.finrank_prod, Module.finrank_self] at this
    omega
  let f := Module.finBasisOfFinrankEq ℝ (LinearMap.ker φ) dim
  have rep : ∀ z : V4, v z = 0 → l z = 0 → ∃ c d : ℝ, z = c • (f 0 : V4) + d • (f 1 : V4) := fun z h1 h2 => by
    have hz : z ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker]; ext <;> simp [φ, h1, h2]
    have := f.sum_repr ⟨z, hz⟩
    rw [Fin.sum_univ_two] at this
    exact ⟨_, _, (congrArg Subtype.val this).symm⟩
  have E : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ u ∈ U, u (f 0 : V4) + θ * u (f 1 : V4) ≠ 0 := by
    rw [eventually_all_finset]
    intro u hu
    by_cases h1 : u (f 1 : V4) = 0
    · refine Eventually.of_forall fun θ h => hU u hu fun z hv hl => ?_
      obtain ⟨c, d, rfl⟩ := rep z hv hl
      rw [h1, mul_zero, add_zero] at h
      simp [h, h1]
    · exact small_ne h1
  obtain ⟨θ, hθ⟩ := E.exists
  have rep' : ∀ z : V4, ∃ c d : ℝ, z - v z • e2 - l z • e4 = c • (f 0 : V4) + d • (f 1 : V4) := fun z =>
    rep _ (by simp [v2, v4]) (by simp [l2, l4])
  choose c d hcd using rep'
  refine ⟨f 1, e2, (f 0 : V4) + θ • (f 1 : V4), e4, fun z => d z - θ * c z, c, fun z => ?_, fun u hu => by
    have := hθ u hu; simpa using this⟩
  have : z = (z - v z • e2 - l z • e4) + v z • e2 + l z • e4 := by abel
  nth_rw 1 [this]
  rw [hcd]
  module


/-- one side of the plane -/
lemma one_side (Y : Finset X) (a : A → V4) (b : B → V4) (x : X → V4) (F : Finset (A × B × X)) (fam : NoShare F) (u : A × B × X → V4 →ₗ[ℝ] ℝ) (κ : A × B × X → ℝ)
    (h : ∀ m ∈ F, SMem Y a b x m (u m) (κ m)) (v l : V4 →ₗ[ℝ] ℝ) (hv : ∀ m ∈ F, v (x m.2.2) < 0 ∧ 0 < v (a m.1 + b m.2.1))
    (hl : ∀ m ∈ F, 0 < l (x m.2.2) ∧ 0 < l (a m.1 + b m.2.1)) :
    (F.card : ℝ) ≤ 1000 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt (F.image fun m => m.2.2).card := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨m0, hm0⟩
  · simp
  have N1 : (1 : ℝ) ≤ ((Fintype.card A + Fintype.card B : ℕ) : ℝ) := by
    have : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨m0.1⟩
    exact_mod_cast (by omega : 1 ≤ Fintype.card A + Fintype.card B)
  by_cases one : F.card ≤ 1
  · have K1 : (1 : ℝ) ≤ Real.sqrt (F.image fun m => m.2.2).card := Real.one_le_sqrt.mpr (by exact_mod_cast card_pos.mpr ⟨_, mem_image_of_mem _ hm0⟩)
    have : (F.card : ℝ) ≤ 1 := by exact_mod_cast one
    nlinarith
  push Not at one
  -- no function of a member is `0` on the common zeros of `v` and `l`
  have hU : ∀ w ∈ F.image u, ¬ ∀ z, v z = 0 → l z = 0 → w z = 0 := by
    intro w hw hc
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hw
    obtain ⟨p1, p2⟩ := hv m hm
    obtain ⟨p3, p4⟩ := hl m hm
    have M := h m hm
    set g := a m.1 + b m.2.1 with hg
    have ug : u m g = 0 := by rw [hg, map_add]; have := M.a0; have := M.b0; linarith
    have ux := M.x0
    have d0 : l g * v (x m.2.2) - l (x m.2.2) * v g < 0 := by nlinarith [mul_pos p4 (neg_pos.mpr p1), mul_pos p3 p2]
    -- every point is a combination of `x`, `g` and a common zero
    have all : ∀ z, u m z = 0 := fun z => by
      have q := hc ((l g * v (x m.2.2) - l (x m.2.2) * v g) • z - (l g * v z - v g * l z) • x m.2.2 - (v (x m.2.2) * l z - l (x m.2.2) * v z) • g)
        (by simp only [map_sub, map_smul, smul_eq_mul]; ring) (by simp only [map_sub, map_smul, smul_eq_mul]; ring)
      simp only [map_sub, map_smul, smul_eq_mul, ug, ux, mul_zero, sub_zero] at q
      exact (mul_eq_zero.mp q).resolve_left d0.ne
    have k0 : κ m = 0 := by have := M.a0; rw [all] at this; linarith
    obtain ⟨m', hm', ne⟩ := exists_mem_ne one m
    by_cases e1 : m'.1 = m.1
    · by_cases e2 : m'.2.1 = m.2.1
      · exact (fam m' hm' m hm ne).1 ⟨e1, e2⟩
      · have := M.bp _ e2; rw [all, k0] at this; simp at this
    · have := M.ap _ e1; rw [all, k0] at this; simp at this
  obtain ⟨e1, e2, e3, e4, c1, c3, rep, n3⟩ := basis v l (hv m0 hm0).1 (hv m0 hm0).2 (hl m0 hm0).1 (hl m0 hm0).2 _ hU
  -- one sign of the third coordinate
  have half : ∀ (t : ℝ) (G : Finset (A × B × X)), t * t = 1 → G ⊆ F → (∀ m ∈ G, 0 < t * u m e3) →
      (G.card : ℝ) ≤ 500 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt (F.image fun m => m.2.2).card := by
    intro t G tt sG pos
    let co : V4 → V4 := fun z => (c1 z, v z, t * c3 z, l z)
    have val : ∀ m ∈ G, ∀ z, lo (u m e1 / (t * u m e3)) (u m e4 / (t * u m e3)) (co z) + u m e2 / (t * u m e3) * (co z).2.1 = u m z / (t * u m e3) := fun m hm z => by
      have p := (pos m hm).ne'
      have q := congrArg (u m) (rep z)
      simp only [map_add, map_smul, smul_eq_mul] at q
      rw [q]
      simp only [lo, co]
      have : t * c3 z = c3 z * u m e3 / (t * u m e3) := by
        rw [eq_div_iff p]; linear_combination (c3 z * u m e3) * tt
      rw [this]; ring
    have := coord Y (co ∘ a) (co ∘ b) (co ∘ x) G (fun m => u m e1 / (t * u m e3)) (fun m => u m e2 / (t * u m e3)) (fun m => u m e4 / (t * u m e3)) (fun m => κ m / (t * u m e3))
      (fun m hm => by
        have M := h m (sG hm)
        have p := pos m hm
        have w := val m hm
        refine ⟨?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, M.xY, fun i hY hi => ?_, (hv m (sG hm)).1, ?_, (hl m (sG hm)).1, ?_⟩
        · simp only [Function.comp_apply, w, ← add_div, M.a0, zero_div]
        · simp only [Function.comp_apply, w, ← sub_div, M.b0, zero_div]
        · simp only [Function.comp_apply, w, M.x0, zero_div]
        · simp only [Function.comp_apply, w, ← add_div]; exact div_pos (M.ap i hi) p
        · simp only [Function.comp_apply, w, ← sub_div]; exact div_pos (M.bp i hi) p
        · simp only [Function.comp_apply, w]; exact div_pos (M.xp i hY hi) p
        · have := (hv m (sG hm)).2; rw [map_add] at this; exact this
        · have := (hl m (sG hm)).2; rw [map_add] at this; exact this) (fam.mono sG)
    refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    exact_mod_cast card_le_card (image_subset_image sG)
  have g1 := half 1 (F.filter fun m => 0 < u m e3) (by norm_num) (filter_subset _ _) fun m hm => by have := (mem_filter.mp hm).2; linarith
  have g2 := half (-1) (F.filter fun m => ¬ 0 < u m e3) (by norm_num) (filter_subset _ _) fun m hm => by
    obtain ⟨hm, h'⟩ := mem_filter.mp hm
    have := lt_of_le_of_ne (not_lt.mp h') (n3 _ (mem_image_of_mem u hm)); linarith
  have g3 : ((F.filter fun m => 0 < u m e3).card : ℝ) + (F.filter fun m => ¬ 0 < u m e3).card = F.card := by exact_mod_cast card_filter_add_card_filter_not _
  linarith


/-- **Theorem 4 of P1062, sum form** -/
theorem sum_form (Y : Finset X) (a : A → V4) (b : B → V4) (x : X → V4) (F : Finset (A × B × X)) (fam : NoShare F) (h : ∀ m ∈ F, ∃ u κ, SMem Y a b x m u κ) (v l : V4 →ₗ[ℝ] ℝ)
    (hv : ∀ m ∈ F, v (x m.2.2) * v (a m.1 + b m.2.1) < 0) (hl : ∀ m ∈ F, 0 < l (x m.2.2) ∧ 0 < l (a m.1 + b m.2.1)) :
    (F.card : ℝ) ≤ 2000 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt (F.image fun m => m.2.2).card := by
  classical
  choose! u κ h using h
  have g1 := one_side Y a b x (F.filter fun m => v (x m.2.2) < 0) (fam.mono (filter_subset _ _)) u κ (fun m hm => h m (mem_filter.mp hm).1) v l
    (fun m hm => ⟨(mem_filter.mp hm).2, by obtain ⟨h1, h2⟩ := mem_filter.mp hm; have := hv m h1; by_contra hc; push Not at hc; have := mul_nonneg_of_nonpos_of_nonpos h2.le hc; linarith⟩)
    fun m hm => hl m (mem_filter.mp hm).1
  have g2 := one_side Y a b x (F.filter fun m => ¬ v (x m.2.2) < 0) (fam.mono (filter_subset _ _)) u κ (fun m hm => h m (mem_filter.mp hm).1) (-v) l
    (fun m hm => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hm
      have q := hv m h1
      push Not at h2
      have h3 : 0 < v (x m.2.2) := lt_of_le_of_ne h2 fun e => by rw [← e] at q; simp at q
      have h4 : v (a m.1 + b m.2.1) < 0 := by by_contra hc; push Not at hc; have := mul_nonneg h2 hc; linarith
      exact ⟨by simpa using h3, by rw [LinearMap.neg_apply]; linarith⟩)
    fun m hm => hl m (mem_filter.mp hm).1
  have g3 : ((F.filter fun m => v (x m.2.2) < 0).card : ℝ) + (F.filter fun m => ¬ v (x m.2.2) < 0).card = F.card := by exact_mod_cast card_filter_add_card_filter_not _
  have mm : ∀ G ⊆ F, 1000 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt (G.image fun m => m.2.2).card ≤ 1000 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt (F.image fun m => m.2.2).card :=
    fun G hG => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast card_le_card (image_subset_image hG))) (by positivity)
  have := mm _ (filter_subset (fun m => v (x m.2.2) < 0) F)
  have := mm _ (filter_subset (fun m => ¬ v (x m.2.2) < 0) F)
  linarith
end Shapes.Bend
#print axioms Shapes.Bend.sum_form
