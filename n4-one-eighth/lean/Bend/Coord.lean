import Bend.Count
import Bend.Statement

/-!
# From coordinates to the combinatorial form (steps 0 to 2 of the proof of Theorem 4 of P1062)

Points `z = (z1, z2, z3, z4)` of `ℝ^4`; the function of a member is `s z1 + τ z2 + z3 + σ z4` together with a number `κ`.
-/
open Finset Filter Topology
namespace Shapes.Bend

/-- value without the second coordinate -/
def lo (s σ : ℝ) (z : V4) : ℝ := s * z.1 + z.2.2.1 + σ * z.2.2.2

/-- positive numbers for which finitely many nonzero linear forms do not vanish -/
lemma generic {C : Type} [Fintype C] [DecidableEq C] (L : Finset (C → ℝ)) (h : ∀ l ∈ L, l ≠ 0) : ∃ δ : C → ℝ, (∀ c, 0 < δ c) ∧ ∀ l ∈ L, ∑ c, l c * δ c ≠ 0 := by
  classical
  let e : C → ℕ := fun c => (Fintype.equivFin C c).val
  have ei : Function.Injective e := fun a b h => (Fintype.equivFin C).injective (Fin.ext h)
  let P : (C → ℝ) → Polynomial ℝ := fun l => ∑ c, Polynomial.monomial (e c) (l c)
  have P0 : ∀ l ∈ L, P l ≠ 0 := fun l hl h0 => by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (h l hl)
    apply hc
    have := congrArg (fun p => p.coeff (e c)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [sum_eq_single c (fun b _ hb => if_neg fun h => hb (ei h).symm) (by simp)] at this
    simpa using this
  have inf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
  obtain ⟨z, hz, hz'⟩ := inf.exists_notMem_finset (L.biUnion fun l => (P l).roots.toFinset)
  refine ⟨fun c => z ^ e c, fun c => pow_pos hz _, fun l hl h0 => hz' (mem_biUnion.mpr ⟨l, hl, ?_⟩)⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (P0 l hl), Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact h0

/-- the two-variable linear program: a better pair shows a corner that cuts -/
lemma lp {u u' v v' p p' q q' t κ : ℝ} (g : 0 < p + q) (g' : 0 < p' + q') (l : -(u + v) / (p + q) < -(u' + v') / (p' + q'))
    (h1 : 0 ≤ u + t * p + κ) (h2 : 0 ≤ u' + t * p' + κ) (h3 : 0 ≤ v + t * q - κ) (h4 : 0 ≤ v' + t * q' - κ) :
    (0 < p' + q ∧ -(u + v) / (p + q) < -(u' + v) / (p' + q)) ∨ (0 < p + q' ∧ -(u + v) / (p + q) < -(u + v') / (p + q')) := by
  set τ := -(u + v) / (p + q) with hτ
  have e : u + v + τ * (p + q) = 0 := by rw [hτ]; field_simp; ring
  have e' : u' + v' + τ * (p' + q') < 0 := by rw [lt_div_iff₀ g'] at l; linarith
  have tt : τ ≤ t := by
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h g; linarith
  have one : ∀ {U V R Q : ℝ}, U + V + τ * (R + Q) < 0 → 0 ≤ U + V + t * (R + Q) → 0 < R + Q ∧ τ < -(U + V) / (R + Q) := by
    intro U V R Q h h'
    have : 0 < R + Q := by
      by_contra hh; push Not at hh
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr tt) hh; nlinarith
    exact ⟨this, by rw [lt_div_iff₀ this]; linarith⟩
  by_cases c : u' + v + τ * (p' + q) < 0
  · exact Or.inl (one c (by linarith))
  · push Not at c
    exact Or.inr (one (by linarith) (by linarith))

/-- a linear function along points of a convex graph has no signs `+ - + -` -/
lemma noalt {s σ : ℕ → ℝ} {M : ℕ} (mono : ∀ i j, i < j → j < M → s i < s j)
    (chord : ∀ i j k, i < j → j < k → k < M → σ j * (s k - s i) ≤ σ i * (s k - s j) + σ k * (s j - s i)) (f : ℕ → ℝ) (c1 c2 c3 : ℝ)
    (hf : ∀ k, f k = c1 * s k + c2 * σ k + c3) {i j k l : ℕ} (h1 : i < j) (h2 : j < k) (h3 : k < l) (h4 : l < M) :
    ¬ (0 < f i ∧ f j < 0 ∧ 0 < f k ∧ f l < 0) := by
  rintro ⟨a1, a2, a3, a4⟩
  have m1 := sub_pos.mpr (mono i j h1 (by omega))
  have m2 := sub_pos.mpr (mono j k h2 (by omega))
  have m3 := sub_pos.mpr (mono k l h3 h4)
  rcases le_total 0 c2 with h | h
  · have c := mul_le_mul_of_nonneg_left (chord j k l h2 h3 h4) h
    have x1 := mul_neg_of_neg_of_pos a2 m3
    have x2 := mul_neg_of_neg_of_pos a4 m2
    have x3 := mul_pos a3 (add_pos m2 m3)
    rw [hf] at x1 x2 x3
    nlinarith
  · have c := mul_le_mul_of_nonpos_left (chord i j k h1 h2 (by omega)) h
    have x1 := mul_pos a1 m2
    have x2 := mul_pos a3 m1
    have x3 := mul_neg_of_neg_of_pos a2 (add_pos m1 m2)
    rw [hf] at x1 x2 x3
    nlinarith

/-- an affine function `c + ε d` that is not the zero function has no zero for small `ε > 0` -/
lemma small_ne {c d : ℝ} (h : d ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c + ε * d ≠ 0 := by
  by_cases hc : c = 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hc, zero_add]; exact mul_ne_zero (ne_of_gt hε) h
  · have t : Tendsto (fun ε : ℝ => c + ε * d) (𝓝[>] 0) (𝓝 (c + 0 * d)) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at t
    exact t.eventually_ne hc
lemma small_lt {c d : ℝ} (h : c < 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c + ε * d < 0 := by
  have t : Tendsto (fun ε : ℝ => c + ε * d) (𝓝[>] 0) (𝓝 (c + 0 * d)) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, add_zero] at t
  exact t.eventually_lt_const h

/-- the value of a pair (the least `τ` that both corners allow) after a small move `ε δ` -/
noncomputable def TT {A B : Type} (s σ : ℕ → ℝ) (α : A → V4) (β : B → V4) (d : A → ℝ) (d' : B → ℝ) (ε : ℝ) (k : ℕ) (a : A) (b : B) : ℝ :=
  -(lo (s k) (σ k) (α a) + ε * d a + (lo (s k) (σ k) (β b) + ε * d' b)) / ((α a).2.1 + (β b).2.1)

lemma TT_eq {A B : Type} (s σ : ℕ → ℝ) (α : A → V4) (β : B → V4) (d : A → ℝ) (d' : B → ℝ) (ε : ℝ) (k : ℕ) (a : A) (b : B) :
    TT s σ α β d d' ε k a b = TT s σ α β d d' 0 k a b + ε * (-((d a + d' b) / ((α a).2.1 + (β b).2.1))) := by unfold TT; ring

/-- small numbers after which no two pairs have the same value, and the pairs of the members stay the best -/
lemma move {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (M : ℕ) (s σ : ℕ → ℝ) (α : A → V4) (β : B → V4) (ia : ℕ → A) (ib : ℕ → B)
    (top : ∀ k, k < M → ∀ a b, 0 < (α a).2.1 + (β b).2.1 → (a, b) ≠ (ia k, ib k) → TT s σ α β 0 0 0 k a b < TT s σ α β 0 0 0 k (ia k) (ib k)) :
    ∃ (d : A → ℝ) (d' : B → ℝ) (ε : ℝ), 0 < ε ∧ (∀ a, 0 < d a) ∧ (∀ b, 0 < d' b) ∧
      (∀ k, k < M → ∀ a b a' b', 0 < (α a).2.1 + (β b).2.1 → 0 < (α a').2.1 + (β b').2.1 → TT s σ α β d d' ε k a b = TT s σ α β d d' ε k a' b' → a = a' ∧ b = b') ∧
      ∀ k, k < M → ∀ a b, 0 < (α a).2.1 + (β b).2.1 → (a, b) ≠ (ia k, ib k) → TT s σ α β d d' ε k a b < TT s σ α β d d' ε k (ia k) (ib k) := by
  let P : A → B → ℝ := fun a b => (α a).2.1 + (β b).2.1
  let l1 : A × B → (A ⊕ B → ℝ) := fun w => Pi.single (.inl w.1) (1 / P w.1 w.2) + Pi.single (.inr w.2) (1 / P w.1 w.2)
  have l1s : ∀ w (δ : A ⊕ B → ℝ), ∑ c, l1 w c * δ c = (δ (.inl w.1) + δ (.inr w.2)) / P w.1 w.2 := fun w δ => by
    simp only [l1, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]; ring
  let G : Finset ((A × B) × (A × B)) := univ.filter fun w => 0 < P w.1.1 w.1.2 ∧ 0 < P w.2.1 w.2.2 ∧ w.1 ≠ w.2
  obtain ⟨δ, δ0, hδ⟩ := generic (G.image fun w => l1 w.1 - l1 w.2) (by
    intro l hl h0
    obtain ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, hw, rfl⟩ := mem_image.mp hl
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hw
    simp only at h1 h2 h3 h0
    have ne : 1 / P a b ≠ 0 := (one_div_pos.mpr h1).ne'
    by_cases ha : a = a'
    · have hb : b ≠ b' := fun h => h3 (by rw [ha, h])
      have := congrFun h0 (.inr b)
      simp [l1, Pi.single_apply, hb] at this
      exact h1.ne' this
    · have := congrFun h0 (.inl a)
      simp [l1, Pi.single_apply, ha] at this
      exact h1.ne' this)
  have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k ∈ range M, ∀ w ∈ G, TT s σ α β (fun a => δ (.inl a)) (fun b => δ (.inr b)) ε k w.1.1 w.1.2 -
      TT s σ α β (fun a => δ (.inl a)) (fun b => δ (.inr b)) ε k w.2.1 w.2.2 ≠ 0 := by
    rw [eventually_all_finset]; intro k _
    rw [eventually_all_finset]; intro w hw
    have h := hδ _ (mem_image_of_mem _ hw)
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, l1s] at h
    filter_upwards [small_ne (c := TT s σ α β (fun a => δ (.inl a)) (fun b => δ (.inr b)) 0 k w.1.1 w.1.2 - TT s σ α β (fun a => δ (.inl a)) (fun b => δ (.inr b)) 0 k w.2.1 w.2.2)
      (neg_ne_zero.mpr h)] with ε hε h'
    apply hε
    rw [TT_eq, TT_eq (ε := ε) (a := w.2.1)] at h'
    simp only [P]
    linarith
  have zz : ∀ k a b, TT s σ α β (fun a => δ (.inl a)) (fun b => δ (.inr b)) 0 k a b = TT s σ α β 0 0 0 k a b := fun k a b => by simp [TT]
  have E2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k ∈ range M, ∀ w ∈ (univ : Finset (A × B)).filter (fun w => 0 < P w.1 w.2 ∧ w ≠ (ia k, ib k)),
      TT s σ α β (fun a => δ (.inl a)) (fun b => δ (.inr b)) ε k w.1 w.2 - TT s σ α β (fun a => δ (.inl a)) (fun b => δ (.inr b)) ε k (ia k) (ib k) < 0 := by
    rw [eventually_all_finset]; intro k hk
    rw [eventually_all_finset]; intro w hw
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hw
    have h := top k (mem_range.mp hk) w.1 w.2 h1 h2
    rw [← zz, ← zz] at h
    filter_upwards [small_lt (d := -((δ (.inl w.1) + δ (.inr w.2)) / ((α w.1).2.1 + (β w.2).2.1)) - -((δ (.inl (ia k)) + δ (.inr (ib k))) / ((α (ia k)).2.1 + (β (ib k)).2.1)))
      (sub_neg.mpr h)] with ε hε
    rw [TT_eq, TT_eq (ε := ε) (a := ia k)]
    linarith
  obtain ⟨ε, h1, h2, h3⟩ := (E1.and (E2.and self_mem_nhdsWithin)).exists
  refine ⟨_, _, ε, h3, fun a => δ0 (.inl a), fun b => δ0 (.inr b), fun k hk a b a' b' g g' e => ?_, fun k hk a b g ne =>
    sub_neg.mp (h2 k (mem_range.mpr hk) (a, b) (mem_filter.mpr ⟨mem_univ _, g, ne⟩))⟩
  by_contra hc
  exact h1 k (mem_range.mpr hk) ((a, b), (a', b')) (mem_filter.mpr ⟨mem_univ _, g, g', fun h => hc (Prod.ext_iff.mp h)⟩) (sub_eq_zero.mpr e)
end Shapes.Bend
