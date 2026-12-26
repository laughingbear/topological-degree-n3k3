import Grid.Rules

/-!
# The circle lemma (P922, section 1): three triangles that do not overlap in a circle have common heights
-/
open Finset
open TwoPolygons hiding sg
namespace Shapes.Grid

/-- theorem of the alternative -/
lemma motzkin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J K : Type*} [Fintype J] [Fintype K]
    (a : J → E) (b : K → E) : (∃ f : E →ₗ[ℝ] ℝ, (∀ j, 0 < f (a j)) ∧ ∀ k, f (b k) = 0) ∨
      ∃ (l : J → ℝ) (m : K → ℝ), (∀ j, 0 ≤ l j) ∧ (∃ j, 0 < l j) ∧ ∑ j, l j • a j + ∑ k, m k • b k = 0 := by
  classical
  let φ : (J → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ a
  let ψ : (K → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ b
  have hφ : ∀ l, φ l = ∑ j, l j • a j := fun l => Fintype.linearCombination_apply ℝ a l
  have hψ : ∀ l, ψ l = ∑ j, l j • b j := fun l => Fintype.linearCombination_apply ℝ b l
  by_cases hd : Disjoint (φ '' stdSimplex ℝ J) (LinearMap.range ψ : Set E)
  · left
    obtain ⟨f, u, v, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed ((convex_stdSimplex ℝ J).linear_image φ)
      ((isCompact_stdSimplex ℝ J).image (LinearMap.continuous_of_finiteDimensional φ)) (LinearMap.range ψ).convex
      (LinearMap.range ψ).closed_of_finiteDimensional hd
    have v0 : v < 0 := by simpa using h3 0 (Submodule.zero_mem _)
    refine ⟨-(f : E →ₗ[ℝ] ℝ), fun j => ?_, fun k => ?_⟩
    · have := h1 (a j) ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, by rw [hφ]; simp [Pi.single_apply]⟩
      simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe]; linarith
    · have hb : b k ∈ LinearMap.range ψ := ⟨Pi.single k 1, by rw [hψ]; simp [Pi.single_apply]⟩
      by_contra hne
      have hne : f (b k) ≠ 0 := by simpa using hne
      have := h3 ((v / f (b k)) • b k) (Submodule.smul_mem _ _ hb)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
      exact lt_irrefl _ this
  · right
    obtain ⟨x, ⟨l, hl, rfl⟩, ⟨m, hm⟩⟩ := Set.not_disjoint_iff.mp hd
    refine ⟨l, fun k => - m k, hl.1, ?_, ?_⟩
    · by_contra hn
      push Not at hn
      have := Finset.sum_nonpos (s := univ) fun j _ => hn j
      rw [hl.2] at this; norm_num at this
    · rw [← hφ, ← hm, hψ]; simp

/-- two triangles: weights that may be negative at common corners can be made `≥ 0` -/
lemma pairw {P : ℕ → V4} {s t : Fin 3 → ℕ} (hs : Function.Injective s) (ht : Function.Injective t) {α β : Fin 3 → ℝ}
    (hα : ∀ k, (∀ k', t k' ≠ s k) → 0 ≤ α k) (hβ : ∀ k, (∀ k', s k' ≠ t k) → 0 ≤ β k) :
    ∃ x z : Fin 3 → ℝ, (∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ z k) ∧
      ∑ k, x k • P (s k) - ∑ k, z k • P (t k) = ∑ k, α k • P (s k) - ∑ k, β k • P (t k) ∧
      (∀ k, (∀ k', t k' ≠ s k) → x k = α k) ∧ ∀ k, (∀ k', s k' ≠ t k) → z k = β k := by
  classical
  have key : ∀ {s t : Fin 3 → ℕ} (_ : Function.Injective s) {β : Fin 3 → ℝ} (_ : ∀ k, (∀ k', s k' ≠ t k) → 0 ≤ β k),
      ∑ k, (∑ k', if t k' = s k then (β k')⁻ else 0) • P (s k) = ∑ k', (β k')⁻ • P (t k') := by
    intro s t hs β hβ
    simp only [sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k' _ => ?_
    by_cases h : ∃ k, s k = t k'
    · obtain ⟨k, hk⟩ := h
      rw [sum_eq_single k]
      · rw [ite_eq_left hk.symm, hk]
      · intro j _ hj; rw [ite_eq_right (fun e => hj (hs (e.symm.trans hk.symm))), zero_smul]
      · intro h; exact absurd (mem_univ _) h
    · push Not at h
      have := hβ k' h
      rw [negPart_eq_zero.mpr this]; simp
  have dec : ∀ (γ : Fin 3 → ℝ) (u : Fin 3 → ℕ), ∑ k, γ k • P (u k) = ∑ k, (γ k)⁺ • P (u k) - ∑ k, (γ k)⁻ • P (u k) := fun γ u => by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by rw [← sub_smul, posPart_sub_negPart]
  refine ⟨fun k => (α k)⁺ + ∑ k', if t k' = s k then (β k')⁻ else 0, fun k => (β k)⁺ + ∑ k', if s k' = t k then (α k')⁻ else 0,
    fun k => add_nonneg (posPart_nonneg _) (sum_nonneg fun k' _ => by split <;> simp), fun k => add_nonneg (posPart_nonneg _) (sum_nonneg fun k' _ => by split <;> simp), ?_, ?_, ?_⟩
  · simp only [add_smul, sum_add_distrib]
    rw [key hs hβ, key ht hα, dec α s, dec β t]; abel
  · intro k hk
    simp only [hk, if_false, sum_const_zero, add_zero]; exact posPart_eq_self.mpr (hα k hk)
  · intro k hk
    simp only [hk, if_false, sum_const_zero, add_zero]; exact posPart_eq_self.mpr (hβ k hk)

theorem circle_lemma {P : ℕ → V4} {t : Fin 3 → Fin 3 → ℕ} (ti : ∀ i, Function.Injective (t i))
    (hr : ∀ i j k k', SameRay (P (t i k)) (P (t j k')) → t i k = t j k')
    (hc : ¬ Circle (fun k => P (t 0 k)) (fun k => P (t 1 k)) (fun k => P (t 2 k))) :
    ∃ h, Heights P [List.ofFn (t 0), List.ofFn (t 1), List.ofFn (t 2)] h := by
  classical
  let X := Fin 3 × Fin 3 × Fin 3
  let S : X → Prop := fun x => ∀ k', t x.2.1 k' ≠ t x.1 x.2.2
  let w : X → (Fin 3 → V4) := fun x => Pi.single x.1 (P (t x.1 x.2.2)) - Pi.single x.2.1 (P (t x.1 x.2.2))
  rcases motzkin (fun x : {x // S x} => w x) (fun x : {x // ¬ S x} => w x) with ⟨f, f1, f2⟩ | ⟨l, m, l1, ⟨⟨x0, hx0⟩, l2⟩, l3⟩
  · -- heights
    let F : Fin 3 → V4 →ₗ[ℝ] ℝ := fun i => f ∘ₗ LinearMap.single ℝ (fun _ => V4) i
    have Fw : ∀ x, f (w x) = F x.1 (P (t x.1 x.2.2)) - F x.2.1 (P (t x.1 x.2.2)) := fun x => by simp only [w, map_sub]; rfl
    have g1 : ∀ i j k, (∀ k', t j k' ≠ t i k) → F j (P (t i k)) < F i (P (t i k)) := fun i j k h => by
      have : 0 < f (w (i, j, k)) := f1 ⟨(i, j, k), h⟩
      rw [Fw] at this; exact sub_pos.mp this
    have g2 : ∀ i j k k', t j k' = t i k → F j (P (t i k)) = F i (P (t i k)) := fun i j k k' h => by
      have : f (w (i, j, k)) = 0 := f2 ⟨(i, j, k), fun hh => hh k' h⟩
      rw [Fw] at this; exact (sub_eq_zero.mp this).symm
    let h : ℕ → ℝ := fun p => if hp : ∃ x : Fin 3 × Fin 3, t x.1 x.2 = p then F hp.choose.1 (P p) else 0
    have hh : ∀ i k, h (t i k) = F i (P (t i k)) := fun i k => by
      have hp : ∃ x : Fin 3 × Fin 3, t x.1 x.2 = t i k := ⟨(i, k), rfl⟩
      simp only [h, dif_pos hp]
      exact g2 i _ k _ hp.choose_spec
    refine ⟨h, ?_⟩
    have all : ∀ u ∈ [List.ofFn (t 0), List.ofFn (t 1), List.ofFn (t 2)], ∃ i, u = List.ofFn (t i) := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    intro u hu
    obtain ⟨i, rfl⟩ := all u hu
    have ev : ∀ p : V4, ∑ j, F i (fun j' => if j = j' then 1 else 0) * p j = F i p := fun p => by
      rw [LinearMap.pi_apply_eq_sum_univ (F i) p]; exact sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
    refine ⟨fun j => F i fun j' => if j = j' then 1 else 0, fun p hp => ?_, fun u' hu' p hp hn => ?_⟩
    · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      rw [ev, hh]
    · obtain ⟨i', rfl⟩ := all u' hu'
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      rw [ev, hh]
      exact g1 i' i k fun k' e => hn ((List.mem_ofFn' _ _).mpr ⟨k', e⟩)
  · -- a circle
    exfalso
    let c : X → ℝ := fun x => if h : S x then l ⟨x, h⟩ else m ⟨x, h⟩
    have c1 : ∀ x, S x → 0 ≤ c x := fun x h => by simp only [c, dif_pos h]; exact l1 _
    have c2 : 0 < c x0 := by simp only [c, dif_pos hx0]; exact l2
    have c3 : ∑ x, c x • w x = 0 := by
      rw [← Fintype.sum_subtype_add_sum_subtype S, ← l3]
      congr 1
      · exact sum_congr rfl fun x _ => by simp only [c, dif_pos x.2]
      · exact sum_congr rfl fun x _ => by simp only [c, dif_neg x.2]
    let u : Fin 3 → Fin 3 → V4 := fun i j => ∑ k, c (i, j, k) • P (t i k)
    have bal : ∀ i, ∑ j, u i j - ∑ j, u j i = 0 := fun i => by
      have := congrFun c3 i
      rw [Fintype.sum_prod_type] at this
      simp only [Fintype.sum_prod_type, w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, sum_sub_distrib, Pi.zero_apply] at this
      rw [← this]
      congr 1
      · symm; rw [sum_eq_single i]
        · simp [u]
        · intro j _ hj; simp [Pi.single_eq_of_ne' hj]
        · simp
      · refine sum_congr rfl fun j _ => ?_
        symm; rw [sum_eq_single i]
        · simp [u]
        · intro j' _ hj; simp [Pi.single_eq_of_ne' hj]
        · simp
    have b0 := bal 0
    have b1 := bal 1
    simp only [Fin.sum_univ_three] at b0 b1
    obtain ⟨x1, z2, p1, p2, p3, p4, p5⟩ := pairw (P := P) (ti 0) (ti 1) (α := fun k => c (0, 1, k)) (β := fun k => c (1, 0, k)) (fun k h => c1 (0, 1, k) h) (fun k h => c1 (1, 0, k) h)
    obtain ⟨x2, z3, q1, q2, q3, q4, q5⟩ := pairw (P := P) (ti 1) (ti 2) (α := fun k => c (1, 2, k)) (β := fun k => c (2, 1, k)) (fun k h => c1 (1, 2, k) h) (fun k h => c1 (2, 1, k) h)
    obtain ⟨x3, z1, r1, r2, r3, r4, r5⟩ := pairw (P := P) (ti 2) (ti 0) (α := fun k => c (2, 0, k)) (β := fun k => c (0, 2, k)) (fun k h => c1 (2, 0, k) h) (fun k h => c1 (0, 2, k) h)
    have p3 : ∑ k, x1 k • P (t 0 k) - ∑ k, z2 k • P (t 1 k) = u 0 1 - u 1 0 := p3
    have q3 : ∑ k, x2 k • P (t 1 k) - ∑ k, z3 k • P (t 2 k) = u 1 2 - u 2 1 := q3
    have r3 : ∑ k, x3 k • P (t 2 k) - ∑ k, z1 k • P (t 0 k) = u 2 0 - u 0 2 := r3
    refine hc ⟨u 0 1 - u 1 0, x1, z1, x2, z2, x3, z3, ⟨p1, r2, q1, p2, r1, q2⟩, p3.symm, ?_, ?_, ?_⟩
    · show _ = ∑ k, x2 k • P (t 1 k) - ∑ k, z3 k • P (t 2 k)
      rw [q3, ← sub_eq_zero]; rw [← neg_eq_zero, ← b1]; abel
    · show _ = ∑ k, x3 k • P (t 2 k) - ∑ k, z1 k • P (t 0 k)
      rw [r3, ← sub_eq_zero, ← b0]; abel
    · have nc : ∀ i j k, (∀ k', t j k' ≠ t i k) → ¬ Corner (P (t i k)) fun k => P (t j k) := fun i j k h => by
        rintro ⟨k', e⟩; exact h k' (hr _ _ _ _ e).symm
      obtain ⟨i, j, k⟩ := x0
      have hx0 : ∀ k', t j k' ≠ t i k := hx0
      have nn : i ≠ j := fun e => hx0 k (by rw [e])
      have N := nc i j k hx0
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl nn | skip
      · exact Or.inl (Or.inl ⟨k, by rw [p4 k hx0]; exact c2, N⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨k, by rw [r5 k hx0]; exact c2, N⟩))
      · exact Or.inl (Or.inr ⟨k, by rw [p5 k hx0]; exact c2, N⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨k, by rw [q4 k hx0]; exact c2, N⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨k, by rw [r4 k hx0]; exact c2, N⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨k, by rw [q5 k hx0]; exact c2, N⟩))

end Shapes.Grid
#print axioms Shapes.Grid.circle_lemma
