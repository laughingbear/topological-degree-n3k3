import Grid.CircleL

/-!
# A small move of the points: general position, the common heights stay
-/
open Finset Filter Topology
open TwoPolygons hiding sg
set_option maxHeartbeats 2000000
namespace Shapes.Grid

lemma ev_det {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (A + ε • B).det ≠ 0 := by
  classical
  let p : Polynomial ℝ := ((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C + A.map Polynomial.C).det
  have hp : p ≠ 0 := by
    intro h
    have := Polynomial.coeff_det_X_add_C_card B A
    rw [show ((Polynomial.X : Polynomial ℝ) • B.map Polynomial.C + A.map Polynomial.C).det = 0 from h] at this
    exact hB (by simpa using this.symm)
  have he : ∀ ε, p.eval ε = (A + ε • B).det := fun ε => by
    show Polynomial.evalRingHom ε _ = _
    rw [RingHom.map_det]; congr 1; ext i j; simp; ring
  have hf : ((p.roots.toFinset : Set ℝ) \ {0}).Finite := (Finset.finite_toSet _).subset Set.diff_subset
  have h1 : ((p.roots.toFinset : Set ℝ) \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := hf.isClosed.compl_mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with ε h2 h3 h4
  refine h2 ⟨?_, h3⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hp).mpr (by rw [Polynomial.IsRoot, he, h4])

/-- directions of the move -/
def qv (i : ℕ) : V4 := ![1, (i : ℝ), (i : ℝ) ^ 2, (i : ℝ) ^ 3]

lemma ev_D (P : ℕ → V4) {a b c d : ℕ} (nd : [a, b, c, d].Nodup) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), D (P a + ε • qv a) (P b + ε • qv b) (P c + ε • qv c) (P d + ε • qv d) ≠ 0 := by
  have hB : (Matrix.vandermonde ![(a : ℝ), b, c, d]).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;> first | rfl | (exfalso; omega)
  filter_upwards [ev_det (Matrix.of ![P a, P b, P c, P d]) _ hB] with ε h
  convert h using 1
  unfold D
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [qv, Matrix.vandermonde_apply]

lemma ev_E (P : ℕ → V4) (h : ℕ → ℝ) {a b c d e : ℕ} (nd : [a, b, c, d, e].Nodup) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), E5 (lift (P a + ε • qv a) (h a + ε * (a : ℝ) ^ 4)) (lift (P b + ε • qv b) (h b + ε * (b : ℝ) ^ 4)) (lift (P c + ε • qv c) (h c + ε * (c : ℝ) ^ 4))
      (lift (P d + ε • qv d) (h d + ε * (d : ℝ) ^ 4)) (lift (P e + ε • qv e) (h e + ε * (e : ℝ) ^ 4)) ≠ 0 := by
  have hB : (Matrix.vandermonde ![(a : ℝ), b, c, d, e]).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;> first | rfl | (exfalso; omega)
  filter_upwards [ev_det (Matrix.of ![lift (P a) (h a), lift (P b) (h b), lift (P c) (h c), lift (P d) (h d), lift (P e) (h e)]) _ hB] with ε h
  convert h using 1
  unfold E5
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [qv, lift, Matrix.vandermonde_apply]

lemma ev_heights {P : ℕ → V4} {ms : List (List ℕ)} {h : ℕ → ℝ} (H : Heights P ms h)
    (hr : ∀ t ∈ ms, ∃ a b c, t = [a, b, c] ∧ LinearIndependent ℝ ![P a, P b, P c]) (q : ℕ → V4) (k : ℕ → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Heights (fun i => P i + ε • q i) ms (fun i => h i + ε * k i) := by
  classical
  have fin : ∀ l : List (List ℕ), {t | t ∈ l}.Finite := fun l => l.finite_toSet
  refine (eventually_all_finite (fin ms)).mpr fun t ht => ?_
  obtain ⟨a, b, c, rfl, li⟩ := hr t ht
  obtain ⟨y, y1, y2⟩ := H _ ht
  obtain ⟨w, hw⟩ : ∃ w : V4, w ∉ Submodule.span ℝ (Set.range ![P a, P b, P c]) := by
    by_contra hn
    push Not at hn
    have e : Submodule.span ℝ (Set.range ![P a, P b, P c]) = ⊤ := Submodule.eq_top_iff'.mpr hn
    have := finrank_span_eq_card li
    rw [e, finrank_top] at this
    simp at this
  have li4 : LinearIndependent ℝ (![w, P a, P b, P c] : Fin 4 → V4) := linearIndependent_finCons.mpr ⟨li, hw⟩
  let M : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun ε => Matrix.of ![w, P a + ε • q a, P b + ε • q b, P c + ε • q c]
  let r : ℝ → V4 := fun ε => ![∑ i, y i * w i, h a + ε * k a, h b + ε * k b, h c + ε * k c]
  have M0 : (M 0).det ≠ 0 := by
    have : M 0 = Matrix.of ![w, P a, P b, P c] := by simp [M]
    rw [this]
    have u := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of ![w, P a, P b, P c])).mp li4
    exact ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero
  have cM : Continuous M := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> simp [M] <;> fun_prop
  have cr : Continuous r := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [r] <;> fun_prop
  let c' : ℝ → V4 := fun ε => (M ε).det⁻¹ • ((M ε).adjugate.mulVec (r ε))
  have cc : ContinuousAt c' 0 := (cM.matrix_det.continuousAt.inv₀ M0).smul (cM.matrix_adjugate.matrix_mulVec cr).continuousAt
  have sol : ∀ ε, (M ε).det ≠ 0 → (M ε).mulVec (c' ε) = r ε := fun ε hε => by
    simp only [c', Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    rw [inv_mul_cancel₀ hε, one_smul]
  have dot : ∀ (x v : V4), ∑ i, x i * v i = v ⬝ᵥ x := fun x v => sum_congr rfl fun i _ => mul_comm _ _
  have c0 : c' 0 = y := by
    have e : (M 0).mulVec y = r 0 := by
      funext i
      have h1 := y1 a (by simp)
      have h2 := y1 b (by simp)
      have h3 := y1 c (by simp)
      rw [dot] at h1 h2 h3
      fin_cases i
      · show w ⬝ᵥ y = ∑ i, y i * w i
        rw [dot]
      · show (P a + (0 : ℝ) • q a) ⬝ᵥ y = h a + 0 * k a
        rw [zero_smul, add_zero, h1]; ring
      · show (P b + (0 : ℝ) • q b) ⬝ᵥ y = h b + 0 * k b
        rw [zero_smul, add_zero, h2]; ring
      · show (P c + (0 : ℝ) • q c) ⬝ᵥ y = h c + 0 * k c
        rw [zero_smul, add_zero, h3]; ring
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr M0.isUnit) ((sol 0 M0).trans e.symm)
  have ed : ∀ᶠ ε in 𝓝 (0 : ℝ), (M ε).det ≠ 0 := cM.matrix_det.continuousAt.eventually_ne M0
  have strict : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t' ∈ {t' | t' ∈ ms}, ∀ p ∈ {p | p ∈ t'}, p ∉ [a, b, c] → ∑ i, c' ε i * (P p + ε • q p) i < h p + ε * k p := by
    refine (eventually_all_finite (fin ms)).mpr fun t' ht' => (eventually_all_finite (List.finite_toSet t')).mpr fun p hp => ?_
    by_cases hn : p ∈ [a, b, c]
    · exact Eventually.of_forall fun _ h => absurd hn h
    · have s := y2 t' ht' p hp hn
      have cl : ContinuousAt (fun ε : ℝ => ∑ i, c' ε i * (P p + ε • q p) i) 0 := by
        refine tendsto_finsetSum _ fun i _ => ?_
        refine ContinuousAt.mul ((continuous_apply i).continuousAt.comp cc) ?_
        have : Continuous fun ε : ℝ => (P p + ε • q p) i := by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
        exact this.continuousAt
      have cr : ContinuousAt (fun ε : ℝ => h p + ε * k p) 0 := (by fun_prop : Continuous fun ε : ℝ => h p + ε * k p).continuousAt
      have s0 : ∑ i, c' 0 i * (P p + (0 : ℝ) • q p) i < h p + 0 * k p := by rw [c0, zero_smul, add_zero, zero_mul, add_zero]; exact s
      filter_upwards [cl.eventually_lt cr s0] with ε hε _ using hε
  filter_upwards [ed, strict] with ε h1 h2
  refine ⟨c' ε, fun p hp => ?_, h2⟩
  have e := sol ε h1
  rw [dot]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [congrFun e 1, congrFun e 2, congrFun e 3]

/-- **General position.** Finitely many families of real triangles, each with common heights: after a small move of the points any four points are
independent, and each family has common heights in general position. -/
theorem move (P : ℕ → V4) (N : ℕ) {Λ : Type*} [Finite Λ] (ms : Λ → List (List ℕ)) (H : ∀ l, ∃ h, Heights P (ms l) h)
    (hr : ∀ l, ∀ t ∈ ms l, ∃ a b c, t = [a, b, c] ∧ LinearIndependent ℝ ![P a, P b, P c]) :
    ∃ Q : ℕ → V4, Gen4 Q N ∧ ∀ l, ∃ h, Heights Q (ms l) h ∧ Gen5 Q h N := by
  classical
  choose h hh using H
  have e1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Gen4 (fun i => P i + ε • qv i) N := by
    have : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ v : Fin N × Fin N × Fin N × Fin N, [(v.1 : ℕ), v.2.1, v.2.2.1, v.2.2.2].Nodup →
        D (P v.1 + ε • qv v.1) (P v.2.1 + ε • qv v.2.1) (P v.2.2.1 + ε • qv v.2.2.1) (P v.2.2.2 + ε • qv v.2.2.2) ≠ 0 := by
      refine eventually_all.mpr fun v => ?_
      by_cases nd : [(v.1 : ℕ), v.2.1, v.2.2.1, v.2.2.2].Nodup
      · filter_upwards [ev_D P nd] with ε hε _ using hε
      · exact Eventually.of_forall fun _ h => absurd h nd
    filter_upwards [this] with ε hε a b c d nd hN
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hN
    exact hε (⟨a, hN.1⟩, ⟨b, hN.2.1⟩, ⟨c, hN.2.2.1⟩, ⟨d, hN.2.2.2⟩) nd
  have e2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ l, Heights (fun i => P i + ε • qv i) (ms l) (fun i => h l i + ε * (i : ℝ) ^ 4) ∧
      Gen5 (fun i => P i + ε • qv i) (fun i => h l i + ε * (i : ℝ) ^ 4) N := by
    refine eventually_all.mpr fun l => ?_
    have : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ v : Fin N × Fin N × Fin N × Fin N × Fin N, [(v.1 : ℕ), v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2].Nodup →
        E5 (lift (P v.1 + ε • qv v.1) (h l v.1 + ε * ((v.1 : ℕ) : ℝ) ^ 4)) (lift (P v.2.1 + ε • qv v.2.1) (h l v.2.1 + ε * ((v.2.1 : ℕ) : ℝ) ^ 4))
          (lift (P v.2.2.1 + ε • qv v.2.2.1) (h l v.2.2.1 + ε * ((v.2.2.1 : ℕ) : ℝ) ^ 4)) (lift (P v.2.2.2.1 + ε • qv v.2.2.2.1) (h l v.2.2.2.1 + ε * ((v.2.2.2.1 : ℕ) : ℝ) ^ 4))
          (lift (P v.2.2.2.2 + ε • qv v.2.2.2.2) (h l v.2.2.2.2 + ε * ((v.2.2.2.2 : ℕ) : ℝ) ^ 4)) ≠ 0 := by
      refine eventually_all.mpr fun v => ?_
      by_cases nd : [(v.1 : ℕ), v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2].Nodup
      · filter_upwards [ev_E P (h l) nd] with ε hε _ using hε
      · exact Eventually.of_forall fun _ h => absurd h nd
    filter_upwards [this, (ev_heights (hh l) (hr l) qv fun i => (i : ℝ) ^ 4).filter_mono nhdsWithin_le_nhds] with ε hε h2
    refine ⟨h2, fun a b c d e nd hN => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hN
    exact hε (⟨a, hN.1⟩, ⟨b, hN.2.1⟩, ⟨c, hN.2.2.1⟩, ⟨d, hN.2.2.2.1⟩, ⟨e, hN.2.2.2.2⟩) nd
  obtain ⟨ε, h1, h2⟩ := (e1.and e2).exists
  exact ⟨_, h1, fun l => ⟨_, h2 l⟩⟩

end Shapes.Grid
#print axioms Shapes.Grid.move
