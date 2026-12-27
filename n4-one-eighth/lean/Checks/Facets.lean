import Bend.EriCor
open Finset Module Shapes Shapes.Eri
namespace B642

lemma hullE {F : Set P4} (h1 : IsCompact F) (h2 : Convex ℝ F) (h3 : (F.extremePoints ℝ).Finite) :
    convexHull ℝ (F.extremePoints ℝ) = F := by
  have := closure_convexHull_extremePoints h1 h2
  rwa [(h3.isClosed_convexHull ℝ).closure_eq] at this

/-- corners of the hull = V -/
lemma ext_eq {V : Finset P4} (hV : IsPolytope4 V) : (convexHull ℝ (V : Set P4)).extremePoints ℝ = V := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun p hp => ?_
  by_contra hn
  have hf : ((convexHull ℝ (V : Set P4)).extremePoints ℝ).Finite := V.finite_toSet.subset extremePoints_convexHull_subset
  have h1 := hullE (V.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _) hf
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.mp hV.corners p hp ?_
  have h2 : p ∈ convexHull ℝ (V : Set P4) := subset_convexHull ℝ _ hp
  rw [← h1] at h2
  refine convexHull_mono (t := (V : Set P4) \ {p}) (fun q hq => ?_) h2
  exact ⟨extremePoints_convexHull_subset hq, fun h => hn (by rw [← Set.mem_singleton_iff.mp h]; exact hq)⟩

/-- converse direction: every member of nonSimplex gives a member of the set counted in EricksonSets -/
theorem conv_nonSimplex {V Q : Finset P4} (hV : IsPolytope4 V) (hQ : Q ∈ nonSimplex V) :
    convexHull ℝ (Q : Set P4) ∈ {F ∈ Facets (convexHull ℝ (V : Set P4)) | ¬ IsSimplex F} := by
  obtain ⟨⟨φ, c, h1, h2, h3⟩, h4⟩ := hQ
  have hQV : (Q : Set P4) ⊆ V := fun x hx => ((h2 x).mp hx).1
  have hsub : convexHull ℝ (Q : Set P4) ⊆ convexHull ℝ (V : Set P4) := convexHull_mono hQV
  have vs : ∀ S : Set P4, vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S := fun S => by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have ge : ∀ x ∈ convexHull ℝ (V : Set P4), c ≤ φ x := fun x hx =>
    convexHull_min (t := {x | c ≤ φ x}) (fun v hv => h1 v hv) (convex_halfSpace_ge φ.isLinear c) hx
  have eqc : ∀ x ∈ convexHull ℝ (Q : Set P4), φ x = c := fun x hx =>
    convexHull_min (t := {x | φ x = c}) (fun v hv => ((h2 v).mp hv).2) (convex_hyperplane φ.isLinear c) hx
  have hne : (Q : Set P4).Nonempty := by
    obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < Q.card); exact ⟨q, hq⟩
  obtain ⟨q, hq⟩ := hne
  let l : StrongDual ℝ P4 := -(LinearMap.toContinuousLinearMap φ)
  have ll : ∀ x, l x = - φ x := fun x => rfl
  let F : Set P4 := {x ∈ convexHull ℝ (V : Set P4) | ∀ y ∈ convexHull ℝ (V : Set P4), l y ≤ l x}
  have hF : IsExposed ℝ (convexHull ℝ (V : Set P4)) F := fun _ => ⟨l, rfl⟩
  have hcomp := V.finite_toSet.isCompact_convexHull ℝ
  have eF : F = convexHull ℝ (Q : Set P4) := by
    refine Set.Subset.antisymm ?_ fun x hx => ⟨hsub hx, fun y hy => by rw [ll, ll, eqc x hx]; linarith [ge y hy]⟩
    have e1 : F.extremePoints ℝ ⊆ Q := fun x hx => by
      have hxF : x ∈ F := extremePoints_subset hx
      rw [hF.isExtreme.extremePoints_eq, ext_eq hV] at hx
      refine (h2 x).mpr ⟨hx.2, le_antisymm ?_ (ge x hxF.1)⟩
      have := hxF.2 q (subset_convexHull ℝ _ (hQV hq))
      rw [ll, ll, ((h2 q).mp hq).2] at this; linarith
    rw [← hullE (hF.isCompact hcomp) (hF.convex (convex_convexHull ℝ _)) (Q.finite_toSet.subset e1)]
    exact convexHull_mono e1
  refine ⟨⟨eF ▸ hF, by rw [vs, h3]⟩, ?_⟩
  rintro ⟨T, hT, e⟩
  have hQT : (Q : Set P4) ⊆ T := fun x hx => by
    have : x ∈ (convexHull ℝ (Q : Set P4)).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset hsub ⟨subset_convexHull ℝ _ hx, by rw [ext_eq hV]; exact hQV hx⟩
    rw [e] at this
    exact extremePoints_convexHull_subset this
  have h5 := card_le_card (by exact_mod_cast hQT : Q ⊆ T)
  have h6 := hT.card_le_finrank_succ
  rw [show Set.range ((↑) : T → P4) = (T : Set P4) by simp, ← vs, ← e, vs, h3, Fintype.card_coe] at h6
  omega

/-! A family: k points on a parabola, two more points: a double pyramid over a k-gon -/
def pt (i : ℕ) : P4 := ![(i : ℝ), (i : ℝ) ^ 2, 0, 0]
def e3 : P4 := ![0, 0, 1, 0]
def e4 : P4 := ![0, 0, 0, 1]
open Classical in
noncomputable def VV (k : ℕ) : Finset P4 := insert e4 (insert e3 ((range k).image pt))
open Classical in
noncomputable def QQ (k : ℕ) : Finset P4 := insert e3 ((range k).image pt)

lemma pt_inj : Function.Injective pt := fun i j h => by
  have := congrFun h 0; simpa [pt] using this
lemma e3_nm (k : ℕ) : e3 ∉ (range k).image pt := fun h => by
  obtain ⟨i, _, h⟩ := mem_image.mp h
  have := congrFun h 2; simp [pt, e3] at this
lemma e4_nm (k : ℕ) : e4 ∉ QQ k := fun h => by
  rcases mem_insert.mp h with h | h
  · have := congrFun h 3; simp [e3, e4] at this
  · obtain ⟨i, _, h⟩ := mem_image.mp h
    have := congrFun h 3; simp [pt, e4] at this
lemma card_QQ (k : ℕ) : (QQ k).card = k + 1 := by
  rw [QQ, card_insert_of_notMem (e3_nm k), card_image_of_injective _ pt_inj, card_range]
lemma card_VV (k : ℕ) : (VV k).card = k + 2 := by
  change (insert e4 (QQ k)).card = _
  rw [card_insert_of_notMem (e4_nm k), card_QQ]

/-- separation: affine function a·x + b, positive on the others, not on p -/
lemma sep {V : Set P4} {p : P4} (a : P4 →ₗ[ℝ] ℝ) (b : ℝ) (h0 : a p ≤ b) (h : ∀ q ∈ V, q ≠ p → b < a q) :
    p ∉ convexHull ℝ (V \ {p}) := fun hp => by
  have := convexHull_min (s := V \ {p}) (t := {x | b < a x}) (fun q hq => h q hq.1 hq.2) (convex_halfSpace_gt a.isLinear b) hp
  exact absurd this (not_lt.mpr h0)

abbrev pr (i : Fin 4) : P4 →ₗ[ℝ] ℝ := LinearMap.proj i

lemma VV_poly {k : ℕ} (hk : 3 ≤ k) : IsPolytope4 (VV k) := by
  classical
  have mem : ∀ q, q ∈ (VV k : Set P4) ↔ q = e4 ∨ q = e3 ∨ ∃ i < k, pt i = q := fun q => by simp [VV]
  refine ⟨convexIndependent_set_iff_notMem_convexHull_sdiff.mpr fun p hp => ?_, ?_⟩
  · rcases (mem p).mp hp with rfl | rfl | ⟨i, hi, rfl⟩
    · refine sep (-pr 3) (-(1/2)) (by simp [e4]; norm_num) fun q hq hn => ?_
      rcases (mem q).mp hq with rfl | rfl | ⟨j, hj, rfl⟩
      · exact absurd rfl hn
      · simp [e3]
      · simp [pt]
    · refine sep (-pr 2) (-(1/2)) (by simp [e3]; norm_num) fun q hq hn => ?_
      rcases (mem q).mp hq with rfl | rfl | ⟨j, hj, rfl⟩
      · simp [e4]
      · exact absurd rfl hn
      · simp [pt]
    · refine sep (pr 1 - (2 * (i : ℝ)) • pr 0 + pr 2 + pr 3) (-(i : ℝ) ^ 2) (by simp [pt]; nlinarith) fun q hq hn => ?_
      rcases (mem q).mp hq with rfl | rfl | ⟨j, hj, rfl⟩
      · simp [e4]; nlinarith [sq_nonneg (i : ℝ)]
      · simp [e3]; nlinarith [sq_nonneg (i : ℝ)]
      · have : (j : ℝ) - i ≠ 0 := sub_ne_zero.mpr fun h => hn (by rw [Nat.cast_injective h])
        have := (sq_pos_iff).mpr this
        simp [pt]; nlinarith
  · have m : ∀ i < k, pt i ∈ (VV k : Set P4) := fun i hi => (mem _).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
    have m3 : e3 ∈ (VV k : Set P4) := (mem _).mpr (Or.inr (Or.inl rfl))
    have m4 : e4 ∈ (VV k : Set P4) := (mem _).mpr (Or.inl rfl)
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ P4 P4 ⟨_, m4⟩, eq_top_iff]
    intro x _
    have z := m 0 (by omega)
    have s : ∀ q ∈ (VV k : Set P4), q - pt 0 ∈ vectorSpan ℝ (VV k : Set P4) := fun q hq => vsub_mem_vectorSpan ℝ hq z
    have : x = (2 * x 0 - x 1) • (pt 1 - pt 0) + ((x 1 - x 0) / 2) • (pt 2 - pt 0) + x 2 • (e3 - pt 0) + x 3 • (e4 - pt 0) := by
      ext i; fin_cases i <;> simp [pt, e3, e4] <;> ring
    rw [this]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (s _ (m 1 (by omega)))) (Submodule.smul_mem _ _ (s _ (m 2 (by omega)))))
      (Submodule.smul_mem _ _ (s _ m3))) (Submodule.smul_mem _ _ (s _ m4))

lemma QQ_ns {k : ℕ} (hk : 4 ≤ k) : QQ k ∈ nonSimplex (VV k) := by
  classical
  refine ⟨⟨pr 3, 0, ?_, ?_, ?_⟩, by rw [card_QQ]; omega⟩
  · intro v hv
    simp only [VV, mem_insert, mem_image] at hv
    rcases hv with rfl | rfl | ⟨i, _, rfl⟩ <;> simp [e3, e4, pt]
  · intro v
    constructor
    · intro hv
      refine ⟨mem_insert_of_mem hv, ?_⟩
      simp only [QQ, mem_insert, mem_image] at hv
      rcases hv with rfl | ⟨i, _, rfl⟩ <;> simp [e3, pt]
    · rintro ⟨hv, h0⟩
      rcases mem_insert.mp hv with rfl | hv
      · simp [e4] at h0
      · exact hv
  · have e : vectorSpan ℝ (QQ k : Set P4) = LinearMap.ker (pr 3) := by
      have m : ∀ i < k, pt i ∈ (QQ k : Set P4) := fun i hi => by simp [QQ]; exact Or.inr ⟨i, hi, rfl⟩
      have m3 : e3 ∈ (QQ k : Set P4) := by simp [QQ]
      have z := m 0 (by omega)
      apply le_antisymm
      · rw [vectorSpan_eq_span_vsub_set_right ℝ z, Submodule.span_le]
        rintro _ ⟨q, hq, rfl⟩
        have hq' : q = e3 ∨ ∃ i < k, pt i = q := by simpa [QQ] using hq
        rcases hq' with rfl | ⟨i, _, rfl⟩ <;> simp [e3, pt]
      · intro x hx
        have h3 : x 3 = 0 := hx
        have s : ∀ q ∈ (QQ k : Set P4), q - pt 0 ∈ vectorSpan ℝ (QQ k : Set P4) := fun q hq => vsub_mem_vectorSpan ℝ hq z
        have : x = (2 * x 0 - x 1) • (pt 1 - pt 0) + ((x 1 - x 0) / 2) • (pt 2 - pt 0) + x 2 • (e3 - pt 0) := by
          ext i; fin_cases i <;> simp [pt, e3, h3] <;> ring
        rw [this]
        exact add_mem (add_mem (Submodule.smul_mem _ _ (s _ (m 1 (by omega)))) (Submodule.smul_mem _ _ (s _ (m 2 (by omega)))))
          (Submodule.smul_mem _ _ (s _ m3))
    have h := LinearMap.finrank_range_add_finrank_ker (pr 3)
    rw [LinearMap.range_eq_top.mpr (LinearMap.proj_surjective 3), finrank_top] at h
    change finrank ℝ ℝ + finrank ℝ (LinearMap.ker (pr 3)) = finrank ℝ P4 at h
    have h' : finrank ℝ P4 = 4 := by simp
    rw [finrank_self, h'] at h
    rw [e]; exact Nat.add_left_cancel (n := 1) (h.trans rfl)

/-- For every n ≥ 6 the hypotheses of `EricksonSets` hold for some P with exactly n corners, and the counted set is not empty. -/
theorem not_vacuous (n : ℕ) (hn : 6 ≤ n) : ∃ P : Set P4, (∃ S : Finset P4, P = convexHull ℝ (S : Set P4)) ∧ (interior P).Nonempty ∧
    (P.extremePoints ℝ).ncard = n ∧ {F ∈ Facets P | ¬ IsSimplex F}.Nonempty ∧ 0 < {F ∈ Facets P | ¬ IsSimplex F}.ncard := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hV := VV_poly (k := k) (by omega)
  have ne := conv_nonSimplex hV (QQ_ns (by omega))
  have e := ext_eq hV
  refine ⟨convexHull ℝ (VV k : Set P4), ⟨_, rfl⟩, interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hV.full, ?_, ⟨_, ne⟩, ?_⟩
  · rw [e, Set.ncard_coe_finset, card_VV]
  · refine (Set.ncard_pos ?_).mpr ⟨_, ne⟩
    obtain ⟨n0, h⟩ := erickson_sets 1 one_pos
    -- finiteness for every n: F is the hull of a subset of the corners
    refine ((VV k).powerset.finite_toSet.image fun Q : Finset P4 => convexHull ℝ (Q : Set P4)).subset ?_
    rintro F ⟨⟨hF, _⟩, _⟩
    have hs : F.extremePoints ℝ ⊆ VV k := by
      rw [hF.isExtreme.extremePoints_eq, e]; exact Set.inter_subset_right
    have hc := (VV k).finite_toSet.isCompact_convexHull ℝ
    refine ⟨((VV k).finite_toSet.subset hs).toFinset, ?_, ?_⟩
    · simpa using hs
    · simp only [Set.Finite.coe_toFinset]
      exact hullE (hF.isCompact hc) (hF.convex (convex_convexHull ℝ _)) ((VV k).finite_toSet.subset hs)

/-- the statements mean what they say (definitions unfolded by hand; nothing hidden by notation) -/
example : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ P : Set (Fin 4 → ℝ), (∃ S : Finset (Fin 4 → ℝ), P = convexHull ℝ (↑S : Set (Fin 4 → ℝ))) →
    (interior P).Nonempty → n0 ≤ (P.extremePoints ℝ).ncard →
    {F | ((F.Nonempty → ∃ l : StrongDual ℝ (Fin 4 → ℝ), F = {x ∈ P | ∀ y ∈ P, l y ≤ l x}) ∧ finrank ℝ (vectorSpan ℝ F) = 3) ∧
      ¬ ∃ T : Finset (Fin 4 → ℝ), AffineIndependent ℝ ((↑) : T → (Fin 4 → ℝ)) ∧ F = convexHull ℝ (T : Set (Fin 4 → ℝ))}.Finite :=
  fun ε h => let ⟨n0, a⟩ := erickson_sets ε h; ⟨n0, fun P h1 h2 h3 => (a P h1 h2 h3).1⟩

#print axioms erickson
#print axioms erickson_sets
#print axioms erickson_explicit
#print axioms edges_not_four
#print axioms not_vacuous
#print axioms conv_nonSimplex
#check @erickson
#check @erickson_sets
#check @edges_not_four
#check @erickson_explicit
#check @lowstar
#print Shapes.LOWstar
#print Shapes.L
#print Shapes.famSizes
#print Shapes.Config
#print Shapes.IsFace
#print Shapes.LinFam

/-- configurations of every size n ≥ 6 exist, so `edges_not_four` is not empty either -/
theorem config_exists (n : ℕ) (hn : 6 ≤ n) : ∃ X : Finset V5, Config X ∧ X.card = n := by
  classical
  have hP := pol_up (VV_poly (k := n - 2) (by omega))
  obtain ⟨r, hr⟩ := Set.countable_iff_exists_injOn.mp ((VV (n-2)).image up).finite_toSet.countable
  obtain ⟨φ, h1, h2, _⟩ := pull hP r hr
  exact ⟨_, h2, by rw [card_image_of_injOn h1, card_image_of_injective _ up_inj, card_VV]; omega⟩
#print axioms config_exists

/-- the empty set and P itself are not in Facets P -/
example (P : Set P4) : ∅ ∉ Facets P := fun h => by have := h.2; rw [vectorSpan_empty, finrank_bot] at this; omega
example (P : Set P4) (h : (interior P).Nonempty) : P ∉ Facets P := fun hP => by
  have h1 := hP.2
  have h2 : affineSpan ℝ P = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← isOpen_interior.affineSpan_eq_top h]; exact affineSpan_mono ℝ interior_subset
  rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ P4 P4 h2, finrank_top] at h1
  simp at h1

end B642
