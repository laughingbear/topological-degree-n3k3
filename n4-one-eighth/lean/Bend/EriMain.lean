import Bend.EriFin
/-! # Erickson's question: from 4-polytopes to cones, and the final theorems -/
open Finset Module
namespace Shapes.Eri
abbrev P4 := Fin 4 → ℝ

/-- `p ↦ (1, p)` -/
def up (p : P4) : V5 := Fin.cons 1 p
/-- `p ↦ (0, p)` -/
def up0 : P4 →ₗ[ℝ] V5 where
  toFun p := Fin.cons 0 p
  map_add' p q := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c p := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
/-- the last four coordinates -/
def dn : V5 →ₗ[ℝ] P4 where
  toFun z := Fin.tail z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma up_zero (p : P4) : up p 0 = 1 := rfl
lemma dn_up (p : P4) : dn (up p) = p := funext fun _ => rfl
lemma up_inj : Function.Injective up := fun p q h => by rw [← dn_up p, h, dn_up]
lemma up_sub (p q : P4) : up p - up q = up0 (p - q) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up, up0]

/-- the affine function `φ − c` as a linear form -/
noncomputable def lf (φ : P4 →ₗ[ℝ] ℝ) (c : ℝ) : Fm := φ ∘ₗ dn - c • LinearMap.proj 0
lemma lf_up (φ : P4 →ₗ[ℝ] ℝ) (c : ℝ) (p : P4) : lf φ c (up p) = φ p - c := by
  simp [lf, dn_up, up_zero]

open Classical in
lemma span_up {S : Set P4} {p : P4} (hp : p ∈ S) :
    Submodule.span ℝ (up '' S) = Submodule.span ℝ {up p} ⊔ (vectorSpan ℝ S).map up0 := by
  have hv : (vectorSpan ℝ S).map up0 = Submodule.span ℝ ((fun q => up q - up p) '' S) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.map_span, Set.image_image]
    congr 1
    exact Set.image_congr fun q _ => (up_sub q p).symm
  rw [hv]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, hq, rfl⟩
    have h1 : up q = up p + (up q - up p) := by abel
    rw [h1]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.subset_span ⟨q, hq, rfl⟩)
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ rfl; exact Submodule.subset_span ⟨p, hp, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨q, hq, rfl⟩) (Submodule.subset_span ⟨p, hp, rfl⟩)

lemma finrank_up {S : Set P4} {p : P4} (hp : p ∈ S) :
    finrank ℝ (Submodule.span ℝ (up '' S)) = finrank ℝ (vectorSpan ℝ S) + 1 := by
  have hinj : Function.Injective up0 := fun a b h => by
    ext j; simpa [up0] using congrFun h j.succ
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {up p}) ((vectorSpan ℝ S).map up0)
  have h2 : Submodule.span ℝ {up p} ⊓ (vectorSpan ℝ S).map up0 = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨h, h'⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨q, _, hq⟩ := h'
    have h0 := congrFun hq 0
    simp only [up0, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Pi.smul_apply, up_zero, smul_eq_mul, mul_one] at h0
    rw [← h0, zero_smul]; exact Submodule.zero_mem _
  have hne : up p ≠ 0 := fun h => by have := congrFun h 0; simp [up_zero] at this
  rw [h2, finrank_bot, add_zero, finrank_span_singleton hne, ← (Submodule.equivMapOfInjective up0 hinj _).finrank_eq] at h1
  rw [span_up hp, h1, add_comm]

/-- a convex 4-polytope gives a cone in `R⁵` -/
lemma pol_up {V : Finset P4} (hV : IsPolytope4 V) : Pol (V.image up) := by
  classical
  refine ⟨⟨LinearMap.proj 0, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    simp [up_zero]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have h1 := convexIndependent_set_iff_notMem_convexHull_sdiff.mp hV.corners p hp
    have hf : ((V : Set P4) \ {p}).Finite := V.finite_toSet.subset Set.diff_subset
    obtain ⟨f, u, h2, h3⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) (hf.isClosed_convexHull ℝ) h1
    refine ⟨lf f.toLinearMap (f p), by simp [lf_up], fun z hz hne => ?_⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    have := h3 q (subset_convexHull ℝ _ ⟨hq, fun h => hne (by rw [Set.mem_singleton_iff.mp h])⟩)
    rw [lf_up]
    show 0 < f q - f p
    linarith
  · have hne : (V : Set P4).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      have := hV.full
      rw [h, AffineSubspace.span_empty] at this
      exact bot_ne_top this
    obtain ⟨p, hp⟩ := hne
    have h1 := finrank_up hp
    rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ P4 P4 hV.full, finrank_top] at h1
    rw [coe_image]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [h1]; simp

lemma fac_up {V Q : Finset P4} (h : IsFacet4 V Q) : Fac (V.image up) (Q.image up) := by
  classical
  obtain ⟨φ, c, h1, h2, h3⟩ := h
  have hne : (Q : Set P4).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, vectorSpan_empty, finrank_bot] at h3; omega
  obtain ⟨p, hp⟩ := hne
  refine ⟨lf φ c, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    rw [lf_up]; linarith [h1 p hp]
  · intro x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨a, b⟩ := (h2 p).mp hp
      exact ⟨mem_image_of_mem _ a, by rw [lf_up, b, sub_self]⟩
    · rintro ⟨hx, h0⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      rw [lf_up] at h0
      exact mem_image_of_mem _ ((h2 p).mpr ⟨hp, by linarith⟩)
  · rw [coe_image, finrank_up hp, h3]

lemma nonSimplex_finite (V : Finset P4) : (nonSimplex V).Finite := by
  refine (V.powerset.finite_toSet).subset ?_
  rintro Q ⟨⟨φ, c, _, h, _⟩, _⟩
  exact mem_coe.mpr (mem_powerset.mpr fun v hv => ((h v).mp hv).1)

/-- **THEOREM (Erickson's conjecture, 1999, dimension 4).** -/
theorem erickson : EricksonStatement := by
  classical
  intro ε hε
  obtain ⟨n0, h⟩ := cone_bound hε
  refine ⟨n0, fun V hV hn => ⟨nonSimplex_finite V, ?_⟩⟩
  have hc : (V.image up).card = V.card := card_image_of_injective _ up_inj
  have h1 := h _ (pol_up hV) (by rw [hc]; exact hn)
  rw [hc] at h1
  refine le_trans ?_ h1
  have := Set.ncard_le_ncard_of_injOn (s := nonSimplex V) (t := (((Fs (V.image up)).filter fun Q => 4 < Q.card : Finset (Finset V5)) : Set (Finset V5)))
    (fun Q => Q.image up) (fun Q hQ => ?_) (fun a _ b _ e => image_injective up_inj e) (finite_toSet _)
  · rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  · refine mem_coe.mpr (mem_filter.mpr ⟨mem_Fs.mpr (fac_up hQ.1), ?_⟩)
    rw [card_image_of_injective _ up_inj]; exact hQ.2

/-- for a facet, "more than four corners" is the same as "the corners are not affinely independent" -/
lemma facet_simplex {V Q : Finset P4} (h : IsFacet4 V Q) : 4 < Q.card ↔ ¬ AffineIndependent ℝ ((↑) : Q → P4) := by
  classical
  have h4 : 4 ≤ Q.card := by
    have := (fac_up h).four
    rwa [card_image_of_injective _ up_inj] at this
  obtain ⟨_, _, _, _, h3⟩ := h
  have := affineIndependent_iff_finrank_vectorSpan_eq ℝ ((↑) : Q → P4) (n := Q.card - 1) (by rw [Fintype.card_coe]; omega)
  rw [this, show Set.range ((↑) : Q → P4) = (Q : Set P4) by simp, h3]
  omega

/-- **THEOREM, for polytopes as sets of points.** -/
theorem erickson_sets : EricksonSets := by
  classical
  intro ε hε
  obtain ⟨n0, h⟩ := erickson ε hε
  refine ⟨n0, ?_⟩
  rintro P ⟨S, hS⟩ hi hn
  have hcomp : IsCompact P := hS ▸ S.finite_toSet.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := hS ▸ convex_convexHull ℝ _
  have hfin : (P.extremePoints ℝ).Finite := S.finite_toSet.subset (hS ▸ extremePoints_convexHull_subset)
  obtain ⟨V, hV⟩ : ∃ V : Finset P4, (V : Set P4) = P.extremePoints ℝ := ⟨hfin.toFinset, hfin.coe_toFinset⟩
  have hull : ∀ {F : Set P4}, IsCompact F → Convex ℝ F → (F.extremePoints ℝ).Finite → convexHull ℝ (F.extremePoints ℝ) = F := fun h1 h2 h3 => by
    have := closure_convexHull_extremePoints h1 h2
    rwa [(h3.isClosed_convexHull ℝ).closure_eq] at this
  have hPV : P = convexHull ℝ (V : Set P4) := by rw [hV, hull hcomp hconv hfin]
  have hc : V.card = (P.extremePoints ℝ).ncard := by rw [← hV, Set.ncard_coe_finset]
  have hpol : IsPolytope4 V := by
    refine ⟨?_, ?_⟩
    · have h1 := hconv.convexIndependent_extremePoints
      rw [convexIndependent_set_iff_notMem_convexHull_sdiff] at h1
      rw [← hV] at h1
      exact convexIndependent_set_iff_notMem_convexHull_sdiff.mpr h1
    · rw [hPV] at hi
      exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hi
  obtain ⟨f1, f2⟩ := h V hpol (by rw [hc]; exact hn)
  rw [hc] at f2
  let g : Set P4 → Finset P4 := fun F => V.filter (· ∈ F)
  have hg : ∀ F ∈ Facets P, IsFacet4 V (g F) ∧ F = convexHull ℝ ((g F : Finset P4) : Set P4) := by
    rintro F ⟨hF, h3⟩
    have hne : F.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      rw [vectorSpan_empty, finrank_bot] at h3; omega
    have hext : ((g F : Finset P4) : Set P4) = F.extremePoints ℝ := by
      rw [hF.isExtreme.extremePoints_eq, ← hV]
      ext x; simp [g, and_comm]
    have hFh : F = convexHull ℝ ((g F : Finset P4) : Set P4) := by
      rw [hext]
      exact (hull (hF.isCompact hcomp) (hF.convex hconv) (hext ▸ finite_toSet _)).symm
    refine ⟨?_, hFh⟩
    obtain ⟨l, hl⟩ := hF hne
    obtain ⟨x0, hx0⟩ := hne
    have hx0' := hx0
    rw [hl] at hx0'
    have hVP : ∀ v ∈ V, v ∈ P := fun v hv => extremePoints_subset (𝕜 := ℝ) (hV ▸ mem_coe.mpr hv)
    refine ⟨-l.toLinearMap, -(l x0), fun v hv => ?_, fun v => ?_, ?_⟩
    · show -(l x0) ≤ -(l v)
      exact neg_le_neg (hx0'.2 v (hVP v hv))
    · show v ∈ g F ↔ v ∈ V ∧ -(l v) = -(l x0)
      simp only [g, mem_filter]
      refine and_congr_right fun hv => ?_
      constructor
      · intro h
        rw [hl] at h
        rw [le_antisymm (hx0'.2 v (hVP v hv)) (h.2 x0 hx0'.1)]
      · intro h
        rw [hl]
        exact ⟨hVP v hv, fun y hy => by have := hx0'.2 y hy; have := neg_injective h; linarith⟩
    · have : vectorSpan ℝ F = vectorSpan ℝ ((g F : Finset P4) : Set P4) := by
        conv_lhs => rw [hFh]
        rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      rw [← this, h3]
  have hmap : ∀ F ∈ {F ∈ Facets P | ¬ IsSimplex F}, g F ∈ nonSimplex V := by
    rintro F ⟨hF, hs⟩
    obtain ⟨a, b⟩ := hg F hF
    exact ⟨a, (facet_simplex a).mpr fun hai => hs ⟨g F, hai, b⟩⟩
  have hinj : Set.InjOn g {F ∈ Facets P | ¬ IsSimplex F} := fun F hF F' hF' e => by
    rw [(hg F hF.1).2, (hg F' hF'.1).2, e]
  refine ⟨Set.Finite.of_injOn hmap hinj f1, le_trans ?_ f2⟩
  exact_mod_cast Set.ncard_le_ncard_of_injOn g hmap hinj f1
end Shapes.Eri
