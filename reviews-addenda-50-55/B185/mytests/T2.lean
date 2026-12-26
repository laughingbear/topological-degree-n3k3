import LeanShapes.Lower
/-! Own tests of reader B185, part 2: the shape with 5 corners (a 4-dimensional simplex). -/
open Finset TwoPolygons
namespace Shapes

/-- the five unit vectors -/
def u (i : Fin 5) : V5 := Pi.single i 1
noncomputable def simp5 : Finset V5 := univ.image u
lemma u_inj : Function.Injective u := fun i j h => by
  by_contra hne
  have := congrFun h i
  simp [u, hne] at this
lemma simp5_card : simp5.card = 5 := by rw [simp5, card_image_of_injective _ u_inj]; simp
lemma u_li : LinearIndependent ℝ u := by
  have := (Pi.basisFun ℝ (Fin 5)).linearIndependent
  convert this using 1
  funext i; simp [u]
theorem simp5_config : Config simp5 := by
  constructor
  · intro S hS _
    have : LinearIndepOn ℝ id (Set.range u) := u_li.linearIndepOn_id
    refine this.mono fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hS hx)
    exact ⟨i, rfl⟩
  · refine ⟨∑ k, LinearMap.proj k, fun x hx => ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    simp [u]
lemma h55 : 5 ≤ simp5.card := simp5_card.ge

/-- every four of the five corners form a facet -/
lemma simp5_facet {t : Finset V5} : IsFacet simp5 t ↔ t ∈ simp5.powersetCard 4 := by
  classical
  rw [mem_powersetCard]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, ?_⟩⟩
  obtain ⟨y, hy⟩ := simp5_config.exists_form (S := simp5) subset_rfl simp5_card.le fun x => if x ∈ t then 0 else 1
  refine ⟨y, fun x hx => ?_, fun x hx hxt => ?_⟩
  · rw [hy x (h1 hx), ite_eq_left hx]
  · rw [hy x hx, ite_eq_right hxt]; exact one_pos

/-- TEST E. The simplex has 5 facets. -/
theorem simp5_facets : (surf simp5 simp5_config h55).facets.card = 5 := by
  have : (surf simp5 simp5_config h55).facets = simp5.powersetCard 4 := by
    ext t; rw [mem_facets, simp5_facet]
  rw [this, card_powersetCard, simp5_card]; rfl

/-- the map "look from the centre": u_i ↦ unit vector for i < 4, u_4 ↦ (-1,-1,-1,-1) -/
def look (x : V5) : V4 := ![x 0 - x 4, x 1 - x 4, x 2 - x 4, x 3 - x 4]
def z0 : V4 := ![1, 2, 3, 4]

set_option maxHeartbeats 4000000 in
lemma look_general : General simp5 look z0 := by
  intro a b c d h
  have hm : ∀ x ∈ ({a, b, c, d} : Finset V5), ∃ i, u i = x := fun x hx => by
    obtain ⟨i, _, e⟩ := mem_image.mp (h.1 hx); exact ⟨i, e⟩
  obtain ⟨i, rfl⟩ := hm a (by simp)
  obtain ⟨j, rfl⟩ := hm b (by simp)
  obtain ⟨k, rfl⟩ := hm c (by simp)
  obtain ⟨l, rfl⟩ := hm d (by simp)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Surface.facet_ne (K := surf simp5 simp5_config h55) (mem_facets.mpr h)
  have n1 := fun e => n1 (congrArg u e); have n2 := fun e => n2 (congrArg u e); have n3 := fun e => n3 (congrArg u e)
  have n4 := fun e => n4 (congrArg u e); have n5 := fun e => n5 (congrArg u e); have n6 := fun e => n6 (congrArg u e)
  clear h hm
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl n1 | skip
  all_goals fin_cases k <;> first | exact absurd rfl n2 | exact absurd rfl n4 | skip
  all_goals fin_cases l <;> first | exact absurd rfl n3 | exact absurd rfl n5 | exact absurd rfl n6 | skip
  all_goals constructor <;> rw [D_eq] <;> simp [look, u, z0, Pi.single_apply] <;> norm_num

/-- the facet {u0,u1,u2,u3} counts +1 -/
lemma val_main : Surface.Qset (orient simp5 simp5_config h55) look z0 {u 0, u 1, u 2, u 3} = 1 := by
  have hv : Function.Injective ![u 0, u 1, u 2, u 3] := by
    have k : Function.Injective (u ∘ ![(0 : Fin 5), 1, 2, 3]) := u_inj.comp (by decide)
    have k2 : (u ∘ ![(0 : Fin 5), 1, 2, 3]) = ![u 0, u 1, u 2, u 3] := by funext i; fin_cases i <;> rfl
    rwa [k2] at k
  have h := Surface.Qset_eq (o := orient simp5 simp5_config h55) (C := look) (z := z0) hv
  have e : Surface.cs ![u 0, u 1, u 2, u 3] = {u 0, u 1, u 2, u 3} := rfl
  have q : ∀ (o : (surf simp5 simp5_config h55).Orient) (p q r s : V5), Surface.Q o look z0 ![p, q, r, s]
      = o.sgn p q r s * cov (look p) (look q) (look r) (look s) z0 := fun _ _ _ _ _ => rfl
  rw [e, q] at h
  rw [h]
  rw [orient_sgn]
  have w : ∑ x ∈ simp5, x = fun _ => 1 := by
    rw [simp5, sum_image fun a _ b _ e => u_inj e]
    funext k; simp [u, Pi.single_apply]
  have d5 : D5 ![u 0, u 1, u 2, u 3, ∑ x ∈ simp5, x] = 1 := by
    rw [w]
    have h1 : (Matrix.of ![u 0, u 1, u 2, u 3, fun _ => 1])
        = !![(1:ℝ),0,0,0,0; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 1,1,1,1,1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [u]
    have h2 : D5 ![u 0, u 1, u 2, u 3, fun _ => 1] = (Matrix.of ![u 0, u 1, u 2, u 3, fun _ => 1]).det := detRow_eq _
    rw [h2, h1, Matrix.det_of_lowerTriangular]
    · simp [Fin.prod_univ_succ]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have d4 : D (look (u 0)) (look (u 1)) (look (u 2)) (look (u 3)) = 1 := by
    rw [D_eq]; simp [look, u, Pi.single_apply]
  have cv : Covers (look (u 0)) (look (u 1)) (look (u 2)) (look (u 3)) z0 := by
    refine ⟨1, 2, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    funext k; fin_cases k <;> simp [look, u, z0, Pi.single_apply]
  rw [d5, cov, ite_eq_left cv, d4]; simp

/-- a facet that contains u4 does not cover z0 -/
lemma val_other {t : Finset V5} (ht : IsFacet simp5 t) (h4 : u 4 ∈ t) :
    Surface.Qset (orient simp5 simp5_config h55) look z0 t = 0 := by
  obtain ⟨v, hv, e⟩ := Surface.exists_enum (mem_facets (hX := simp5_config) (h5 := h55) |>.mpr ht)
  change Surface.cs v = t at e
  -- some corner u m, m < 4, is missing
  obtain ⟨m, hm4, hm⟩ : ∃ m : Fin 5, m ≠ 4 ∧ u m ∉ t := by
    by_contra! hh
    have : simp5 ⊆ t := fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      by_cases hi : i = 4
      · rw [hi]; exact h4
      · exact hh i hi
    have := card_le_card this
    rw [simp5_card, ht.2.1] at this; omega
  have hmem : ∀ i, v i ∈ t := fun i => by rw [← e, Surface.cs]; fin_cases i <;> simp
  -- all four images have m-th coordinate ≤ 0, while z0 has a positive one
  obtain ⟨p, hp, hz⟩ : ∃ p : Fin 4, (∀ x : V5, look x p = x m - x 4) ∧ 0 < z0 p := by
    fin_cases m
    · exact ⟨0, fun x => rfl, by simp [z0]⟩
    · exact ⟨1, fun x => rfl, by simp [z0]⟩
    · exact ⟨2, fun x => rfl, by simp [z0]⟩
    · exact ⟨3, fun x => rfl, by simp [z0]⟩
    · exact absurd rfl hm4
  have le : ∀ i, look (v i) p ≤ 0 := fun i => by
    obtain ⟨j, _, hj⟩ := mem_image.mp (ht.1 (hmem i))
    have : j ≠ m := fun h => hm (by rw [← h, hj]; exact hmem i)
    rw [hp, ← hj]
    have a1 : u j m = 0 := by simp [u, this]
    have a2 : 0 ≤ u j 4 := by
      by_cases h : j = 4
      · rw [h]; simp [u]
      · simp [u, h]
    rw [a1]; linarith
  have nc : ¬ Covers (look (v 0)) (look (v 1)) (look (v 2)) (look (v 3)) z0 := by
    rintro ⟨a, b, c, d, h1, h2, h3, h4, hh⟩
    have := congrFun hh p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have := mul_nonpos_of_nonneg_of_nonpos h1.le (le 0); have := mul_nonpos_of_nonneg_of_nonpos h2.le (le 1)
    have := mul_nonpos_of_nonneg_of_nonpos h3.le (le 2); have := mul_nonpos_of_nonneg_of_nonpos h4.le (le 3)
    linarith
  rw [← e, Surface.Qset_eq hv, Surface.Q, cov, ite_eq_right nc, mul_zero]

/-- TEST F. "Looking from the centre" has degree exactly 1, as a homeomorphism must. -/
theorem simp5_degree_one : shapeDegree simp5 simp5_config h55 look z0 = 1 := by
  have hf : IsFacet simp5 {u 0, u 1, u 2, u 3} := by
    rw [simp5_facet, mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
    · exact card_eq_four.mpr ⟨_, _, _, _, u_inj.ne (by decide), u_inj.ne (by decide), u_inj.ne (by decide),
        u_inj.ne (by decide), u_inj.ne (by decide), u_inj.ne (by decide), rfl⟩
  unfold shapeDegree Surface.degree
  rw [sum_eq_single_of_mem _ (mem_facets.mpr hf), val_main]
  intro t ht hne
  refine val_other (mem_facets.mp ht) ?_
  by_contra h4
  have hs : t ⊆ {u 0, u 1, u 2, u 3} := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ((mem_facets.mp ht).1 hx)
    fin_cases i
    · simp
    · simp
    · simp
    · simp
    · exact absurd hx h4
  exact hne (eq_of_subset_of_card_le hs (by rw [hf.2.1, (mem_facets.mp ht).2.1]))

/-- so 1 is among the sizes for n = 5 (all side conditions of `degSizes` can be met together) -/
theorem one_mem_degSizes : 1 ∈ degSizes 5 := by
  refine ⟨simp5, simp5_config, h55, look, z0, simp5_card, ?_, look_general, by rw [simp5_degree_one]; rfl⟩
  apply subset_antisymm verts_subset
  intro x hx
  obtain ⟨t, h1, h2, h3⟩ := exists_subsuperset_card_eq (s := {x}) (t := simp5) (by simpa using hx) (n := 4) (by simp) (by rw [simp5_card]; omega)
  exact Surface.mem_verts.mpr ⟨t, mem_facets.mpr (simp5_facet.mpr (mem_powersetCard.mpr ⟨h2, h3⟩)), h1 (by simp)⟩
end Shapes
#print axioms Shapes.simp5_facets
#print axioms Shapes.simp5_degree_one
#print axioms Shapes.one_mem_degSizes
