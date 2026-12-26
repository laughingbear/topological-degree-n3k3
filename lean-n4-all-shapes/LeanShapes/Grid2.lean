import LeanShapes.Grid

/-!
# L12, second part: counting tetrahedra by their edges of degree different from 4, rectangles, averaging
-/
open Finset TwoPolygons

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α}

/-! ## Counts for one tetrahedron -/

/-- which edges of the ordered tetrahedron `v` do not have degree 4 -/
def wv (K : Surface α) (v : Fin 4 → α) : Fin 4 → Fin 4 → Bool := fun i j =>
  if i = j then false else decide (K.deg {v i, v j} ≠ 4)

lemma wv_comm (v : Fin 4 → α) (i j : Fin 4) : wv K v i j = wv K v j i := by
  unfold wv
  by_cases h : i = j
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), pair_comm]

lemma wv_eq_st (v : Fin 4 → α) : wv K v = st (wv K v 0 1) (wv K v 0 2) (wv K v 0 3) (wv K v 1 2) (wv K v 1 3)
    (wv K v 2 3) := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact wv_comm v _ _

lemma wv_ne {v : Fin 4 → α} {i j : Fin 4} (h : i ≠ j) : wv K v i j = false ↔ K.deg {v i, v j} = 4 := by
  unfold wv; rw [ite_eq_right h]; simp

lemma good_iff (v : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) : K.Good (v ∘ σ) ↔ gd (wv K v) σ = true := by
  have e1 := wv_ne (K := K) (v := v) (σ.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
  have e2 := wv_ne (K := K) (v := v) (σ.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
  have e3 := wv_ne (K := K) (v := v) (σ.injective.ne (show (1 : Fin 4) ≠ 2 by decide))
  have e4 := wv_ne (K := K) (v := v) (σ.injective.ne (show (1 : Fin 4) ≠ 3 by decide))
  unfold Good gd
  simp only [Function.comp_apply]
  rw [← e1, ← e2, ← e3, ← e4]
  generalize wv K v (σ 0) (σ 2) = a
  generalize wv K v (σ 0) (σ 3) = b
  generalize wv K v (σ 1) (σ 2) = c
  generalize wv K v (σ 1) (σ 3) = d
  revert a b c d; decide

/-- a flag that is not good, but one of its two backward neighbours is -/
def Step (K : Surface α) (f : Fin 4 → α) : Prop := ¬ K.Good f ∧ (K.Good (K.H' f) ∨ K.Good (K.U' f))

lemma step_nw (v : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (h : K.Step (v ∘ σ)) : nw (wv K v) σ = true := by
  have e1 := wv_ne (K := K) (v := v) (σ.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
  have e2 := wv_ne (K := K) (v := v) (σ.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
  have e3 := wv_ne (K := K) (v := v) (σ.injective.ne (show (1 : Fin 4) ≠ 2 by decide))
  obtain ⟨h1, h2⟩ := h
  rw [good_iff, Bool.not_eq_true] at h1
  unfold nw
  rw [h1]
  rcases h2 with ⟨_, _, h2, h3⟩ | ⟨_, h2, _, h3⟩
  · have h2 := e1.mpr h2
    have h3 := e2.mpr h3
    rw [h2, h3]; simp
  · have h2 := e1.mpr h2
    have h3 := e3.mpr h3
    rw [h2, h3]; simp

open Classical in
lemma fiber_card {t : Finset α} (ht : t ∈ K.facets) {v : Fin 4 → α} (hv : Function.Injective v) (h : cs v = t)
    (P : (Fin 4 → α) → Prop) : ((K.flags.filter P).filter fun f => cs f = t).card
      = (univ.filter fun σ : Equiv.Perm (Fin 4) => P (v ∘ σ)).card := by
  rw [filter_filter, filter_congr (fun f _ => and_comm), ← filter_filter, flags_fiber ht hv h, filter_image,
    card_image_of_injective _ (comp_inj hv)]

/-- The edges of degree different from 4 of one tetrahedron. -/
lemma non4_in {t : Finset α} (ht : t ∈ K.facets) {v : Fin 4 → α} (hv : Function.Injective v) (h : cs v = t) :
    (K.non4.filter fun e => e ⊆ t).card = nB (wv K v) := by
  have h1 : K.non4.filter (fun e => e ⊆ t) = (t.powersetCard 2).filter fun e => K.deg e ≠ 4 := by
    ext e
    simp only [non4, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, edges_card h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨mem_edges.mpr ⟨t, ht, h1, h2⟩, h3⟩, h1⟩
  have h2 : t = univ.map ⟨v, hv⟩ := by
    rw [← h, map_eq_image, cs, cs_eq_image]; rfl
  have h3 : (univ : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have e : ∀ i j : Fin 4, i ≠ j → (wv K v i j).toNat = if K.deg (({i, j} : Finset (Fin 4)).map ⟨v, hv⟩) ≠ 4 then 1 else 0 := by
    intro i j hij
    unfold wv
    rw [ite_eq_right hij, map_insert, map_singleton]
    by_cases hd : K.deg {v i, v j} = 4 <;> simp [hd]
  rw [h1, h2, powersetCard_map, h3, filter_map, card_map, card_filter]
  simp only [Function.comp_apply]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  unfold nB
  rw [e 0 1 (by decide), e 0 2 (by decide), e 0 3 (by decide), e 1 2 (by decide), e 1 3 (by decide), e 2 3 (by decide)]
  simp only [add_assoc]; rfl

section counts
open Classical in
/-- number of good flags of a tetrahedron -/
noncomputable def gt (K : Surface α) (t : Finset α) : ℕ := ((K.flags.filter K.Good).filter fun f => cs f = t).card
open Classical in
/-- number of flags of a tetrahedron that are one step away from a good flag -/
noncomputable def nt (K : Surface α) (t : Finset α) : ℕ := ((K.flags.filter K.Step).filter fun f => cs f = t).card
/-- number of edges of a tetrahedron that do not have degree 4 -/
def bt (K : Surface α) (t : Finset α) : ℕ := (K.non4.filter fun e => e ⊆ t).card
open Classical in
/-- triangles with two edges not of degree 4 -/
noncomputable def two4 (K : Surface α) : Finset (Finset α) := K.tris.filter fun s =>
  ∃ v a b, s = {v, a, b} ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ {v, a} ∈ K.non4 ∧ {v, b} ∈ K.non4
end counts

lemma facet_counts {t : Finset α} (ht : t ∈ K.facets) :
    gt K t ≤ 8 + 16 * (if bt K t = 0 then 1 else 0) ∧ 8 ≤ gt K t + 8 * (if gt K t = 0 then 1 else 0) ∧
    nt K t ≤ 24 * (if gt K t = 0 then 1 else 0) + 16 * (if bt K t = 1 then 1 else 0) ∧
    2 * (if bt K t = 0 then 1 else 0) + (if bt K t = 1 then 1 else 0) + bt K t ≤ 2 + 4 * (if gt K t = 0 then 1 else 0) ∧
    (gt K t = 0 → ∃ s ∈ two4 K, s ⊆ t) := by
  classical
  obtain ⟨v, hv, hvt⟩ := exists_enum ht
  change cs v = t at hvt
  have a1 : gt K t = nG (wv K v) := by
    unfold gt nG
    rw [fiber_card ht hv hvt]
    exact congrArg card (filter_congr fun σ _ => good_iff v σ)
  have a2 : nt K t ≤ nN (wv K v) := by
    unfold nt nN
    rw [fiber_card ht hv hvt]
    exact card_le_card fun σ hσ => by
      rw [mem_filter] at hσ ⊢; exact ⟨hσ.1, step_nw v σ hσ.2⟩
  have a3 : bt K t = nB (wv K v) := non4_in ht hv hvt
  have T := table (wv K v 0 1) (wv K v 0 2) (wv K v 0 3) (wv K v 1 2) (wv K v 1 3) (wv K v 2 3)
  rw [← wv_eq_st] at T
  obtain ⟨t1, t2, t3, t4, t5⟩ := T
  simp only [isBad] at t2 t3 t4 t5
  rw [a1, a3]
  refine ⟨t1, t2, a2.trans t3, t4, fun h0 => ?_⟩
  have hadj := t5 (by rw [h0]; rfl)
  -- a corner with two edges of degree not 4
  have key : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → wv K v i j = true → wv K v i k = true → ∃ s ∈ two4 K, s ⊆ t := by
    intro i j k h1 h2 h3 h4 h5
    have mem : ∀ l, v l ∈ t := fun l => by rw [← hvt, cs, cs_eq_image]; exact mem_image_of_mem _ (mem_univ _)
    have hsub : ({v i, v j, v k} : Finset α) ⊆ t := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact mem _
    have e : ∀ {a b : Fin 4}, a ≠ b → wv K v a b = true → ({v a, v b} : Finset α) ∈ K.non4 := by
      intro a b hab hw
      refine mem_filter.mpr ⟨mem_edges.mpr ⟨t, ht, ?_, card_pair (hv.ne hab)⟩, fun hd => ?_⟩
      · intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> exact mem _
      · rw [(wv_ne hab).mpr hd] at hw; exact Bool.noConfusion hw
    refine ⟨{v i, v j, v k}, mem_filter.mpr ⟨mem_tris.mpr ⟨t, ht, hsub, card_eq_three.mpr
      ⟨_, _, _, hv.ne h1, hv.ne h2, hv.ne h3, rfl⟩⟩, v i, v j, v k, rfl, hv.ne h1, hv.ne h2, hv.ne h3, e h1 h4, e h2 h5⟩, hsub⟩
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true] at hadj
  rcases hadj with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact key 0 1 2 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 0 1 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 0 2 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 1 0 2 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 1 0 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 1 2 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 2 0 1 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 2 0 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 2 1 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 3 0 1 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 3 0 2 (by decide) (by decide) (by decide) h.1 h.2
  · exact key 3 1 2 (by decide) (by decide) (by decide) h.1 h.2

/-! ## The counts, summed over all tetrahedra -/

/-- number of bad tetrahedra (no good flag) -/
noncomputable def cBad (K : Surface α) : ℕ := (K.facets.filter fun t => gt K t = 0).card
/-- number of tetrahedra with no edge, or exactly one edge, of degree different from 4 -/
def c0 (K : Surface α) : ℕ := (K.facets.filter fun t => bt K t = 0).card
def c1 (K : Surface α) : ℕ := (K.facets.filter fun t => bt K t = 1).card

/-- (i) `c ≤ 12 beta` -/
lemma cBad_le (hP : K.PlanarLinks) : cBad K ≤ 12 * K.non4.card := by
  classical
  have h1 : (K.facets.filter fun t => gt K t = 0) ⊆ (two4 K).biUnion fun s => K.facets.filter fun t => s ⊆ t := by
    intro t ht
    obtain ⟨ht, h0⟩ := mem_filter.mp ht
    obtain ⟨s, hs, hst⟩ := (facet_counts ht).2.2.2.2 h0
    exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨ht, hst⟩⟩
  have h2 : (two4 K).card ≤ 6 * K.non4.card := card_two_in_le hP (filter_subset _ _)
  calc cBad K ≤ _ := card_le_card h1
    _ ≤ ∑ s ∈ two4 K, (K.facets.filter fun t => s ⊆ t).card := card_biUnion_le
    _ = ∑ s ∈ two4 K, 2 := sum_congr rfl fun s hs => two' (mem_filter.mp hs).1
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; omega

lemma sum_bt : ∑ t ∈ K.facets, bt K t + 4 * K.edges.card = 6 * K.facets.card + 4 * K.non4.card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.non4) (t := K.facets) (fun e t => e ⊆ t)
  have h1 : ∑ t ∈ K.facets, bt K t = ∑ e ∈ K.non4, K.deg e := h.symm
  have h2 := sum_filter_add_sum_filter_not K.edges (fun e => K.deg e ≠ 4) K.deg
  have h3 := card_filter_add_card_filter_not (s := K.edges) (fun e => K.deg e ≠ 4)
  have h4 : ∑ e ∈ K.edges.filter (fun e => ¬ K.deg e ≠ 4), K.deg e
      = 4 * (K.edges.filter fun e => ¬ K.deg e ≠ 4).card := by
    rw [sum_congr rfl fun e he => not_not.mp (mem_filter.mp he).2, sum_const, smul_eq_mul, mul_comm]
  rw [sum_deg, h4] at h2
  change ∑ e ∈ K.non4, K.deg e + _ = _ at h2
  change K.non4.card + _ = _ at h3
  omega

/-- (ii) `2 c0 + c1 ≤ 4V + 44 beta`; the only input besides (i) is `E ≤ F + V`. -/
lemma c01_le (hP : K.PlanarLinks) (hE : K.edges.card ≤ K.facets.card + K.verts.card) :
    2 * c0 K + c1 K ≤ 4 * K.verts.card + 44 * K.non4.card := by
  have h1 := sum_le_sum fun t ht => (facet_counts (K := K) (t := t) ht).2.2.2.1
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul] at h1
  change 2 * c0 K + c1 K + _ ≤ _ + 4 * cBad K at h1
  have h2 := cBad_le hP
  have h3 := sum_bt (K := K)
  omega

open Classical in
lemma sum_fiber (P : (Fin 4 → α) → Prop) (φ : (Fin 4 → α) → ℤ) :
    ∑ f ∈ K.flags.filter P, φ f = ∑ t ∈ K.facets, ∑ f ∈ (K.flags.filter P).filter (fun f => cs f = t), φ f :=
  (sum_fiberwise_of_maps_to (fun f hf => mem_flags.mp (mem_filter.mp hf).1) φ).symm

open Classical in
lemma card_good : ((K.flags.filter K.Good).card : ℤ) ≤ 8 * K.facets.card + 16 * c0 K := by
  have h := sum_fiber (K := K) K.Good fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  have h1 := sum_le_sum fun t ht => (facet_counts (K := K) (t := t) ht).1
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul] at h1
  change _ ≤ _ + 16 * c0 K at h1
  have h2 : ((∑ t ∈ K.facets, gt K t : ℕ) : ℤ) ≤ _ := Int.ofNat_le.mpr h1
  push_cast at h2
  unfold gt at h2
  linarith

open Classical in
lemma card_step : (K.flags.filter K.Step).card ≤ 24 * cBad K + 16 * c1 K := by
  have h := sum_fiber (K := K) K.Step fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have h1 := sum_le_sum fun t ht => (facet_counts (K := K) (t := t) ht).2.2.1
  simp only [sum_add_distrib, ← mul_sum, ← card_filter] at h1
  have h2 : (K.flags.filter K.Step).card = ∑ t ∈ K.facets, nt K t := by
    unfold nt; exact_mod_cast h
  rw [h2]; exact h1

open Classical in
/-- (2) of P648: the sum over the good flags against 8 times the degree. -/
lemma sum_good_vs_degree (o : Orient K) (C : α → V4) (z : V4) :
    |8 * degree o C z - ∑ f ∈ K.flags.filter K.Good, Q o C z f| ≤ 8 * cBad K + 16 * c0 K := by
  have h1 : ∀ t ∈ K.facets, ∑ f ∈ (K.flags.filter K.Good).filter (fun f => cs f = t), Q o C z f
      = gt K t * Qset o C z t := by
    intro t ht
    rw [sum_congr rfl (fun f hf => ?_ : ∀ f ∈ _, Q o C z f = Qset o C z t), sum_const, nsmul_eq_mul]
    · rfl
    · obtain ⟨hf, e⟩ := mem_filter.mp hf
      rw [← e, Qset_eq (mem_flags.mp (mem_filter.mp hf).1).inj]
  rw [sum_fiber, sum_congr rfl h1, degree, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ t ∈ K.facets, |8 * Qset o C z t - gt K t * Qset o C z t|
      ≤ ((8 * (if gt K t = 0 then 1 else 0) + 16 * (if bt K t = 0 then 1 else 0) : ℕ) : ℤ) := by
    intro t ht
    obtain ⟨a1, a2, _⟩ := facet_counts ht
    have a3 := abs_Qset_le (o := o) (C := C) (z := z) ht
    rw [← sub_mul, abs_mul]
    have a4 : |(8 : ℤ) - gt K t| ≤ ((8 * (if gt K t = 0 then 1 else 0) + 16 * (if bt K t = 0 then 1 else 0) : ℕ) : ℤ) := by
      rw [abs_le]; constructor <;> omega
    calc _ ≤ |(8 : ℤ) - gt K t| * 1 := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact a4
  refine (sum_le_sum h2).trans ?_
  rw [← Nat.cast_sum]
  simp only [sum_add_distrib, ← mul_sum, ← card_filter]
  change ((8 * cBad K + 16 * c0 K : ℕ) : ℤ) ≤ _
  push_cast; exact le_rfl

end Surface
end Shapes
