import LeanShapes.EdgeNumbers

/-!
# Two small shapes on which the definitions can be checked by hand
* the cyclic shape with 6 corners: all 15 pairs are edges, 9 tetrahedra, `M = 0`, `E3 = 6`, `E4 = 9`, `Odd = 6`;
* two tetrahedra-pyramids glued along a tetrahedron (6 corners, 14 edges, 8 tetrahedra): `M = 1`, `E3 = 8`, `E4 = 6`,
  `Odd = 8`.
-/
open Finset TwoPolygons Function

namespace Shapes

/-! ## From a list of tetrahedra to the numbers -/

section
variable {n : ℕ} {p : Fin n → V5} {X : Finset V5} {L : Finset (Finset (Fin n))}

/-- `L` is the complete list of the tetrahedra of the shape with the corners `p i` -/
def IsList (X : Finset V5) (p : Fin n → V5) (L : Finset (Finset (Fin n))) : Prop :=
  X = univ.image p ∧ ∀ t, IsFacet X t ↔ ∃ s ∈ L, t = s.image p

open Classical in
lemma edgeDeg_list (hp : Injective p) (h : IsList X p L) (hL : ∀ s ∈ L, s.card = 4) (e : Finset (Fin n)) :
    edgeDeg X (e.image p) = (L.filter fun s => e ⊆ s).card := by
  unfold edgeDeg
  symm
  refine card_bij (fun s _ => s.image p) ?_ (fun a _ b _ hab => image_injective hp hab) ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.mp hs
    have hf := (h.2 _).mpr ⟨s, h1, rfl⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hf.1, hf.2.1⟩, hf, image_subset_image h2⟩
  · intro t ht
    obtain ⟨_, h1, h2⟩ := mem_filter.mp ht
    obtain ⟨s, hs, rfl⟩ := (h.2 _).mp h1
    exact ⟨s, mem_filter.mpr ⟨hs, (image_subset_image_iff hp).mp h2⟩, rfl⟩

lemma edge_list (hp : Injective p) (h : IsList X p L) (e : Finset (Fin n)) :
    EdgeOf X (e.image p) ↔ e.card = 2 ∧ ∃ s ∈ L, e ⊆ s := by
  constructor
  · rintro ⟨t, ht, het, h2⟩
    obtain ⟨s, hs, rfl⟩ := (h.2 _).mp ht
    exact ⟨by rwa [card_image_of_injective _ hp] at h2, s, hs, (image_subset_image_iff hp).mp het⟩
  · rintro ⟨h2, s, hs, hes⟩
    exact ⟨_, (h.2 _).mpr ⟨s, hs, rfl⟩, image_subset_image hes, by rwa [card_image_of_injective _ hp]⟩

/-- the number of edges with a property of their degree, read off the list -/
lemma count_list (hp : Injective p) (h : IsList X p L) (hL : ∀ s ∈ L, s.card = 4) (P : ℕ → Prop) [DecidablePred P] :
    ((shapeEdges X).filter fun e => P (edgeDeg X e)).card
      = (((univ : Finset (Fin n)).powersetCard 2).filter fun e => (∃ s ∈ L, e ⊆ s) ∧ P (L.filter fun s => e ⊆ s).card).card := by
  classical
  symm
  refine card_bij (fun s _ => s.image p) ?_ (fun a _ b _ hab => image_injective hp hab) ?_
  · intro e he
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_shapeEdges.mpr ((edge_list hp h e).mpr ⟨(mem_powersetCard.mp h1).2, h2⟩), ?_⟩
    rw [edgeDeg_list hp h hL]; convert h3
  · intro e he
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    have h1 := mem_shapeEdges.mp h1
    obtain ⟨t, ht, het, hc⟩ := id h1
    obtain ⟨s, hs, rfl⟩ := (h.2 _).mp ht
    obtain ⟨e', _, rfl⟩ : ∃ e' ⊆ s, e'.image p = e := Finset.subset_image_iff.mp het
    have := (edge_list hp h e').mp h1
    refine ⟨e', mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, this.1⟩, this.2, ?_⟩, rfl⟩
    rw [edgeDeg_list hp h hL] at h2; convert h2

/-- A list of tetrahedra is complete if it has at least `E - V` members (Euler) and touches every corner. -/
lemma isList_of (hX : Config X) (h5 : 5 ≤ X.card) (hp : Injective p) (hXp : X = univ.image p)
    (h : ∀ s ∈ L, IsFacet X (s.image p)) (hcov : ∀ i, ∃ s ∈ L, i ∈ s) (hE : (shapeEdges X).card ≤ L.card + n) :
    IsList X p L := by
  classical
  refine ⟨hXp, fun t => ⟨fun ht => ?_, fun ⟨s, hs, e⟩ => e ▸ h s hs⟩⟩
  have hsub : L.image (fun s => s.image p) ⊆ (surf X hX h5).facets := by
    intro t ht; obtain ⟨s, hs, rfl⟩ := mem_image.mp ht; exact mem_facets.mpr (h s hs)
  have hv : (surf X hX h5).verts = X := by
    refine subset_antisymm verts_subset fun x hx => ?_
    rw [hXp] at hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨s, hs, his⟩ := hcov i
    exact Surface.mem_verts.mpr ⟨_, mem_facets.mpr (h s hs), mem_image_of_mem _ his⟩
  have hn : X.card = n := by rw [hXp, card_image_of_injective _ hp]; simp
  have eu := euler hX h5
  rw [hv, hn, ← shapeEdges_eq] at eu
  have e := eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ (image_injective hp)]; omega)
  have := mem_facets (hX := hX) (h5 := h5).mpr ht
  rw [← e] at this
  obtain ⟨s, hs, rfl⟩ := mem_image.mp this
  exact ⟨s, hs, rfl⟩

end

/-! ## The cyclic shape with 6 corners -/

def L6 : Finset (Finset (Fin 6)) :=
  {{0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 4, 5}, {1, 2, 3, 4}, {1, 2, 4, 5}, {2, 3, 4, 5}, {0, 5, 1, 2}, {0, 5, 2, 3}, {0, 5, 3, 4}}

def mc6 (i : Fin 6) : V5 := mc i

lemma mc6_inj : Injective mc6 := fun i j h => Fin.ext (mc_inj h)

lemma cyc6_eq : cyc 6 = univ.image mc6 := by
  ext x; simp only [cyc, mem_image, mem_range, mem_univ, true_and, mc6]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩

/-- the polynomial `s (x-a)(x-b)(x-c)(x-d)` gives a tetrahedron if it is positive at the other corners -/
lemma cyc6_facet (a b c d : Fin 6) (s : ℤ) (hc : ({a, b, c, d} : Finset (Fin 6)).card = 4)
    (h : ∀ i : Fin 6, i ∉ ({a, b, c, d} : Finset (Fin 6)) →
      0 < s * (((i : ℕ) : ℤ) - (a : ℕ)) * (((i : ℕ) : ℤ) - (b : ℕ)) * (((i : ℕ) : ℤ) - (c : ℕ)) * (((i : ℕ) : ℤ) - (d : ℕ))) :
    IsFacet (cyc 6) (({a, b, c, d} : Finset (Fin 6)).image mc6) := by
  rw [cyc6_eq]
  refine ⟨image_subset_image (subset_univ _), by rw [card_image_of_injective _ mc6_inj, hc], ?_⟩
  let A : ℝ := (a : ℕ)
  let B : ℝ := (b : ℕ)
  let C : ℝ := (c : ℕ)
  let E : ℝ := (d : ℕ)
  let S : ℝ := s
  let y := polyForm ![S * (A * B * C * E), - S * (A * B * C + A * B * E + A * C * E + B * C * E),
    S * (A * B + A * C + A * E + B * C + B * E + C * E), - S * (A + B + C + E), S]
  have hy : ∀ i : Fin 6, y (mc6 i) = S * (((i : ℕ) : ℝ) - A) * (((i : ℕ) : ℝ) - B) * (((i : ℕ) : ℝ) - C) * (((i : ℕ) : ℝ) - E) := by
    intro i; change polyForm _ (mc _) = _; rw [polyForm_mc]; simp; ring
  refine ⟨y, fun x hx => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [hy]
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [A, B, C, E]
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hi : i ∉ ({a, b, c, d} : Finset (Fin 6)) := fun hi => hx' (mem_image_of_mem _ hi)
    have k := (Int.cast_pos (R := ℝ)).mpr (h i hi)
    push_cast at k
    rw [hy]; exact k

lemma cyc6_list : IsList (cyc 6) mc6 L6 := by
  refine isList_of (cyc_config 6) (by rw [cyc_card]; norm_num) mc6_inj cyc6_eq ?_ (by decide) ?_
  · intro s hs
    simp only [L6, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyc6_facet 0 1 2 3 1 (by decide) (by decide)
    · exact cyc6_facet 0 1 3 4 1 (by decide) (by decide)
    · exact cyc6_facet 0 1 4 5 1 (by decide) (by decide)
    · exact cyc6_facet 1 2 3 4 1 (by decide) (by decide)
    · exact cyc6_facet 1 2 4 5 1 (by decide) (by decide)
    · exact cyc6_facet 2 3 4 5 1 (by decide) (by decide)
    · exact cyc6_facet 0 5 1 2 (-1) (by decide) (by decide)
    · exact cyc6_facet 0 5 2 3 (-1) (by decide) (by decide)
    · exact cyc6_facet 0 5 3 4 (-1) (by decide) (by decide)
  · have h1 := edges_add_missing (cyc 6)
    rw [cyc_card] at h1
    have h2 : Nat.choose 6 2 = 15 := rfl
    have h3 : L6.card = 9 := by decide
    omega

/-- **Check**: the cyclic shape with 6 corners has no missing edge, 6 edges of degree 3 and 9 edges of degree 4. -/
theorem cyc6_numbers : missing (cyc 6) = 0 ∧ E3 (cyc 6) = 6 ∧ E4 (cyc 6) = 9 ∧ oddEdges (cyc 6) = 6 := by
  have hL : ∀ s ∈ L6, s.card = 4 := by decide
  have c := fun (P : ℕ → Prop) [DecidablePred P] => count_list mc6_inj cyc6_list hL P
  have a3 : E3 (cyc 6) = 6 := (c fun k => k = 3).trans (by decide +kernel)
  have a4 : E4 (cyc 6) = 9 := (c fun k => k = 4).trans (by decide +kernel)
  have ao : oddEdges (cyc 6) = 6 := (c fun k => Odd k).trans (by decide +kernel)
  have h1 := edges_add_missing (cyc 6)
  rw [cyc_card] at h1
  have h2 : Nat.choose 6 2 = 15 := rfl
  have h3 := E4_add_odd_le (cyc 6)
  exact ⟨by omega, a3, a4, ao⟩

/-! ## A shape with a missing edge -/

/-- the five unit vectors and `(1,1,1,1,-1)`; the relation `p 4 + p 5 = p 0 + p 1 + p 2 + p 3` says that the segment
from `p 4` to `p 5` crosses the tetrahedron `p 0 p 1 p 2 p 3` -/
def dp : Fin 6 → V5 := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1],
  ![1, 1, 1, 1, -1]]

noncomputable def DP : Finset V5 := univ.image dp

lemma dp_inj : Injective dp := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [dp] at h0 h1 h2 h3 h4)

lemma dp_rel (g : Fin 6 → ℝ) (i0 : Fin 6) (h0 : g i0 = 0) (h : ∑ i, g i • dp i = 0) : g = 0 := by
  have e := fun k => congrFun h k
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at e
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  simp [dp] at e0 e1 e2 e3 e4
  funext i
  fin_cases i0 <;> fin_cases i <;> simp at h0 ⊢ <;> linarith

lemma dp_config : Config DP := by
  classical
  constructor
  · intro S hS h5
    obtain ⟨T, rfl⟩ : ∃ T : Finset (Fin 6), T.image dp = S := by
      refine ⟨univ.filter fun i => dp i ∈ S, ?_⟩
      ext x; rw [mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hS hx)
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    rw [card_image_of_injective _ dp_inj] at h5
    obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ T := by
      by_contra! hh
      have : T = univ := eq_univ_of_forall hh
      rw [this] at h5; simp at h5
    have : LinearIndepOn ℝ dp (T : Set (Fin 6)) := by
      rw [linearIndepOn_finset_iff]
      intro g hg i hi
      let g' : Fin 6 → ℝ := fun i => if i ∈ T then g i else 0
      have h1 : ∑ i, g' i • dp i = 0 := by
        rw [← hg, ← sum_subset (subset_univ T)]
        · exact sum_congr rfl fun i hi => by simp [g', hi]
        · intro i _ hi; simp [g', hi]
      have := congrFun (dp_rel g' i0 (by simp [g', hi0]) h1) i
      simpa [g', hi] using this
    have := this.id_image
    simpa using this
  · refine ⟨∑ k, LinearMap.proj k, fun x hx => ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    fin_cases i <;> simp [dp, Fin.sum_univ_succ] <;> norm_num

lemma DP_card : DP.card = 6 := by unfold DP; rw [card_image_of_injective _ dp_inj]; simp

def LD : Finset (Finset (Fin 6)) :=
  {{4, 0, 1, 2}, {4, 0, 1, 3}, {4, 0, 2, 3}, {4, 1, 2, 3}, {5, 0, 1, 2}, {5, 0, 1, 3}, {5, 0, 2, 3}, {5, 1, 2, 3}}

/-- A linear function with whole coefficients that is positive outside `s` -/
lemma dp_facet (s : Finset (Fin 6)) (hs : s.card = 4) (c : Fin 5 → ℝ)
    (h0 : ∀ i ∈ s, ∑ k, c k * dp i k = 0) (h1 : ∀ i, i ∉ s → 0 < ∑ k, c k * dp i k) : IsFacet DP (s.image dp) := by
  refine ⟨image_subset_image (subset_univ _), by rw [card_image_of_injective _ dp_inj, hs],
    ∑ k, c k • LinearMap.proj k, fun x hx => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    simpa using h0 i hi
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    simpa using h1 i fun hi => hx' (mem_image_of_mem _ hi)

lemma DP_facets : ∀ s ∈ LD, IsFacet DP (s.image dp) := by
  intro s hs
  simp only [LD, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine dp_facet _ (by decide) ![0, 0, 0, 1, 0] ?_ ?_ <;> intro i <;> fin_cases i <;> simp [dp, Fin.sum_univ_succ]
  · refine dp_facet _ (by decide) ![0, 0, 1, 0, 0] ?_ ?_ <;> intro i <;> fin_cases i <;> simp [dp, Fin.sum_univ_succ]
  · refine dp_facet _ (by decide) ![0, 1, 0, 0, 0] ?_ ?_ <;> intro i <;> fin_cases i <;> simp [dp, Fin.sum_univ_succ]
  · refine dp_facet _ (by decide) ![1, 0, 0, 0, 0] ?_ ?_ <;> intro i <;> fin_cases i <;> simp [dp, Fin.sum_univ_succ]
  · refine dp_facet _ (by decide) ![0, 0, 0, 1, 1] ?_ ?_ <;> intro i <;> fin_cases i <;> simp [dp, Fin.sum_univ_succ]
  · refine dp_facet _ (by decide) ![0, 0, 1, 0, 1] ?_ ?_ <;> intro i <;> fin_cases i <;> simp [dp, Fin.sum_univ_succ]
  · refine dp_facet _ (by decide) ![0, 1, 0, 0, 1] ?_ ?_ <;> intro i <;> fin_cases i <;> simp [dp, Fin.sum_univ_succ]
  · refine dp_facet _ (by decide) ![1, 0, 0, 0, 1] ?_ ?_ <;> intro i <;> fin_cases i <;> simp [dp, Fin.sum_univ_succ]

/-- the pair `p 4, p 5` is not an edge -/
lemma DP_not_edge : ¬ EdgeOf DP {dp 4, dp 5} := by
  rintro ⟨t, ht, het, _⟩
  obtain ⟨y, h1, h2⟩ := dp_config.sub_facet ht het
  have rel : dp 4 + dp 5 = dp 0 + dp 1 + dp 2 + dp 3 := by
    funext k; fin_cases k <;> simp [dp]
  have e := congrArg y rel
  simp only [map_add] at e
  rw [h1 (dp 4) (by simp), h1 (dp 5) (by simp)] at e
  have pos : ∀ i : Fin 6, i ≠ 4 → i ≠ 5 → 0 < y (dp i) := fun i a b =>
    h2 _ (mem_image_of_mem _ (mem_univ _)) (by simp [dp_inj.eq_iff, a, b])
  have := pos 0 (by decide) (by decide)
  have := pos 1 (by decide) (by decide)
  have := pos 2 (by decide) (by decide)
  have := pos 3 (by decide) (by decide)
  linarith

lemma DP_missing : 1 ≤ missing DP := by
  classical
  unfold missing
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  refine ⟨{dp 4, dp 5}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair (dp_inj.ne (by decide))⟩, DP_not_edge⟩⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)

lemma DP_list : IsList DP dp LD := by
  refine isList_of dp_config (by rw [DP_card]; norm_num) dp_inj rfl DP_facets (by decide) ?_
  have h1 := edges_add_missing DP
  rw [DP_card] at h1
  have h2 : Nat.choose 6 2 = 15 := rfl
  have h3 : LD.card = 8 := by decide
  have h4 := DP_missing
  omega

/-- **Check**: this shape has one missing edge, 8 edges of degree 3 and 6 edges of degree 4. -/
theorem DP_numbers : missing DP = 1 ∧ E3 DP = 8 ∧ E4 DP = 6 ∧ oddEdges DP = 8 := by
  have hL : ∀ s ∈ LD, s.card = 4 := by decide
  have c := fun (P : ℕ → Prop) [DecidablePred P] => count_list dp_inj DP_list hL P
  have a3 : E3 DP = 8 := (c fun k => k = 3).trans (by decide +kernel)
  have a4 : E4 DP = 6 := (c fun k => k = 4).trans (by decide +kernel)
  have ao : oddEdges DP = 8 := (c fun k => Odd k).trans (by decide +kernel)
  have h1 := edges_add_missing DP
  rw [DP_card] at h1
  have h2 : Nat.choose 6 2 = 15 := rfl
  have h3 := E4_add_odd_le DP
  have h4 := DP_missing
  exact ⟨by omega, a3, a4, ao⟩

end Shapes
