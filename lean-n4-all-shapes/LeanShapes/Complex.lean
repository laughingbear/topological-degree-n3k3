import Mathlib

/-!
# Closed triangulated 3-dimensional surfaces, by combinatorial conditions
A surface is a finite list of tetrahedra (`facets`), each a set of four corners, such that every triangle of a
tetrahedron lies in exactly two tetrahedra.  Nothing else is built into the structure.
-/
open Finset

namespace Shapes

/-- A finite list of tetrahedra in which every triangle lies in exactly two tetrahedra. -/
structure Surface (α : Type*) [DecidableEq α] where
  facets : Finset (Finset α)
  card4 : ∀ t ∈ facets, t.card = 4
  two : ∀ t ∈ facets, ∀ s ⊆ t, s.card = 3 → (facets.filter fun u => s ⊆ u).card = 2

namespace Surface
variable {α : Type*} [DecidableEq α] (K : Surface α)

/-- the triangles -/
def tris : Finset (Finset α) := K.facets.biUnion fun t => t.powersetCard 3
/-- the edges -/
def edges : Finset (Finset α) := K.facets.biUnion fun t => t.powersetCard 2
/-- the corners -/
def verts : Finset α := K.facets.biUnion id
/-- `deg e`: the number of tetrahedra around the edge `e` -/
def deg (e : Finset α) : ℕ := (K.facets.filter fun t => e ⊆ t).card
/-- LOW triangles for the bound `D`: all three edges lie in fewer than `D` tetrahedra. `T_D` is their number. -/
def lowTris (D : ℕ) : Finset (Finset α) := K.tris.filter fun s => ∀ e ∈ s.powersetCard 2, K.deg e < D
/-- the edges that do not lie in exactly four tetrahedra; `beta` is their number -/
def non4 : Finset (Finset α) := K.edges.filter fun e => K.deg e ≠ 4

/-- PLANAR COUNT: for every corner `v` and every set `H` of corners there are at most `3|H|` triangles
`{v, a, b}` with `a, b` in `H`.  (The link of `v` is a triangulated sphere, hence planar.) -/
def PlanarLinks : Prop := ∀ v, ∀ H : Finset α, v ∉ H →
  ((H.powersetCard 2).filter fun p => insert v p ∈ K.tris).card ≤ 3 * H.card

variable {K}

lemma mem_tris {s : Finset α} : s ∈ K.tris ↔ ∃ t ∈ K.facets, s ⊆ t ∧ s.card = 3 := by
  simp [tris, mem_powersetCard]
lemma mem_edges {s : Finset α} : s ∈ K.edges ↔ ∃ t ∈ K.facets, s ⊆ t ∧ s.card = 2 := by
  simp [edges, mem_powersetCard]
lemma mem_verts {v : α} : v ∈ K.verts ↔ ∃ t ∈ K.facets, v ∈ t := by simp [verts]

lemma two' {s : Finset α} (hs : s ∈ K.tris) : (K.facets.filter fun u => s ⊆ u).card = 2 := by
  obtain ⟨t, ht, h1, h2⟩ := mem_tris.mp hs
  exact K.two t ht s h1 h2

lemma tris_card {s : Finset α} (hs : s ∈ K.tris) : s.card = 3 := (mem_tris.mp hs).choose_spec.2.2
lemma edges_card {s : Finset α} (hs : s ∈ K.edges) : s.card = 2 := (mem_edges.mp hs).choose_spec.2.2

lemma edge_of_tri {s e : Finset α} (hs : s ∈ K.tris) (he : e ∈ s.powersetCard 2) : e ∈ K.edges := by
  obtain ⟨t, ht, h1, _⟩ := mem_tris.mp hs
  rw [mem_powersetCard] at he
  exact mem_edges.mpr ⟨t, ht, he.1.trans h1, he.2⟩

/-- A tetrahedron with a marked edge: name the four corners. -/
lemma exists_corners {t e : Finset α} (ht : t.card = 4) (he : e ⊆ t) (h2 : e.card = 2) :
    ∃ x b y y', x ≠ b ∧ x ≠ y ∧ x ≠ y' ∧ b ≠ y ∧ b ≠ y' ∧ y ≠ y' ∧ e = {x, b} ∧ t = {x, b, y, y'} := by
  obtain ⟨x, b, hxb, rfl⟩ := card_eq_two.mp h2
  have : (t \ {x, b}).card = 2 := by rw [card_sdiff_of_subset he, ht, h2]
  obtain ⟨y, y', hyy, h⟩ := card_eq_two.mp this
  have hy : y ∈ t \ {x, b} := by rw [h]; simp
  have hy' : y' ∈ t \ {x, b} := by rw [h]; simp
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hy hy'
  refine ⟨x, b, y, y', hxb, Ne.symm hy.2.1, Ne.symm hy'.2.1, Ne.symm hy.2.2, Ne.symm hy'.2.2, hyy, rfl, ?_⟩
  rw [← union_sdiff_of_subset he, h]
  ext; simp only [mem_union, mem_insert, mem_singleton]; tauto

lemma powersetCard_two_triple {x y z : α} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    ({x, y, z} : Finset α).powersetCard 2 = {{x, y}, {x, z}, {y, z}} := by
  symm
  apply eq_of_subset_of_card_le
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rw [mem_powersetCard]
    rcases hp with rfl | rfl | rfl
    · exact ⟨by intro w; simp; tauto, card_pair h1⟩
    · exact ⟨by intro w; simp; tauto, card_pair h2⟩
    · exact ⟨by intro w; simp; tauto, card_pair h3⟩
  · have hc : ({x, y, z} : Finset α).card = 3 := card_eq_three.mpr ⟨x, y, z, h1, h2, h3, rfl⟩
    have h3' : ({{x, y}, {x, z}, {y, z}} : Finset (Finset α)).card = 3 := by
      refine card_eq_three.mpr ⟨{x, y}, {x, z}, {y, z}, ?_, ?_, ?_, rfl⟩
      · intro h; have : y ∈ ({x, z} : Finset α) := h ▸ (by simp)
        simp at this; rcases this with h | h; exacts [h1 h.symm, h3 h]
      · intro h; have : x ∈ ({y, z} : Finset α) := h ▸ (by simp)
        simp at this; rcases this with h | h; exacts [h1 h, h2 h]
      · intro h; have : x ∈ ({y, z} : Finset α) := h ▸ (by simp)
        simp at this; rcases this with h | h; exacts [h1 h, h2 h]
    rw [card_powersetCard, hc, h3']; rfl

/-- The triangles at the marked edge `{x, b}` of the tetrahedron `{x, b, y, y'}`. -/
lemma tris_at_edge {x b y y' : α} (h1 : x ≠ b) (h2 : x ≠ y) (h3 : x ≠ y') (h4 : b ≠ y) (h5 : b ≠ y')
    {s : Finset α} (hs : s ⊆ {x, b, y, y'}) (h : s.card = 3) (he : {x, b} ⊆ s) :
    s = {x, b, y} ∨ s = {x, b, y'} := by
  have hx : x ∈ s := he (by simp)
  have hb : b ∈ s := he (by simp)
  have : ((s.erase x).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h1.symm, hb⟩), card_erase_of_mem hx, h]
  obtain ⟨w, hw⟩ := card_eq_one.mp this
  have hs' : s = {x, b, w} := by
    rw [← insert_erase hx, ← insert_erase (mem_erase.mpr ⟨h1.symm, hb⟩), hw]
  have hw' : w ∈ (s.erase x).erase b := by rw [hw]; simp
  rw [mem_erase, mem_erase] at hw'
  have := hs hw'.2.2
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact absurd rfl hw'.2.1
  · exact absurd rfl hw'.1
  · exact Or.inl hs'
  · exact Or.inr hs'

/-- An edge lies in as many triangles as tetrahedra. -/
lemma card_tris_at {e : Finset α} (hc2 : e.card = 2) : (K.tris.filter fun s => e ⊆ s).card = K.deg e := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.tris.filter fun s => e ⊆ s)
    (t := K.facets.filter fun t => e ⊆ t) (fun s t => s ⊆ t)
  have a : ∀ s ∈ K.tris.filter fun s => e ⊆ s,
      (bipartiteAbove (fun s t => s ⊆ t) (K.facets.filter fun t => e ⊆ t) s).card = 2 := by
    intro s hs
    obtain ⟨hs, hes⟩ := mem_filter.mp hs
    rw [← two' hs, bipartiteAbove, filter_filter]
    congr 1
    exact filter_congr fun t _ => ⟨fun h => h.2, fun h => ⟨hes.trans h, h⟩⟩
  have b : ∀ t ∈ K.facets.filter fun t => e ⊆ t,
      (bipartiteBelow (fun s t => s ⊆ t) (K.tris.filter fun s => e ⊆ s) t).card = 2 := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨ht, het⟩ := ht
    obtain ⟨x, b, y, y', h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := exists_corners (K.card4 t ht) het hc2
    have : bipartiteBelow (fun s t => s ⊆ t) (K.tris.filter fun s => {x, b} ⊆ s) {x, b, y, y'}
        = {{x, b, y}, {x, b, y'}} := by
      ext s
      simp only [bipartiteBelow, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨hs, he⟩, hst⟩
        exact tris_at_edge h1 h2 h3 h4 h5 hst (tris_card hs) he
      · have k1 : ({x, b, y} : Finset α) ⊆ {x, b, y, y'} := by intro w; simp; tauto
        have k2 : ({x, b, y'} : Finset α) ⊆ {x, b, y, y'} := by intro w; simp; tauto
        rintro (rfl | rfl)
        · exact ⟨⟨mem_tris.mpr ⟨_, ht, k1, card_eq_three.mpr ⟨_, _, _, h1, h2, h4, rfl⟩⟩,
            by intro w; simp; tauto⟩, k1⟩
        · exact ⟨⟨mem_tris.mpr ⟨_, ht, k2, card_eq_three.mpr ⟨_, _, _, h1, h3, h5, rfl⟩⟩,
            by intro w; simp; tauto⟩, k2⟩
    rw [this, card_pair]
    intro h
    have : y ∈ ({x, b, y'} : Finset α) := h ▸ (by simp)
    simp at this
    rcases this with h | h | h
    exacts [h2 h.symm, h4 h.symm, h6 h]
  rw [sum_congr rfl a, sum_congr rfl b, sum_const, sum_const] at h
  simpa [deg] using h

/-- Every tetrahedron has six edges: the sum of `deg e` over the edges is `6F`. -/
lemma sum_deg : ∑ e ∈ K.edges, K.deg e = 6 * K.facets.card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.edges) (t := K.facets)
    (fun e t => e ⊆ t)
  have b : ∀ t ∈ K.facets, (bipartiteBelow (fun e t => e ⊆ t) K.edges t).card = 6 := by
    intro t ht
    have : bipartiteBelow (fun e t => e ⊆ t) K.edges t = t.powersetCard 2 := by
      ext e
      simp only [bipartiteBelow, mem_filter, mem_powersetCard, mem_edges]
      exact ⟨fun h => ⟨h.2, h.1.choose_spec.2.2⟩, fun h => ⟨⟨t, ht, h.1, h.2⟩, h.1⟩⟩
    rw [this, card_powersetCard, K.card4 t ht]; rfl
  rw [sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h
  exact h

/-- An edge of the surface lies in at least three tetrahedra. -/
lemma three_le_deg {e : Finset α} (he : e ∈ K.edges) : 3 ≤ K.deg e := by
  obtain ⟨t, ht, het, hc2⟩ := mem_edges.mp he
  obtain ⟨x, b, y, y', h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := exists_corners (K.card4 t ht) het hc2
  have other : ∀ s ⊆ ({x, b, y, y'} : Finset α), s.card = 3 → ∃ u ∈ K.facets, s ⊆ u ∧ u ≠ {x, b, y, y'} := by
    intro s hs hc
    have h := K.two _ ht s hs hc
    obtain ⟨u, hu, hne⟩ := exists_mem_ne (by rw [h]; norm_num : 1 < (K.facets.filter fun u => s ⊆ u).card)
      {x, b, y, y'}
    exact ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2, hne⟩
  obtain ⟨u, hu, hsu, hu'⟩ := other {x, b, y} (by intro w; simp; tauto) (card_eq_three.mpr ⟨_, _, _, h1, h2, h4, rfl⟩)
  obtain ⟨w, hw, hsw, hw'⟩ := other {x, b, y'} (by intro w; simp; tauto) (card_eq_three.mpr ⟨_, _, _, h1, h3, h5, rfl⟩)
  have huw : u ≠ w := by
    intro e
    apply hu'
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hsu (by simp)
      · exact hsu (by simp)
      · exact hsu (by simp)
      · rw [e]; exact hsw (by simp)
    · rw [K.card4 u hu, K.card4 _ ht]
  have : ({{x, b, y, y'}, u, w} : Finset (Finset α)) ⊆ K.facets.filter fun t => {x, b} ⊆ t := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rw [mem_filter]
    rcases hv with rfl | rfl | rfl
    · exact ⟨ht, het⟩
    · exact ⟨hu, fun v hv => hsu (by simp at hv ⊢; tauto)⟩
    · exact ⟨hw, fun v hv => hsw (by simp at hv ⊢; tauto)⟩
  have := card_le_card this
  rwa [card_eq_three.mpr ⟨_, _, _, hu'.symm, hw'.symm, huw, rfl⟩] at this

/-! ## L19: low triangles against edge-disjoint families -/

/-- Edge-disjoint family of triangles of the surface. -/
def EdgeDisj (𝓛 : Finset (Finset α)) : Prop := ∀ s ∈ 𝓛, ∀ s' ∈ 𝓛, s ≠ s' → (s ∩ s').card ≤ 1

/-- The low triangles that have an edge in common with a given low triangle, itself included, are at most
`3(D-2)+1 = 3D-5`. -/
lemma card_neighbours {D : ℕ} {m : Finset α} (hm : m ∈ K.lowTris D) :
    ((K.lowTris D).filter fun s => 2 ≤ (s ∩ m).card).card + 5 ≤ 3 * D := by
  obtain ⟨hmt, hlow⟩ := mem_filter.mp hm
  have h1 : ((K.lowTris D).filter fun s => 2 ≤ (s ∩ m).card)
      ⊆ insert m ((m.powersetCard 2).biUnion fun e => (K.tris.filter fun s => e ⊆ s).erase m) := by
    intro s hs
    obtain ⟨hs, h2⟩ := mem_filter.mp hs
    by_cases hsm : s = m
    · rw [hsm]; exact mem_insert_self _ _
    obtain ⟨e, he, hc⟩ := exists_subset_card_eq h2
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨e, mem_powersetCard.mpr ⟨he.trans inter_subset_right, hc⟩, ?_⟩)
    exact mem_erase.mpr ⟨hsm, mem_filter.mpr ⟨(mem_filter.mp hs).1, he.trans inter_subset_left⟩⟩
  have h2 : ∀ e ∈ m.powersetCard 2, ((K.tris.filter fun s => e ⊆ s).erase m).card ≤ D - 2 := by
    intro e he
    rw [mem_powersetCard] at he
    rw [card_erase_of_mem (mem_filter.mpr ⟨hmt, he.1⟩), card_tris_at he.2]
    have := hlow e (mem_powersetCard.mpr he)
    omega
  have h3 : (m.powersetCard 2).card = 3 := by rw [card_powersetCard, tris_card hmt]; rfl
  have h4 := (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (card_biUnion_le.trans (sum_le_sum h2)) 1))
  rw [sum_const, h3, smul_eq_mul] at h4
  have h5 : 4 ≤ D := by
    have : 0 < (m.powersetCard 2).card := by rw [h3]; norm_num
    obtain ⟨e, he⟩ := card_pos.mp this
    have := three_le_deg (edge_of_tri hmt he)
    have := hlow e he
    omega
  omega

/-- **L19, lower half (greedy choice).**  There is an edge-disjoint family of low triangles with
`T_D ≤ (3D - 5) · |family|`. -/
theorem exists_edgeDisj (K : Surface α) (D : ℕ) :
    ∃ 𝓛 ⊆ K.lowTris D, EdgeDisj 𝓛 ∧ (K.lowTris D).card ≤ (3 * D - 5) * 𝓛.card := by
  classical
  obtain ⟨𝓛, h𝓛, hmax⟩ := exists_max_image ((K.lowTris D).powerset.filter EdgeDisj) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp [EdgeDisj]⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.mp h𝓛
  rw [mem_powerset] at h1
  refine ⟨𝓛, h1, h2, ?_⟩
  have cover : K.lowTris D ⊆ 𝓛.biUnion fun m => (K.lowTris D).filter fun s => 2 ≤ (s ∩ m).card := by
    intro s hs
    rw [mem_biUnion]
    by_cases hs𝓛 : s ∈ 𝓛
    · exact ⟨s, hs𝓛, mem_filter.mpr ⟨hs, by rw [inter_self, tris_card (mem_filter.mp hs).1]; norm_num⟩⟩
    by_contra! hno
    have hno' : ∀ m ∈ 𝓛, (s ∩ m).card ≤ 1 := fun m hm => by
      by_contra! h; exact hno m hm (mem_filter.mpr ⟨hs, h⟩)
    have := hmax (insert s 𝓛) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs h1), ?_⟩)
    · rw [card_insert_of_notMem hs𝓛] at this; omega
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact hno' b hb'
      · rw [inter_comm]; exact hno' a ha'
      · exact h2 a ha' b hb' hab
  calc (K.lowTris D).card ≤ _ := card_le_card cover
    _ ≤ ∑ m ∈ 𝓛, ((K.lowTris D).filter fun s => 2 ≤ (s ∩ m).card).card := card_biUnion_le
    _ ≤ ∑ m ∈ 𝓛, (3 * D - 5) := sum_le_sum fun m hm => by have := card_neighbours (h1 hm); omega
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The edges of degree at least `D`. -/
def high (K : Surface α) (D : ℕ) : Finset (Finset α) := K.edges.filter fun e => D ≤ K.deg e

lemma card_high (K : Surface α) (D : ℕ) : D * (K.high D).card ≤ 6 * K.facets.card := by
  rw [← sum_deg]
  calc D * (K.high D).card = ∑ e ∈ K.high D, D := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ K.high D, K.deg e := sum_le_sum fun e he => (mem_filter.mp he).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- **L19, upper half**: `|family| ≤ T_D + 6F/D`, written without division. -/
theorem edgeDisj_card_le (K : Surface α) (D : ℕ) {𝓛 : Finset (Finset α)} (h : 𝓛 ⊆ K.tris) (hd : EdgeDisj 𝓛) :
    D * 𝓛.card ≤ D * (K.lowTris D).card + 6 * K.facets.card := by
  classical
  have h1 : (𝓛.filter fun s => s ∉ K.lowTris D).card ≤ (K.high D).card := by
    have : ∀ s ∈ 𝓛.filter (fun s => s ∉ K.lowTris D), ∃ e ∈ K.high D, e ⊆ s := by
      intro s hs
      obtain ⟨hs, hl⟩ := mem_filter.mp hs
      rw [lowTris, mem_filter, not_and] at hl
      have := hl (h hs)
      push Not at this
      obtain ⟨e, he, hD⟩ := this
      exact ⟨e, mem_filter.mpr ⟨edge_of_tri (h hs) he, hD⟩, (mem_powersetCard.mp he).1⟩
    choose! f hf using this
    refine card_le_card_of_injOn f (fun s hs => (hf s hs).1) fun s hs s' hs' e => ?_
    by_contra hne
    have h1 := hd s (mem_filter.mp hs).1 s' (mem_filter.mp hs').1 hne
    have h2 : f s ⊆ s ∩ s' := subset_inter (hf s hs).2 (e ▸ (hf s' hs').2)
    have := card_le_card h2
    rw [edges_card (mem_filter.mp (hf s hs).1).1] at this
    omega
  have h2 : 𝓛.card ≤ (K.lowTris D).card + (K.high D).card := by
    rw [← card_filter_add_card_filter_not (fun s => s ∈ K.lowTris D)]
    exact Nat.add_le_add (card_le_card fun s hs => (mem_filter.mp hs).2) h1
  calc D * 𝓛.card ≤ D * ((K.lowTris D).card + (K.high D).card) := Nat.mul_le_mul_left _ h2
    _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left (K.card_high D) _

end Surface
end Shapes
