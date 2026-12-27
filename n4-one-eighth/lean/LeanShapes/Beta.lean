import LeanShapes.Complex

/-!
# L13 (P648, Theorem 1 of route B2): `beta ≤ 27 T_D + 990 F/D`
Hypotheses that stand openly in the theorem: `PlanarLinks` (planar count in the links of the corners) and `F ≤ E`.
-/
open Finset

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α} {D : ℕ}

/-- number of high edges of a triangle -/
def numHigh (K : Surface α) (D : ℕ) (s : Finset α) : ℕ := ((s.powersetCard 2).filter fun e => D ≤ K.deg e).card

lemma numHigh_triple {x y z : α} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : numHigh K D {x, y, z}
    = (if D ≤ K.deg {x, y} then 1 else 0) + (if D ≤ K.deg {x, z} then 1 else 0)
      + (if D ≤ K.deg {y, z} then 1 else 0) := by
  have n1 : ({x, y} : Finset α) ≠ {x, z} := fun h => by
    have : y ∈ ({x, z} : Finset α) := h ▸ (by simp)
    simp at this; rcases this with h | h; exacts [h1 h.symm, h3 h]
  have n2 : ({x, y} : Finset α) ≠ {y, z} := fun h => by
    have : x ∈ ({y, z} : Finset α) := h ▸ (by simp)
    simp at this; rcases this with h | h; exacts [h1 h, h2 h]
  have n3 : ({x, z} : Finset α) ≠ {y, z} := fun h => by
    have : x ∈ ({y, z} : Finset α) := h ▸ (by simp)
    simp at this; rcases this with h | h; exacts [h1 h, h2 h]
  rw [numHigh, powersetCard_two_triple h1 h2 h3, card_filter, sum_insert (by simp [n1, n2]),
    sum_insert (by simp [n3]), sum_singleton]
  ring

/-- triangles with at least two high edges -/
def twoHigh (K : Surface α) (D : ℕ) : Finset (Finset α) := K.tris.filter fun s => 2 ≤ numHigh K D s

/-- (b) At most `6|H|` triangles have two or more high edges (`H` = the high edges). -/
lemma card_twoHigh_le (hP : K.PlanarLinks) : (twoHigh K D).card ≤ 6 * (K.high D).card := by
  classical
  -- the high neighbours of a corner
  let N : α → Finset α := fun v => K.verts.filter fun a => v ≠ a ∧ {v, a} ∈ K.high D
  have h1 : twoHigh K D ⊆ K.verts.biUnion fun v =>
      (((N v).powersetCard 2).filter fun p => insert v p ∈ K.tris).image fun p => insert v p := by
    intro s hs
    obtain ⟨hs, h2⟩ := mem_filter.mp hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp (tris_card hs)
    rw [numHigh_triple hxy hxz hyz] at h2
    obtain ⟨t, ht, hst, _⟩ := mem_tris.mp hs
    have vx : x ∈ K.verts := mem_verts.mpr ⟨t, ht, hst (by simp)⟩
    have vy : y ∈ K.verts := mem_verts.mpr ⟨t, ht, hst (by simp)⟩
    have vz : z ∈ K.verts := mem_verts.mpr ⟨t, ht, hst (by simp)⟩
    have hp := powersetCard_two_triple hxy hxz hyz
    have ex : ({x, y} : Finset α) ∈ K.edges := edge_of_tri hs (by rw [hp]; simp)
    have ey : ({x, z} : Finset α) ∈ K.edges := edge_of_tri hs (by rw [hp]; simp)
    have ez : ({y, z} : Finset α) ∈ K.edges := edge_of_tri hs (by rw [hp]; simp)
    have key : ∀ v a b : α, v ∈ K.verts → a ∈ K.verts → b ∈ K.verts → v ≠ a → v ≠ b → a ≠ b →
        ({v, a} : Finset α) ∈ K.high D → ({v, b} : Finset α) ∈ K.high D → ({v, a, b} : Finset α) = {x, y, z} →
        ({x, y, z} : Finset α) ∈ K.verts.biUnion fun v =>
          (((N v).powersetCard 2).filter fun p => insert v p ∈ K.tris).image fun p => insert v p := by
      intro v a b hv ha hb h1 h2 h3 h4 h5 h6
      refine mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨{a, b}, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨?_, card_pair h3⟩, by rw [h6]; exact hs⟩, h6⟩⟩
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_filter.mpr ⟨ha, h1, h4⟩
      · exact mem_filter.mpr ⟨hb, h2, h5⟩
    by_cases a1 : D ≤ K.deg {x, y} <;> by_cases a2 : D ≤ K.deg {x, z} <;> by_cases a3 : D ≤ K.deg {y, z} <;>
      simp only [a1, a2, a3, ite_true, ite_false] at h2 <;> try omega
    · exact key x y z vx vy vz hxy hxz hyz (mem_filter.mpr ⟨ex, a1⟩) (mem_filter.mpr ⟨ey, a2⟩) rfl
    · exact key x y z vx vy vz hxy hxz hyz (mem_filter.mpr ⟨ex, a1⟩) (mem_filter.mpr ⟨ey, a2⟩) rfl
    · exact key y x z vy vx vz hxy.symm hyz hxz (mem_filter.mpr ⟨by rw [pair_comm]; exact ex, by rw [pair_comm]; exact a1⟩)
        (mem_filter.mpr ⟨ez, a3⟩) (by ext w; simp only [mem_insert, mem_singleton]; tauto)
    · exact key z x y vz vx vy hxz.symm hyz.symm hxy (mem_filter.mpr ⟨by rw [pair_comm]; exact ey, by rw [pair_comm]; exact a2⟩)
        (mem_filter.mpr ⟨by rw [pair_comm]; exact ez, by rw [pair_comm]; exact a3⟩)
        (by ext w; simp only [mem_insert, mem_singleton]; tauto)
  -- the high neighbours, summed over all corners, count every high edge twice
  have h2 : ∑ v ∈ K.verts, (N v).card = 2 * (K.high D).card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K.verts) (t := K.high D) (fun v e => v ∈ e)
    have a : ∀ v ∈ K.verts, (bipartiteAbove (fun v e => v ∈ e) (K.high D) v).card = (N v).card := by
      intro v hv
      symm
      refine card_bij (fun a _ => ({v, a} : Finset α)) ?_ ?_ ?_
      · intro a ha
        exact mem_filter.mpr ⟨(mem_filter.mp ha).2.2, by simp⟩
      · intro a ha b hb e
        have hva := (mem_filter.mp ha).2.1
        have : a ∈ ({v, b} : Finset α) := e ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left (Ne.symm hva)
      · intro e he
        obtain ⟨he, hve⟩ := mem_filter.mp he
        have hee := (mem_filter.mp he).1
        obtain ⟨a, hva⟩ : ∃ a, a ∉ ({v} : Finset α) ∧ insert a {v} = e := by
          have hc := edges_card hee
          have : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, hc]
          obtain ⟨a, ha⟩ := card_eq_one.mp this
          have ha' : a ∈ e.erase v := by rw [ha]; simp
          refine ⟨a, by simpa using (mem_erase.mp ha').1, ?_⟩
          rw [← insert_erase hve, ha, pair_comm]
        obtain ⟨hva, rfl⟩ := hva
        obtain ⟨t, ht, het, _⟩ := mem_edges.mp hee
        have e1 : (insert a {v} : Finset α) = {v, a} := pair_comm _ _
        refine ⟨a, mem_filter.mpr ⟨mem_verts.mpr ⟨t, ht, het (by simp)⟩, fun h => hva (by simp [h]), ?_⟩, e1.symm⟩
        rw [← e1]; exact he
    have b : ∀ e ∈ K.high D, (bipartiteBelow (fun v e => v ∈ e) K.verts e).card = 2 := by
      intro e he
      have hee := (mem_filter.mp he).1
      rw [← edges_card hee]
      congr 1
      ext v
      simp only [bipartiteBelow, mem_filter, and_iff_right_iff_imp]
      intro hv
      obtain ⟨t, ht, het, _⟩ := mem_edges.mp hee
      exact mem_verts.mpr ⟨t, ht, het hv⟩
    rw [sum_congr rfl a, sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h
    exact h
  calc (twoHigh K D).card ≤ _ := card_le_card h1
    _ ≤ ∑ v ∈ K.verts, _ := card_biUnion_le
    _ ≤ ∑ v ∈ K.verts, 3 * (N v).card := sum_le_sum fun v _ => card_image_le.trans
        (hP v (N v) (by simp [N]))
    _ = _ := by rw [← mul_sum, h2]; ring

/-- a triangle is REGULAR if it has exactly one high edge -/
def irregular (K : Surface α) (D : ℕ) : Finset (Finset α) := K.tris.filter fun s => numHigh K D s ≠ 1

lemma card_irregular_le (hP : K.PlanarLinks) :
    (irregular K D).card ≤ (K.lowTris D).card + 6 * (K.high D).card := by
  have : irregular K D ⊆ K.lowTris D ∪ twoHigh K D := by
    intro s hs
    obtain ⟨hs, h1⟩ := mem_filter.mp hs
    rcases Nat.lt_or_ge (numHigh K D s) 2 with h | h
    · have h0 : numHigh K D s = 0 := by omega
      refine mem_union_left _ (mem_filter.mpr ⟨hs, fun e he => ?_⟩)
      rw [numHigh, card_eq_zero, filter_eq_empty_iff] at h0
      exact not_le.mp (h0 he)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs, h⟩)
  exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_twoHigh_le hP) _))

/-- BAD edges: high edges and all edges of tetrahedra that contain an irregular triangle -/
def bad (K : Surface α) (D : ℕ) : Finset (Finset α) := K.high D ∪ (irregular K D).biUnion fun s =>
  (K.facets.filter fun t => s ⊆ t).biUnion fun t => t.powersetCard 2

lemma card_bad_le' (hP : K.PlanarLinks) :
    (bad K D).card ≤ 9 * (K.lowTris D).card + 55 * (K.high D).card := by
  have nine : ∀ s ∈ irregular K D,
      ((K.facets.filter fun t => s ⊆ t).biUnion fun t => t.powersetCard 2).card ≤ 9 := by
    intro s hs
    have hst := (mem_filter.mp hs).1
    have h3 := tris_card hst
    have sub : ((K.facets.filter fun t => s ⊆ t).biUnion fun t => t.powersetCard 2) ⊆
        s.powersetCard 2 ∪ (K.facets.filter fun t => s ⊆ t).biUnion fun t =>
          t.powersetCard 2 \ s.powersetCard 2 := by
      intro e he
      obtain ⟨t, ht, he⟩ := mem_biUnion.mp he
      by_cases h : e ∈ s.powersetCard 2
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, mem_sdiff.mpr ⟨he, h⟩⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have a : (s.powersetCard 2).card = 3 := by rw [card_powersetCard, h3]; rfl
    have b : ((K.facets.filter fun t => s ⊆ t).biUnion fun t =>
        t.powersetCard 2 \ s.powersetCard 2).card ≤ 6 := by
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ t ∈ K.facets.filter fun t => s ⊆ t, 3 := sum_le_sum fun t ht => by
            obtain ⟨ht, hsub⟩ := mem_filter.mp ht
            rw [card_sdiff_of_subset (powersetCard_mono hsub), a, card_powersetCard, K.card4 t ht]; decide
        _ = 6 := by rw [sum_const, two' hst]; rfl
    omega
  have h1 : ((irregular K D).biUnion fun s =>
      (K.facets.filter fun t => s ⊆ t).biUnion fun t => t.powersetCard 2).card ≤ 9 * (irregular K D).card := by
    refine card_biUnion_le.trans ((sum_le_sum nine).trans ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  have h2 := card_irregular_le (D := D) hP
  have h3 := card_union_le (K.high D) ((irregular K D).biUnion fun s =>
      (K.facets.filter fun t => s ⊆ t).biUnion fun t => t.powersetCard 2)
  change (bad K D).card ≤ _ at h3
  omega

/-- All triangles of a tetrahedron with a good edge are regular. -/
lemma regular_of_good {e t s : Finset α} (he : e ∈ K.edges) (hb : e ∉ bad K D) (ht : t ∈ K.facets) (het : e ⊆ t)
    (hs : s ⊆ t) (h3 : s.card = 3) : numHigh K D s = 1 := by
  by_contra h
  apply hb
  refine mem_union_right _ (mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_tris.mpr ⟨t, ht, hs, h3⟩, h⟩,
    mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨ht, hs⟩, mem_powersetCard.mpr ⟨het, edges_card he⟩⟩⟩)

lemma low_of_good {e : Finset α} (he : e ∈ K.edges) (hb : e ∉ bad K D) : ¬ D ≤ K.deg e := fun h =>
  hb (mem_union_left _ (mem_filter.mpr ⟨he, h⟩))

lemma label_aux {P0 P1 P2 P3 P4 P5 : Prop} [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] [Decidable P5] (h0 : ¬ P0)
    (r1 : (if P0 then 1 else 0) + (if P1 then 1 else 0) + (if P3 then 1 else 0) = 1)
    (r2 : (if P0 then 1 else 0) + (if P2 then 1 else 0) + (if P4 then 1 else 0) = 1)
    (r3 : (if P1 then 1 else 0) + (if P2 then 1 else 0) + (if P5 then 1 else 0) = 1)
    (r4 : (if P3 then 1 else 0) + (if P4 then 1 else 0) + (if P5 then 1 else 0) = 1) :
    P1 ∧ ¬ P2 ∨ ¬ P1 ∧ P2 := by
  by_cases q1 : P1 <;> by_cases q2 : P2 <;> by_cases q3 : P3 <;> by_cases q4 : P4 <;> by_cases q5 : P5 <;>
    simp [h0, q1, q2, q3, q4, q5] at *

/-- (d) The labels alternate round a good edge, so its degree is even. -/
lemma even_of_good {e : Finset α} (he : e ∈ K.edges) (hb : e ∉ bad K D) : Even (K.deg e) := by
  classical
  obtain ⟨x, b, hxb, rfl⟩ := card_eq_two.mp (edges_card he)
  have hlow := low_of_good he hb
  -- triangles at the edge whose second edge at `x` is high
  let Lx := K.tris.filter fun s => {x, b} ⊆ s ∧ ∃ y ∈ s, y ≠ x ∧ y ≠ b ∧ D ≤ K.deg {x, y}
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Lx)
    (t := K.facets.filter fun t => {x, b} ⊆ t) (fun s t => s ⊆ t)
  have a : ∀ s ∈ Lx, (bipartiteAbove (fun s t => s ⊆ t) (K.facets.filter fun t => {x, b} ⊆ t) s).card = 2 := by
    intro s hs
    obtain ⟨hs, hes, _⟩ := mem_filter.mp hs
    rw [← two' hs, bipartiteAbove, filter_filter]
    congr 1
    exact filter_congr fun t _ => ⟨fun h => h.2, fun h => ⟨hes.trans h, h⟩⟩
  have c : ∀ t ∈ K.facets.filter fun t => {x, b} ⊆ t,
      (bipartiteBelow (fun s t => s ⊆ t) Lx t).card = 1 := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨ht, het⟩ := ht
    have h4 := K.card4 t ht
    have hreg : ∀ s ⊆ t, s.card = 3 → numHigh K D s = 1 := fun s hs h3 => regular_of_good he hb ht het hs h3
    -- name the other two corners
    have : (t \ {x, b}).card = 2 := by rw [card_sdiff_of_subset het, h4, card_pair hxb]
    obtain ⟨y, y', hyy, hyt⟩ := card_eq_two.mp this
    have hy : y ∈ t \ {x, b} := by rw [hyt]; simp
    have hy' : y' ∈ t \ {x, b} := by rw [hyt]; simp
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hy hy'
    obtain ⟨hyt1, hyx, hyb⟩ := hy
    obtain ⟨hyt2, hyx', hyb'⟩ := hy'
    change y ≠ x at hyx; change y ≠ b at hyb; change y' ≠ x at hyx'; change y' ≠ b at hyb'
    have hx : x ∈ t := het (by simp)
    have hbt : b ∈ t := het (by simp)
    have htt : t = {x, b, y, y'} := by
      rw [← union_sdiff_of_subset het, hyt]
      ext; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have sub3 : ∀ p q r, p ∈ t → q ∈ t → r ∈ t → ({p, q, r} : Finset α) ⊆ t := by
      intro p q r h1 h2 h3 w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have r1 := hreg {x, b, y} (sub3 _ _ _ hx hbt hyt1) (card_eq_three.mpr ⟨_, _, _, hxb, hyx.symm, hyb.symm, rfl⟩)
    have r2 := hreg {x, b, y'} (sub3 _ _ _ hx hbt hyt2) (card_eq_three.mpr ⟨_, _, _, hxb, hyx'.symm, hyb'.symm, rfl⟩)
    have r3 := hreg {x, y, y'} (sub3 _ _ _ hx hyt1 hyt2) (card_eq_three.mpr ⟨_, _, _, hyx.symm, hyx'.symm, hyy, rfl⟩)
    have r4 := hreg {b, y, y'} (sub3 _ _ _ hbt hyt1 hyt2) (card_eq_three.mpr ⟨_, _, _, hyb.symm, hyb'.symm, hyy, rfl⟩)
    rw [numHigh_triple hxb hyx.symm hyb.symm] at r1
    rw [numHigh_triple hxb hyx'.symm hyb'.symm] at r2
    rw [numHigh_triple hyx.symm hyx'.symm hyy] at r3
    rw [numHigh_triple hyb.symm hyb'.symm hyy] at r4
    -- membership of the two triangles at the edge
    have mem : ∀ w, w ∈ t → w ≠ x → w ≠ b → (({x, b, w} : Finset α) ∈ Lx ↔ D ≤ K.deg {x, w}) := by
      intro w hw h1 h2
      have h3 : ({x, b, w} : Finset α).card = 3 := card_eq_three.mpr ⟨_, _, _, hxb, h1.symm, h2.symm, rfl⟩
      constructor
      · intro h
        obtain ⟨_, _, v, hv, hv1, hv2, hv3⟩ := mem_filter.mp h
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [absurd rfl hv1, absurd rfl hv2, hv3]
      · intro h
        exact mem_filter.mpr ⟨mem_tris.mpr ⟨t, ht, sub3 _ _ _ hx hbt hw, h3⟩, by intro v; simp; tauto,
          w, by simp, h1, h2, h⟩
    have m1 := mem y hyt1 hyx hyb
    have m2 := mem y' hyt2 hyx' hyb'
    have all : bipartiteBelow (fun s t => s ⊆ t) Lx t = Lx.filter fun s => s = {x, b, y} ∨ s = {x, b, y'} := by
      refine filter_congr fun s hs => ?_
      constructor
      · intro hst
        obtain ⟨hs, hes, _⟩ := mem_filter.mp hs
        rw [htt] at hst
        exact tris_at_edge hxb hyx.symm hyx'.symm hyb.symm hyb'.symm hst (tris_card hs) hes
      · rintro (rfl | rfl)
        exacts [sub3 _ _ _ hx hbt hyt1, sub3 _ _ _ hx hbt hyt2]
    rw [all, card_eq_one]
    have xy1 : D ≤ K.deg {x, y} ∧ ¬ D ≤ K.deg {x, y'} ∨ ¬ D ≤ K.deg {x, y} ∧ D ≤ K.deg {x, y'} := by
      exact label_aux hlow r1 r2 r3 r4
    rcases xy1 with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · refine ⟨{x, b, y}, ?_⟩
      ext s
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hs, rfl | rfl⟩
        · rfl
        · exact absurd (m2.mp hs) q2
      · rintro rfl; exact ⟨m1.mpr q1, Or.inl rfl⟩
    · refine ⟨{x, b, y'}, ?_⟩
      ext s
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hs, rfl | rfl⟩
        · exact absurd (m1.mp hs) q1
        · rfl
      · rintro rfl; exact ⟨m2.mpr q2, Or.inr rfl⟩
  rw [sum_congr rfl a, sum_congr rfl c, sum_const, sum_const] at h
  refine ⟨Lx.card, ?_⟩
  simp only [smul_eq_mul, mul_one] at h
  change (K.facets.filter fun t => {x, b} ⊆ t).card = _
  omega

/-- (e) A tetrahedron has at most four good edges. -/
lemma card_good_in_facet {t : Finset α} (ht : t ∈ K.facets) :
    ((K.edges \ bad K D).filter fun e => e ⊆ t).card ≤ 4 := by
  classical
  rcases ((K.edges \ bad K D).filter fun e => e ⊆ t).eq_empty_or_nonempty with h0 | ⟨e, he0⟩
  · rw [h0]; simp
  obtain ⟨he1, het⟩ := mem_filter.mp he0
  obtain ⟨he, hb⟩ := mem_sdiff.mp he1
  clear he0 he1
  have h4 := K.card4 t ht
  have hreg : ∀ s ⊆ t, s.card = 3 → numHigh K D s = 1 := fun s hs h3 => regular_of_good he hb ht het hs h3
  obtain ⟨x, b, y, y', h1, h2, h3, h4', h5, h6, rfl, rfl⟩ := exists_corners h4 het (edges_card he)
  have r1 := hreg {x, b, y} (by intro w; simp; tauto) (card_eq_three.mpr ⟨_, _, _, h1, h2, h4', rfl⟩)
  have r2 := hreg {b, y, y'} (by intro w; simp; tauto) (card_eq_three.mpr ⟨_, _, _, h4', h5, h6, rfl⟩)
  have r3 := hreg {x, y, y'} (by intro w; simp; tauto) (card_eq_three.mpr ⟨_, _, _, h2, h3, h6, rfl⟩)
  have hlow := low_of_good he hb
  rw [numHigh] at r1 r2 r3
  -- there are two high edges in the tetrahedron
  obtain ⟨p, hp⟩ := card_eq_one.mp r1
  obtain ⟨q, hq⟩ := card_eq_one.mp r2
  obtain ⟨r, hr⟩ := card_eq_one.mp r3
  have hp' : p ∈ (powersetCard 2 {x, b, y}).filter fun e => D ≤ K.deg e := by rw [hp]; simp
  have hq' : q ∈ (powersetCard 2 {b, y, y'}).filter fun e => D ≤ K.deg e := by rw [hq]; simp
  have hr' : r ∈ (powersetCard 2 {x, y, y'}).filter fun e => D ≤ K.deg e := by rw [hr]; simp
  rw [mem_filter, mem_powersetCard] at hp' hq' hr'
  have two : ∃ u v, u ≠ v ∧ (u ⊆ ({x, b, y, y'} : Finset α) ∧ u.card = 2 ∧ D ≤ K.deg u) ∧
      (v ⊆ ({x, b, y, y'} : Finset α) ∧ v.card = 2 ∧ D ≤ K.deg v) := by
    have s1 : ({x, b, y} : Finset α) ⊆ {x, b, y, y'} := by intro w; simp; tauto
    have s2 : ({b, y, y'} : Finset α) ⊆ {x, b, y, y'} := by intro w; simp; tauto
    have s3 : ({x, y, y'} : Finset α) ⊆ {x, b, y, y'} := by intro w; simp; tauto
    by_cases e1 : p = q
    · by_cases e2 : p = r
      · -- a pair inside all three triangles would be the single corner `y`
        exfalso
        have : p ⊆ {y} := by
          intro w hw
          have w1 := hp'.1.1 hw
          have w2 := hq'.1.1 (e1 ▸ hw)
          have w3 := hr'.1.1 (e2 ▸ hw)
          simp only [mem_insert, mem_singleton] at w1 w2 w3 ⊢
          rcases w1 with rfl | rfl | rfl
          · rcases w2 with h | h | h
            exacts [absurd h h1, absurd h h2, absurd h h3]
          · rcases w3 with h | h | h
            exacts [absurd h.symm h1, absurd h h4', absurd h h5]
          · rfl
        have := card_le_card this
        rw [hp'.1.2, card_singleton] at this
        omega
      · exact ⟨p, r, e2, ⟨hp'.1.1.trans s1, hp'.1.2, hp'.2⟩, ⟨hr'.1.1.trans s3, hr'.1.2, hr'.2⟩⟩
    · exact ⟨p, q, e1, ⟨hp'.1.1.trans s1, hp'.1.2, hp'.2⟩, ⟨hq'.1.1.trans s2, hq'.1.2, hq'.2⟩⟩
  obtain ⟨u, v, huv, ⟨u1, u2, u3⟩, v1, v2, v3⟩ := two
  have sub : ((K.edges \ bad K D).filter fun e => e ⊆ ({x, b, y, y'} : Finset α)) ⊆
      (({x, b, y, y'} : Finset α).powersetCard 2) \ {u, v} := by
    intro e he
    obtain ⟨he, het⟩ := mem_filter.mp he
    obtain ⟨he, hb⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨het, edges_card he⟩, fun h => ?_⟩
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    exacts [low_of_good he hb u3, low_of_good he hb v3]
  have h7 : ({u, v} : Finset (Finset α)) ⊆ ({x, b, y, y'} : Finset α).powersetCard 2 := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [mem_powersetCard.mpr ⟨u1, u2⟩, mem_powersetCard.mpr ⟨v1, v2⟩]
  have := card_le_card sub
  rw [card_sdiff_of_subset h7, card_powersetCard, h4, card_pair huv] at this
  exact this

/-- **L13**: `beta ≤ 27 T_D + 990 F/D`, written without division, for every surface with planar links and `F ≤ E`. -/
theorem beta_le (hP : K.PlanarLinks) (hFE : K.facets.card ≤ K.edges.card) (D : ℕ) :
    D * K.non4.card ≤ 27 * (D * (K.lowTris D).card) + 990 * K.facets.card := by
  classical
  set G := K.edges \ bad K D with hG
  have hGE : ∀ e ∈ G, e ∈ K.edges ∧ e ∉ bad K D := fun e he => mem_sdiff.mp he
  -- the sum of the degrees of the good edges
  have h1 : ∑ e ∈ G, K.deg e ≤ 4 * K.facets.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := G) (t := K.facets) (fun e t => e ⊆ t)
    have : ∑ e ∈ G, K.deg e = ∑ t ∈ K.facets, (bipartiteBelow (fun e t => e ⊆ t) G t).card := h
    rw [this]
    calc _ ≤ ∑ t ∈ K.facets, 4 := sum_le_sum fun t ht => card_good_in_facet ht
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ e ∈ G, (4 + if K.deg e ≠ 4 then 2 else 0) ≤ ∑ e ∈ G, K.deg e := by
    refine sum_le_sum fun e he => ?_
    obtain ⟨he, hb⟩ := hGE e he
    have h3 := three_le_deg he
    obtain ⟨m, hm⟩ := even_of_good he hb
    split_ifs <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul] at h2
  have h3 : K.edges.card ≤ G.card + (bad K D).card := by
    have := card_le_card (show K.edges ⊆ G ∪ bad K D by rw [hG, sdiff_union_self_eq_union]; exact subset_union_left)
    exact this.trans (card_union_le _ _)
  have h4 : K.non4.card ≤ (G.filter fun e => K.deg e ≠ 4).card + (bad K D).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro e he
    obtain ⟨he, h⟩ := mem_filter.mp he
    by_cases hb : e ∈ bad K D
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, hb⟩, h⟩)
  have h5 : K.non4.card ≤ 3 * (bad K D).card := by omega
  have h6 := card_bad_le' (D := D) hP
  have h7 := K.card_high D
  calc D * K.non4.card ≤ D * (3 * (9 * (K.lowTris D).card + 55 * (K.high D).card)) :=
        Nat.mul_le_mul_left _ (h5.trans (Nat.mul_le_mul_left 3 h6))
    _ = 27 * (D * (K.lowTris D).card) + 165 * (D * (K.high D).card) := by ring
    _ ≤ _ := by omega

end Surface
end Shapes
