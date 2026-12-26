import BelowSixth.HoleSum

/-!
# P707, step 2, part 4: removing one corner
`numBad` = number of surface tetrahedra at which the product rule with `u` fails.  Exact identity at every corner:
`numBad X = numBad (X - v) + (hole pairs at v with an even number of positive faces) + 1`.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {u : V4}

lemma mpos {a b : ℝ} (h : 0 < a) : 0 < a * b ↔ 0 < b := mul_pos_iff_of_pos_left h
lemma mposn {a b : ℝ} (h : a < 0) : 0 < a * b ↔ b < 0 :=
  ⟨fun k => by by_contra hb; nlinarith [not_lt.mp hb], fun k => mul_pos_of_neg_of_neg h k⟩
lemma mneg {a b : ℝ} (h : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun k => by by_contra hb; nlinarith [not_lt.mp hb], fun k => mul_neg_of_pos_of_neg h k⟩
lemma mnegn {a b : ℝ} (h : a < 0) : a * b < 0 ↔ 0 < b :=
  ⟨fun k => by by_contra hb; nlinarith [not_lt.mp hb], fun k => mul_neg_of_neg_of_pos h k⟩

lemma facet_side (hX : Config X) {T : Finset V5} (hT : IsFacet X T) {x y : V5} (hx : x ∈ X) (hxT : x ∉ T) (hy : y ∈ X)
    (hyT : y ∉ T) : 0 < dL T x * dL T y := by
  obtain ⟨h1, h2, z, z0, z1⟩ := hT
  have e := dL_prop hX h1 h2 hx hxT z0 y
  have p1 := z1 x hx hxT
  have p2 := z1 y hy hyT
  have ne := dL_ne hX h1 h2 hx hxT
  have : z y * dL T x ^ 2 = z x * (dL T x * dL T y) := by linear_combination dL T x * e
  have l : 0 < z y * dL T x ^ 2 := by positivity
  rw [this] at l
  exact (mpos p1).mp l

lemma beyond_side (hX : Config X) {T B : Finset V5} (hT : Beyond X T B) {x y : V5} (hx : x ∈ B) (hy : y ∈ X) (hyT : y ∉ T)
    (hyB : y ∉ B) : dL T x * dL T y < 0 := by
  obtain ⟨h1, h2, h3, z, z0, z1, z2⟩ := hT
  obtain ⟨hxX, hxT⟩ := mem_sdiff.mp (h3 hx)
  have e := dL_prop hX h1 h2 hxX hxT z0 y
  have p1 := z1 x hx
  have p2 := z2 y hy hyT hyB
  have ne := dL_ne hX h1 h2 hxX hxT
  have : z y * dL T x ^ 2 = z x * (dL T x * dL T y) := by linear_combination dL T x * e
  have l : 0 < z y * dL T x ^ 2 := by positivity
  rw [this] at l
  by_contra hh
  nlinarith [mul_nonneg (neg_nonneg.mpr p1.le) (not_lt.mp hh)]

/-- two corners on the same side see the same sign -/
lemma lam_same {T : Finset V5} {x y : V5} (h : 0 < dL T x * dL T y) : 0 < lam C T x ↔ 0 < lam C T y := by
  unfold lam
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [mpos a, mpos b]
  · rw [mposn a, mposn b]

lemma bad_same {T : Finset V5} {x y : V5} (h : 0 < dL T x * dL T y) : Bad C u T x ↔ Bad C u T y := by
  unfold Bad lam
  rw [mul_assoc, mul_assoc]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [mneg a, mneg b]
  · rw [mnegn a, mnegn b]

lemma lam_opp (g : Gen4 X C) {T : Finset V5} (hT : T ⊆ X) (h4 : T.card = 4) {x y : V5} (h : dL T x * dL T y < 0) :
    0 < lam C T x ↔ ¬ 0 < lam C T y := by
  have ne := d4_ne g hT h4
  unfold lam
  rcases mul_neg_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [mpos a, mposn b, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h ne.symm⟩
  · rw [mposn a, mpos b, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h ne⟩

lemma bad_opp (g : GenU X C u) {T : Finset V5} (hT : T ⊆ X) (h4 : T.card = 4) {x y : V5} (h : dL T x * dL T y < 0) :
    Bad C u T x ↔ ¬ Bad C u T y := by
  have ne : d4 C T * ∏ j ∈ T, co C T u j ≠ 0 :=
    mul_ne_zero (d4_ne g.g4 hT h4) (prod_ne_zero_iff.mpr fun j hj => co_ne g hT h4 hj)
  unfold Bad lam
  rw [mul_assoc, mul_assoc]
  rcases mul_neg_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [mneg a, mnegn b, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h ne⟩
  · rw [mnegn a, mneg b, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h ne.symm⟩

/-- the product rule with `u` fails at the surface tetrahedron `T` -/
def BadT (X : Finset V5) (C : V5 → V4) (u : V4) (T : Finset V5) : Prop := ∃ x ∈ X, x ∉ T ∧ Bad C u T x

lemma badT_iff (hX : Config X) {T : Finset V5} (hT : IsFacet X T) {x : V5} (hx : x ∈ X) (hxT : x ∉ T) :
    BadT X C u T ↔ Bad C u T x :=
  ⟨fun ⟨_, h1, h2, h3⟩ => (bad_same (facet_side hX hT h1 h2 hx hxT)).mp h3, fun h => ⟨x, hx, hxT, h⟩⟩

open Classical in
noncomputable def numBad (X : Finset V5) (C : V5 → V4) (u : V4) : ℕ := ((tets X).filter fun T => BadT X C u T).card

open Classical in
/-- hole tetrahedra at `v` for which the simplex `v + T` has an even number of positive faces -/
noncomputable def evenAt (X : Finset V5) (C : V5 → V4) (v : V5) : ℕ :=
  ((hole X v).filter fun T => ¬ Odd (posSet C (insert v T)).card).card

lemma posSet_eq {S : Finset V5} (h5 : S.card = 5) [DecidablePred fun i => 0 < lam C (S.erase i) i] :
    posSet C S = S.filter fun i => 0 < lam C (S.erase i) i := by
  classical
  unfold posSet
  ext i; simp only [mem_filter, and_congr_right_iff]
  exact fun hi => pos_iff (by rw [card_erase_of_mem hi, h5]) i

lemma hole_facts {v : V5} {T : Finset V5} (hT : T ∈ hole X v) : v ∉ T ∧ T ⊆ X.erase v ∧ T.card = 4 ∧
    (insert v T).card = 5 ∧ insert v T ⊆ X ∧ ∀ y ∈ T, (insert v T).erase y = insert v (T.erase y) := by
  obtain ⟨h1, h2, h3, _⟩ := mem_hole.mp hT
  obtain ⟨h4, h5⟩ := mem_sdiff.mp (h3 (mem_singleton_self v))
  refine ⟨h5, fun x hx => mem_erase.mpr ⟨fun e => h5 (e ▸ hx), h1 hx⟩, h2, by rw [card_insert_of_notMem h5, h2],
    insert_subset h4 h1, fun y hy => erase_insert_of_ne fun e => h5 (e ▸ hy)⟩

section
variable (hX : Config X) (h6 : 6 ≤ X.card) (hall : AllEdges X) (g : GenU X C u) {v : V5} (hv : v ∈ X)
include hX h6 hall g hv

open Classical in
/-- **The identity at one corner.** -/
theorem numBad_erase : numBad X C u = numBad (X.erase v) C u + evenAt X C v + 1 := by
  have hs := hole_sum' hX hv h6 (fun τ y => if Bad C u (insert v τ) y then 1 else 0)
    (fun A => if BadT X C u A then 1 else 0) 1
    (fun A hA hvA y hy hyA => by
      simp only [insert_erase hvA, badT_iff hX (mem_tets.mp hA) hy hyA])
    (fun τ hτ h3 a ha b hb haA hbA o => by
      have hvτ : v ∉ τ := fun h => (mem_erase.mp (hτ h)).1 rfl
      have := bad_opp g (insert_subset hv (hτ.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hvτ, h3]) o
      by_cases h : Bad C u (insert v τ) b <;> simp [this, h])
  -- the faces of one simplex
  have one : ∀ T ∈ hole X v, (∑ y ∈ T, if Bad C u (insert v (T.erase y)) y then (1 : ℤ) else 0)
      + (if Bad C u T v then 1 else 0) = 2 + if ¬ Odd (posSet C (insert v T)).card then 1 else 0 := by
    intro T hT
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
    have b := bad_faces hX g a5 a4
    rw [card_filter, sum_insert a1, erase_insert a1, sum_congr rfl fun y hy => by rw [a6 y hy], ← posSet_eq a4] at b
    have b' : ((if Bad C u T v then 1 else 0 : ℕ) + ∑ y ∈ T, (if Bad C u (insert v (T.erase y)) y then 1 else 0 : ℕ) : ℤ)
        = ((if Odd (posSet C (insert v T)).card then 2 else 3 : ℕ) : ℤ) := by exact_mod_cast b
    push_cast at b'
    rw [add_comm, b']
    by_cases o : Odd (posSet C (insert v T)).card <;> simp [o]
  have s1 := sum_congr rfl one
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at s1
  -- bad in the hole
  have s2 : (∑ T ∈ hole X v, if Bad C u T v then (1 : ℤ) else 0)
      = (hole X v).card - ((hole X v).filter fun T => BadT (X.erase v) C u T).card := by
    have : ∀ T ∈ hole X v, (if Bad C u T v then (1 : ℤ) else 0) = 1 - if BadT (X.erase v) C u T then 1 else 0 := by
      intro T hT
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
      have ht := (tets_erase hX hv h6).mpr (Or.inr hT)
      obtain ⟨x, hx⟩ : (X.erase v \ T).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset a2, card_erase_of_mem hv, a3]; omega
      obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
      rw [badT_iff (hX.mono (erase_subset _ _)) (mem_tets.mp ht) x1 x2]
      have o := beyond_side hX (mem_hole.mp hT) (mem_singleton_self v) (mem_erase.mp x1).2 x2
        (by simpa using (mem_erase.mp x1).1)
      have := bad_opp g (a2.trans (erase_subset _ _)) a3 o
      by_cases h : Bad C u T x <;> simp [this, h]
    rw [sum_congr rfl this, sum_sub_distrib, card_filter]; simp
  have s3 : (∑ T ∈ hole X v, if ¬ Odd (posSet C (insert v T)).card then (1 : ℤ) else 0) = evenAt X C v := by
    unfold evenAt; rw [card_filter]; push_cast; rfl
  have s4 : ∑ A ∈ (tets X).filter (fun A => v ∈ A), (if BadT X C u A then (1 : ℤ) else 0)
      = (((tets X).filter fun A => v ∈ A).filter fun A => BadT X C u A).card := by rw [card_filter]; push_cast; rfl
  have c1 := card_hole hX hv h6 hall
  have c2 := card_star hall hX (by omega) hv
  -- split the two counts
  have t1 : numBad X C u = (((tets X).filter fun A => v ∈ A).filter fun A => BadT X C u A).card
      + (((tets X).filter fun A => ¬ v ∈ A).filter fun A => BadT X C u A).card := by
    unfold numBad
    rw [← card_filter_add_card_filter_not (s := (tets X).filter fun T => BadT X C u T) (fun T => v ∈ T), filter_comm]
    congr 2; rw [filter_comm]
  have t2 : numBad (X.erase v) C u = (((tets X).filter fun A => ¬ v ∈ A).filter fun A => BadT X C u A).card
      + ((hole X v).filter fun T => BadT (X.erase v) C u T).card := by
    unfold numBad
    rw [← card_union_of_disjoint]
    · congr 1; ext T
      rw [mem_union, mem_filter, mem_filter, mem_filter, mem_filter, tets_erase hX hv h6, or_and_right]
      refine or_congr_left ?_
      constructor
      · rintro ⟨h1, x, h2, h3, h4⟩; exact ⟨h1, x, (mem_erase.mp h2).2, h3, h4⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have ht := (tets_erase hX hv h6).mpr (Or.inl h1)
        obtain ⟨x, hx⟩ : (X.erase v \ T).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset (mem_tets.mp ht).1, card_erase_of_mem hv, (mem_tets.mp ht).2.1]; omega
        obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
        exact ⟨x, x1, x2, (badT_iff hX (mem_tets.mp h1.1) (mem_erase.mp x1).2 x2).mp h2⟩
    · rw [disjoint_left]; intro T h1 h2
      exact beyond_not_facet h6 hX (mem_hole.mp (mem_filter.mp h2).1) (mem_tets.mp (mem_filter.mp (mem_filter.mp h1).1).1)
  rw [s2, s3] at s1
  rw [s4] at hs
  have c1' : ((hole X v).card : ℤ) + 4 = X.card := by exact_mod_cast c1
  have c2' : (((tets X).filter fun A => v ∈ A).card : ℤ) + 6 = 2 * X.card := by exact_mod_cast c2
  have : (numBad X C u : ℤ) = numBad (X.erase v) C u + evenAt X C v + 1 := by
    rw [t1, t2]; push_cast; linarith
  exact_mod_cast this

end

end Shapes.P707
