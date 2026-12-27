import BelowSixth.Cone

/-!
# P707, step 2, part 3: the hole of a corner
Shapes with all edges present: number of tetrahedra, number of hole tetrahedra (`V - 4` at every corner), and the
summation over the triangles of the hole: an inner triangle is seen from two opposite sides, a border triangle once.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {u : V4}

open Classical in
/-- the hole tetrahedra at `v` -/
noncomputable def hole (X : Finset V5) (v : V5) : Finset (Finset V5) := (X.powersetCard 4).filter fun T => Beyond X T {v}

open Classical in
/-- the surface tetrahedra -/
noncomputable def tets (X : Finset V5) : Finset (Finset V5) := (X.powersetCard 4).filter fun T => IsFacet X T

lemma mem_hole {v : V5} {T : Finset V5} : T ∈ hole X v ↔ Beyond X T {v} := by
  classical
  unfold hole; rw [mem_filter, mem_powersetCard, and_iff_right_iff_imp]; exact fun h => ⟨h.1, h.2.1⟩

lemma mem_tets {T : Finset V5} : T ∈ tets X ↔ IsFacet X T := by
  classical
  unfold tets; rw [mem_filter, mem_powersetCard, and_iff_right_iff_imp]; exact fun h => ⟨h.1, h.2.1⟩

lemma surf_facets {hX : Config X} {h5 : 5 ≤ X.card} : (surf X hX h5).facets = tets X := by
  ext T; rw [mem_facets, mem_tets]

/-! ## All edges present -/

lemma AllEdges.erase (hX : Config X) (h6 : 6 ≤ X.card) (h : AllEdges X) {v : V5} (hv : v ∈ X) : AllEdges (X.erase v) := by
  intro a ha b hb hab
  obtain ⟨T, hT, h1, h2⟩ := h a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab
  obtain ⟨y, y0, y1⟩ := hX.sub_facet hT h1
  refine edge_of_form (hX.mono (erase_subset _ _)) (erase_card5 h6 hv) ?_ h2 y0 fun x hx => y1 x (mem_erase.mp hx).2
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact ha
  · rw [mem_singleton.mp hx]; exact hb

lemma AllEdges.verts (h : AllEdges X) (hX : Config X) (h5 : 5 ≤ X.card) : (surf X hX h5).verts = X := by
  apply subset_antisymm verts_subset
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_mem_ne (by omega : 1 < X.card) x
  obtain ⟨T, hT, h1, _⟩ := h x hx y hy hxy.symm
  exact Surface.mem_verts.mpr ⟨T, mem_facets.mpr hT, h1 (by simp)⟩

lemma AllEdges.edges (h : AllEdges X) (hX : Config X) (h5 : 5 ≤ X.card) :
    (surf X hX h5).edges = X.powersetCard 2 := by
  ext e
  rw [mem_edges_surf, mem_powersetCard]
  constructor
  · rintro ⟨t, ht, h1, h2⟩; exact ⟨h1.trans ht.1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    exact h a (h1 (by simp)) b (h1 (by simp)) hab

lemma choose_two (n : ℕ) : 2 * (n.choose 2 : ℤ) = (n : ℤ) ^ 2 - n := by
  have h1 : ((n.choose 2 : ℕ) : ℚ) = n * (n - 1) / 2 := Nat.cast_choose_two ℚ n
  have h2 : (2 : ℚ) * (n.choose 2 : ℕ) = (n : ℚ) ^ 2 - n := by rw [h1]; ring
  exact_mod_cast h2

/-- number of surface tetrahedra: `2F = n² - 3n` -/
lemma card_tets (h : AllEdges X) (hX : Config X) (h5 : 5 ≤ X.card) :
    2 * ((tets X).card : ℤ) = (X.card : ℤ) ^ 2 - 3 * X.card := by
  have e := euler hX h5
  rw [h.edges hX h5, h.verts hX h5, card_powersetCard, surf_facets] at e
  have := choose_two X.card
  have e' : ((X.card.choose 2 : ℕ) : ℤ) = (tets X).card + X.card := by exact_mod_cast e
  linarith

open Classical in
/-- number of surface tetrahedra at a corner -/
lemma card_star (h : AllEdges X) (hX : Config X) (h5 : 5 ≤ X.card) {v : V5} (hv : v ∈ X) :
    ((tets X).filter fun T => v ∈ T).card + 6 = 2 * X.card := by
  have ne : (star hX h5 {v}).Nonempty := by
    obtain ⟨y, hy, hxy⟩ := exists_mem_ne (by omega : 1 < X.card) v
    obtain ⟨T, hT, h1, _⟩ := h v hv y hy hxy.symm
    exact ⟨T, (mem_star hX h5).mpr ⟨hT, by simpa using h1 (by simp : v ∈ ({v, y} : Finset V5))⟩⟩
  have c := corner_count hX h5 ne
  have a : (nbrs hX h5 v) = X.erase v := by
    ext a
    unfold nbrs
    rw [mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨T, hT, h3, _⟩ := h v hv a h2 h1.symm
      exact ⟨h2, h1, T, (mem_star hX h5).mpr ⟨hT, h3⟩⟩
  have b : star hX h5 {v} = (tets X).filter fun T => v ∈ T := by
    ext T; rw [mem_star, mem_filter, mem_tets, singleton_subset_iff]
  rw [a, b, card_erase_of_mem hv] at c
  omega

/-! ## Facets of the smaller shape -/

lemma beyond_not_facet (h6 : 6 ≤ X.card) (hX : Config X) {T : Finset V5} {v : V5} (h : Beyond X T {v}) :
    ¬ IsFacet X T := by
  rintro ⟨h1, h2, y, y0, y1⟩
  obtain ⟨_, _, hv, z, z0, z1, z2⟩ := h
  have hv' := mem_sdiff.mp (hv (mem_singleton_self v))
  have a := y1 v hv'.1 hv'.2
  have b := z1 v (mem_singleton_self v)
  -- `y v • z - z v • y` vanishes on `T + v`, so it is zero
  have e := hX.form_ext (S := insert v T) (insert_subset hv'.1 h1) (by rw [card_insert_of_notMem hv'.2, h2])
    (y := y v • z - z v • y) (by
      intro w hw
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hw with rfl | hw
      · ring
      · rw [z0 w hw, y0 w hw]; ring)
  -- another corner
  obtain ⟨x, hx⟩ : (X \ insert v T).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (insert_subset hv'.1 h1), card_insert_of_notMem hv'.2, h2]; omega
  obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
  rw [mem_insert, not_or] at hx2
  have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l x) e
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
  have p := mul_pos a (z2 x hx1 hx2.2 (by simp [hx2.1]))
  have q := mul_neg_of_neg_of_pos b (y1 x hx1 hx2.2)
  linarith

section
variable (hX : Config X) {v : V5} (hv : v ∈ X)
include hX hv

/-- a function that vanishes on four corners is not zero at a fifth, unless it is zero -/
lemma ne_at (h6 : 6 ≤ X.card) {T : Finset V5} (hT : T ⊆ X.erase v) (h4 : T.card = 4) {y : V5 →ₗ[ℝ] ℝ} (y0 : ∀ x ∈ T, y x = 0)
    (y1 : ∀ x ∈ X.erase v, x ∉ T → 0 < y x) : y v ≠ 0 := by
  intro h
  have hvT : v ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
  have e := hX.form_ext (S := insert v T) (insert_subset hv (hT.trans (erase_subset _ _)))
    (by rw [card_insert_of_notMem hvT, h4]) (y := y) (by
      intro w hw; rcases mem_insert.mp hw with rfl | hw
      exacts [h, y0 w hw])
  obtain ⟨x, hx⟩ : (X.erase v \ T).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hT, card_erase_of_mem hv, h4]; omega
  have := y1 x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  rw [e] at this; exact lt_irrefl _ this

lemma facet_pos {T : Finset V5} (hT : T ⊆ X.erase v) (h4 : T.card = 4) {y : V5 →ₗ[ℝ] ℝ} (y0 : ∀ x ∈ T, y x = 0)
    (y1 : ∀ x ∈ X.erase v, x ∉ T → 0 < y x) (h : 0 < y v) : IsFacet X T :=
  ⟨hT.trans (erase_subset _ _), h4, y, y0, fun x hx hxT => by
    by_cases e : x = v
    · rw [e]; exact h
    · exact y1 x (mem_erase.mpr ⟨e, hx⟩) hxT⟩

lemma facet_neg {T : Finset V5} (hT : T ⊆ X.erase v) (h4 : T.card = 4) {y : V5 →ₗ[ℝ] ℝ} (y0 : ∀ x ∈ T, y x = 0)
    (y1 : ∀ x ∈ X.erase v, x ∉ T → 0 < y x) (h : y v < 0) : Beyond X T {v} := by
  refine ⟨hT.trans (erase_subset _ _), h4, ?_, y, y0, by simpa using h, fun x hx hxT hxv => ?_⟩
  · rw [singleton_subset_iff, mem_sdiff]; exact ⟨hv, fun h => (mem_erase.mp (hT h)).1 rfl⟩
  · exact y1 x (mem_erase.mpr ⟨by simpa using hxv, hx⟩) hxT

/-- the tetrahedra of the smaller shape: those of `X` without `v`, and the hole -/
lemma tets_erase (h6 : 6 ≤ X.card) {T : Finset V5} :
    T ∈ tets (X.erase v) ↔ (T ∈ tets X ∧ v ∉ T) ∨ T ∈ hole X v := by
  rw [mem_tets, mem_tets, mem_hole]
  constructor
  · rintro ⟨h1, h2, y, y0, y1⟩
    rcases lt_or_gt_of_ne (ne_at hX hv h6 h1 h2 y0 y1) with h | h
    · exact Or.inr (facet_neg hX hv h1 h2 y0 y1 h)
    · exact Or.inl ⟨facet_pos hX hv h1 h2 y0 y1 h, fun h => (mem_erase.mp (h1 h)).1 rfl⟩
  · rintro (⟨⟨h1, h2, y, y0, y1⟩, h3⟩ | ⟨h1, h2, h3, y, y0, _, y1⟩)
    · exact ⟨fun x hx => mem_erase.mpr ⟨fun e => h3 (e ▸ hx), h1 hx⟩, h2, y, y0, fun x hx => y1 x (mem_erase.mp hx).2⟩
    · rw [singleton_subset_iff, mem_sdiff] at h3
      exact ⟨fun x hx => mem_erase.mpr ⟨fun e => h3.2 (e ▸ hx), h1 hx⟩, h2, y, y0, fun x hx hxT =>
        y1 x (mem_erase.mp hx).2 hxT (by simpa using (mem_erase.mp hx).1)⟩

/-- **The hole has `V - 4` tetrahedra.** -/
lemma card_hole (h6 : 6 ≤ X.card) (hall : AllEdges X) : (hole X v).card + 4 = X.card := by
  classical
  have a := card_tets hall hX (by omega)
  have b := card_tets (hall.erase hX h6 hv) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv)
  have c := card_star hall hX (by omega) hv
  have d : tets (X.erase v) = ((tets X).filter fun T => ¬ v ∈ T) ∪ hole X v := by
    ext T; rw [tets_erase hX hv h6, mem_union, mem_filter]
  have e : Disjoint ((tets X).filter fun T => ¬ v ∈ T) (hole X v) := by
    rw [disjoint_left]; intro T h1 h2
    exact beyond_not_facet h6 hX (mem_hole.mp h2) (mem_tets.mp (mem_filter.mp h1).1)
  have f := card_filter_add_card_filter_not (s := tets X) (fun T => v ∈ T)
  rw [d, card_union_of_disjoint e, card_erase_of_mem hv] at b
  have g : ((X.card - 1 : ℕ) : ℤ) = X.card - 1 := by push_cast [show 1 ≤ X.card by omega]; ring
  rw [g] at b
  push_cast at b
  have c' : (((tets X).filter fun T => v ∈ T).card : ℤ) + 6 = 2 * X.card := by exact_mod_cast c
  have f' : (((tets X).filter fun T => v ∈ T).card : ℤ) + ((tets X).filter fun T => ¬ v ∈ T).card = (tets X).card := by
    exact_mod_cast f
  have : ((hole X v).card : ℤ) + 4 = X.card := by nlinarith
  exact_mod_cast this

open Classical in
/-- corners that make a hole tetrahedron with the triangle `τ` -/
noncomputable def caps (X : Finset V5) (v : V5) (τ : Finset V5) : Finset V5 :=
  (X.erase v \ τ).filter fun y => insert y τ ∈ hole X v

lemma caps_spec (h6 : 6 ≤ X.card) {τ : Finset V5} (hτ : τ ⊆ X.erase v) (h3 : τ.card = 3) :
    if insert v τ ∈ tets X then ∃ a ∈ X, a ∉ insert v τ ∧ caps X v τ = {a}
    else caps X v τ = ∅ ∨ ∃ a b, a ∈ X ∧ b ∈ X ∧ a ∉ insert v τ ∧ b ∉ insert v τ ∧ a ≠ b ∧ caps X v τ = {a, b} ∧
      dL (insert v τ) a * dL (insert v τ) b < 0 := by
  classical
  have hX' := hX.mono (erase_subset v X)
  have h5' := erase_card5 h6 hv
  have hvτ : v ∉ τ := fun h => (mem_erase.mp (hτ h)).1 rfl
  have hA : insert v τ ⊆ X := insert_subset hv (hτ.trans (erase_subset _ _))
  have cA : (insert v τ).card = 4 := by rw [card_insert_of_notMem hvτ, h3]
  by_cases hf : IsFace (X.erase v) τ
  swap
  · -- no tetrahedron of the smaller shape contains `τ`
    have h0 : insert v τ ∉ tets X := fun h => by
      obtain ⟨y, y0, y1⟩ := hX.sub_facet (mem_tets.mp h) (subset_insert v τ)
      exact hf ⟨hτ, h3, y, y0, fun x hx => y1 x (mem_erase.mp hx).2⟩
    rw [ite_eq_right h0]
    left
    rw [caps, filter_eq_empty_iff]
    intro y _ hh
    have := (tets_erase hX hv h6).mpr (Or.inr hh)
    exact hf ((mem_tets.mp this).face hX' (subset_insert _ _) h3)
  obtain ⟨p, q, hpq, hp, hq, h⟩ := facets_at_face hX' h5' hf
  have fp := ((h _).mpr (Or.inl rfl)).1
  have fq := ((h _).mpr (Or.inr rfl)).1
  obtain ⟨p1, p2⟩ := mem_sdiff.mp hp
  obtain ⟨q1, q2⟩ := mem_sdiff.mp hq
  obtain ⟨a1, a2, y, y0, y1⟩ := fp
  obtain ⟨b1, b2, z, z0, z1⟩ := fq
  have yq : 0 < y q := y1 q q1 (by simp [hpq.symm, q2])
  have zp : 0 < z p := z1 p p1 (by simp [hpq, p2])
  have yp : y p = 0 := y0 p (mem_insert_self _ _)
  have zq : z q = 0 := z0 q (mem_insert_self _ _)
  have pA : p ∉ insert v τ := by rw [mem_insert, not_or]; exact ⟨(mem_erase.mp p1).1, p2⟩
  have qA : q ∉ insert v τ := by rw [mem_insert, not_or]; exact ⟨(mem_erase.mp q1).1, q2⟩
  have pX := (mem_erase.mp p1).2
  have qX := (mem_erase.mp q1).2
  have capm : ∀ x, x ∈ caps X v τ ↔ (x = p ∧ y v < 0) ∨ (x = q ∧ z v < 0) := by
    intro x
    have np : insert p τ ∈ hole X v ↔ y v < 0 := by
      constructor
      · intro hh; by_contra hn
        exact beyond_not_facet h6 hX (mem_hole.mp hh) (facet_pos hX hv a1 a2 y0 y1
          (lt_of_le_of_ne (not_lt.mp hn) (ne_at hX hv h6 a1 a2 y0 y1).symm))
      · intro hn; exact mem_hole.mpr (facet_neg hX hv a1 a2 y0 y1 hn)
    have nq : insert q τ ∈ hole X v ↔ z v < 0 := by
      constructor
      · intro hh; by_contra hn
        exact beyond_not_facet h6 hX (mem_hole.mp hh) (facet_pos hX hv b1 b2 z0 z1
          (lt_of_le_of_ne (not_lt.mp hn) (ne_at hX hv h6 b1 b2 z0 z1).symm))
      · intro hn; exact mem_hole.mpr (facet_neg hX hv b1 b2 z0 z1 hn)
    rw [caps, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have hxτ := (mem_sdiff.mp h1).2
      have := (h _).mp ⟨mem_tets.mp ((tets_erase hX hv h6).mpr (Or.inr h2)), subset_insert _ _⟩
      have ins : ∀ {r}, r ∉ τ → insert x τ = insert r τ → x = r := fun {r} _ e => by
        have : x ∈ insert r τ := e ▸ mem_insert_self _ _
        exact (mem_insert.mp this).resolve_right hxτ
      rcases this with e | e
      · left; rw [e] at h2; exact ⟨ins p2 e, np.mp h2⟩
      · right; rw [e] at h2; exact ⟨ins q2 e, nq.mp h2⟩
    · rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
      · exact ⟨hp, np.mpr h1⟩
      · exact ⟨hq, nq.mpr h1⟩
  have yv := ne_at hX hv h6 a1 a2 y0 y1
  have zv := ne_at hX hv h6 b1 b2 z0 z1
  -- the function through `v + τ`
  let w : V5 →ₗ[ℝ] ℝ := z v • y - y v • z
  have w0 : ∀ x ∈ insert v τ, w x = 0 := by
    intro x hx
    simp only [w, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases mem_insert.mp hx with rfl | hx
    · ring
    · rw [y0 x (mem_insert_of_mem hx), z0 x (mem_insert_of_mem hx)]; ring
  have wp : w p = - (y v * z p) := by
    simp only [w, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, yp]; ring
  have wq : w q = z v * y q := by
    simp only [w, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, zq]; ring
  -- `w` and `dL` are proportional
  have dp := dL_ne hX hA cA pX pA
  have prop := dL_prop hX hA cA pX pA w0 q
  have opp : w p * w q < 0 → dL (insert v τ) p * dL (insert v τ) q < 0 := by
    intro hh
    have e : w p * w q * (dL (insert v τ) p) ^ 2 = (w p) ^ 2 * (dL (insert v τ) p * dL (insert v τ) q) := by
      linear_combination (w p * dL (insert v τ) p) * prop
    have l : w p * w q * (dL (insert v τ) p) ^ 2 < 0 := mul_neg_of_neg_of_pos hh (by positivity)
    rw [e] at l
    exact neg_of_mul_neg_right l (sq_nonneg _)
  -- when is `v + τ` a surface tetrahedron?
  have mixed : (y v < 0 ∧ 0 < z v) ∨ (0 < y v ∧ z v < 0) → IsFacet X (insert v τ) := by
    have gen : ∀ s : ℝ, (∀ x ∈ X, x ∉ insert v τ → 0 < s * w x) → IsFacet X (insert v τ) := fun s hs =>
      ⟨hA, cA, s • w, fun x hx => by simp [w0 x hx], fun x hx hxA => by simpa using hs x hx hxA⟩
    have nn : ∀ x ∈ X, x ∉ insert v τ → 0 ≤ y x ∧ 0 ≤ z x ∧ (0 < y x ∨ 0 < z x) := by
      intro x hx hxA
      rw [mem_insert, not_or] at hxA
      have hx' := mem_erase.mpr ⟨hxA.1, hx⟩
      by_cases e1 : x = p
      · rw [e1]; exact ⟨yp.ge, zp.le, Or.inr zp⟩
      by_cases e2 : x = q
      · rw [e2]; exact ⟨yq.le, zq.ge, Or.inl yq⟩
      have r1 := y1 x hx' (by simp [e1, hxA.2])
      have r2 := z1 x hx' (by simp [e2, hxA.2])
      exact ⟨r1.le, r2.le, Or.inl r1⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine gen 1 fun x hx hxA => ?_
      obtain ⟨n1, n2, n3⟩ := nn x hx hxA
      simp only [w, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, one_mul]
      rcases n3 with n3 | n3
      · nlinarith [mul_pos h2 n3, mul_nonneg (neg_nonneg.mpr h1.le) n2]
      · nlinarith [mul_nonneg h2.le n1, mul_pos (neg_pos.mpr h1) n3]
    · refine gen (-1) fun x hx hxA => ?_
      obtain ⟨n1, n2, n3⟩ := nn x hx hxA
      simp only [w, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases n3 with n3 | n3
      · nlinarith [mul_pos (neg_pos.mpr h2) n3, mul_nonneg h1.le n2]
      · nlinarith [mul_nonneg (neg_nonneg.mpr h2.le) n1, mul_pos h1 n3]
  split_ifs with ht
  · -- border triangle
    have ht := mem_tets.mp ht
    rcases lt_or_gt_of_ne yv with l1 | l1 <;> rcases lt_or_gt_of_ne zv with l2 | l2
    · -- both beyond: opposite sides, but `v + τ` is a surface tetrahedron
      exfalso
      have o := opp (by
        rw [wp, wq]
        nlinarith [mul_pos (mul_pos (neg_pos.mpr l1) zp) (mul_pos (neg_pos.mpr l2) yq)])
      obtain ⟨_, _, s, s0, s1⟩ := ht
      have e := dL_prop hX hA cA pX pA s0 q
      have sp := s1 p pX pA
      have sq := s1 q qX qA
      have : s q * (dL (insert v τ) p) ^ 2 = s p * (dL (insert v τ) p * dL (insert v τ) q) := by
        linear_combination (dL (insert v τ) p) * e
      have l : 0 < s q * (dL (insert v τ) p) ^ 2 := mul_pos sq (by positivity)
      rw [this] at l
      nlinarith [mul_neg_of_pos_of_neg sp o]
    · refine ⟨p, pX, pA, ?_⟩
      ext x; rw [capm, mem_singleton]; simp [l1, l2.not_gt]
    · refine ⟨q, qX, qA, ?_⟩
      ext x; rw [capm, mem_singleton]; simp [l1.not_gt, l2]
    · exfalso
      have g1 := facet_pos hX hv a1 a2 y0 y1 l1
      have g2 := facet_pos hX hv b1 b2 z0 z1 l2
      obtain ⟨p', q', _, _, _, h'⟩ := facets_at_face hX (by omega) (ht.face hX (subset_insert _ _) h3)
      have m1 := (h' _).mp ⟨ht, subset_insert _ _⟩
      have m2 := (h' _).mp ⟨g1, subset_insert _ _⟩
      have m3 := (h' _).mp ⟨g2, subset_insert _ _⟩
      have ne1 : insert v τ ≠ insert p τ := fun e => pA (e ▸ mem_insert_self _ _)
      have ne2 : insert v τ ≠ insert q τ := fun e => qA (e ▸ mem_insert_self _ _)
      have ne3 : insert p τ ≠ insert q τ := fun e => by
        have : p ∈ insert q τ := e ▸ mem_insert_self _ _
        exact (mem_insert.mp this).elim hpq p2
      rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases m3 with m3 | m3
      · exact ne1 (m1.trans m2.symm)
      · exact ne1 (m1.trans m2.symm)
      · exact ne2 (m1.trans m3.symm)
      · exact ne3 (m2.trans m3.symm)
      · exact ne3 (m2.trans m3.symm)
      · exact ne2 (m1.trans m3.symm)
      · exact ne1 (m1.trans m2.symm)
      · exact ne1 (m1.trans m2.symm)
  · have ht : ¬ IsFacet X (insert v τ) := fun h => ht (mem_tets.mpr h)
    rcases lt_or_gt_of_ne yv with l1 | l1 <;> rcases lt_or_gt_of_ne zv with l2 | l2
    · right
      refine ⟨p, q, pX, qX, pA, qA, hpq, ?_, opp ?_⟩
      · ext x; rw [capm, mem_insert, mem_singleton]; simp [l1, l2]
      · rw [wp, wq]
        nlinarith [mul_pos (mul_pos (neg_pos.mpr l1) zp) (mul_pos (neg_pos.mpr l2) yq)]
    · exact absurd (mixed (Or.inl ⟨l1, l2⟩)) ht
    · exact absurd (mixed (Or.inr ⟨l1, l2⟩)) ht
    · left
      rw [eq_empty_iff_forall_notMem]; intro x; rw [capm]; simp [l1.not_gt, l2.not_gt]

/-- sum over (hole tetrahedron, corner of it) = sum over (triangle, cap) -/
lemma sum_caps (h : Finset V5 → V5 → ℤ) : ∑ T ∈ hole X v, ∑ y ∈ T, h (T.erase y) y
    = ∑ τ ∈ (X.erase v).powersetCard 3, ∑ y ∈ caps X v τ, h τ y := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, y⟩ hp
    obtain ⟨h1, h2⟩ := mem_sigma.mp hp
    change T ∈ _ at h1
    change y ∈ T at h2
    obtain ⟨g1, g2, g3, _⟩ := mem_hole.mp h1
    have hvT : v ∉ T := (mem_sdiff.mp (g3 (mem_singleton_self v))).2
    have hTX : T ⊆ X.erase v := fun x hx => mem_erase.mpr ⟨fun e => hvT (e ▸ hx), g1 hx⟩
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hTX, by
      change (T.erase y).card = 3; rw [card_erase_of_mem h2, g2]⟩, ?_⟩
    change y ∈ caps X v (T.erase y)
    rw [caps, mem_filter, insert_erase h2]
    exact ⟨mem_sdiff.mpr ⟨hTX h2, notMem_erase _ _⟩, h1⟩
  · rintro ⟨τ, y⟩ hp
    obtain ⟨_, h2⟩ := mem_sigma.mp hp
    change y ∈ caps X v τ at h2
    exact mem_sigma.mpr ⟨(mem_filter.mp h2).2, mem_insert_self _ _⟩
  · rintro ⟨T, y⟩ hp
    have h2 : y ∈ T := (mem_sigma.mp hp).2
    simp only [insert_erase h2]
  · rintro ⟨τ, y⟩ hp
    have h2 : y ∈ caps X v τ := (mem_sigma.mp hp).2
    simp only [erase_insert (mem_sdiff.mp (mem_filter.mp h2).1).2]
  · rintro ⟨T, y⟩ _; rfl

open Classical in
/-- **Summation over the triangles of the hole.**  `h τ y` depends on a triangle and a corner that shows a side. -/
lemma hole_sum' (h6 : 6 ≤ X.card) (h : Finset V5 → V5 → ℤ) (g : Finset V5 → ℤ) (κ : ℤ)
    (h1 : ∀ A ∈ tets X, v ∈ A → ∀ y ∈ X, y ∉ A → h (A.erase v) y = g A)
    (h2 : ∀ τ ⊆ X.erase v, τ.card = 3 → ∀ a ∈ X, ∀ b ∈ X, a ∉ insert v τ → b ∉ insert v τ →
      dL (insert v τ) a * dL (insert v τ) b < 0 → h τ a + h τ b = κ) :
    2 * ∑ T ∈ hole X v, ∑ y ∈ T, h (T.erase y) y
      = 2 * ∑ A ∈ (tets X).filter (fun A => v ∈ A), g A
        + κ * (4 * (hole X v).card - ((tets X).filter fun A => v ∈ A).card) := by
  have each : ∀ τ ∈ (X.erase v).powersetCard 3, 2 * ∑ y ∈ caps X v τ, h τ y
      = κ * (∑ y ∈ caps X v τ, 1) + if insert v τ ∈ tets X then 2 * g (insert v τ) - κ else 0 := by
    intro τ hτ
    obtain ⟨t1, t2⟩ := mem_powersetCard.mp hτ
    have hvτ : v ∉ τ := fun h => (mem_erase.mp (t1 h)).1 rfl
    have := caps_spec hX hv h6 t1 t2
    split_ifs at this ⊢ with ht
    · obtain ⟨a, a1, a2, a3⟩ := this
      have := h1 _ ht (mem_insert_self _ _) a a1 a2
      rw [erase_insert hvτ] at this
      rw [a3, sum_singleton, sum_singleton, this]; ring
    · rcases this with e | ⟨a, b, a1, b1, a2, b2, hab, e, o⟩
      · rw [e]; simp
      · rw [e, sum_pair hab, sum_pair hab, h2 τ t1 t2 a a1 b b1 a2 b2 o]; ring
  have s1 := sum_congr rfl each
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_caps hX hv h, ← sum_caps hX hv (fun _ _ => 1)] at s1
  have s2 : ∑ T ∈ hole X v, ∑ y ∈ T, (1 : ℤ) = 4 * (hole X v).card := by
    rw [sum_congr rfl fun T hT => by rw [sum_const, (mem_hole.mp hT).2.1]]
    simp [mul_comm]
  have s3 : ∑ τ ∈ (X.erase v).powersetCard 3, (if insert v τ ∈ tets X then 2 * g (insert v τ) - κ else 0)
      = ∑ A ∈ (tets X).filter (fun A => v ∈ A), (2 * g A - κ) := by
    rw [← sum_filter]
    refine sum_bij' (fun τ _ => insert v τ) (fun A _ => A.erase v) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ; exact mem_filter.mpr ⟨(mem_filter.mp hτ).2, mem_insert_self _ _⟩
    · intro A hA
      obtain ⟨g1, g2⟩ := mem_filter.mp hA
      have := mem_tets.mp g1
      rw [mem_filter, mem_powersetCard, insert_erase g2, card_erase_of_mem g2, this.2.1]
      exact ⟨⟨erase_subset_erase _ this.1, rfl⟩, g1⟩
    · intro τ hτ
      have := (mem_powersetCard.mp (mem_filter.mp hτ).1).1
      exact erase_insert fun h => (mem_erase.mp (this h)).1 rfl
    · intro A hA; exact insert_erase (mem_filter.mp hA).2
    · intro τ _; rfl
  rw [s2, s3, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at s1
  rw [s1]; ring

end

end Shapes.P707
