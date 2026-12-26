import BelowSixth.Count
import LeanShapes.Indep

/-!
# P707, step 2, part 5: the degree identity for shapes with all edges present (Theorem C of P692)
`24 d + 5 q + 3 numBad + 2 Σ def = 4 n² - 14 n`; consequence: few negative tetrahedra, few hole pairs without
pattern (5) or (1), small `numBad`.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {u : V4}

/-- positive surface tetrahedron -/
def PosT (X : Finset V5) (C : V5 → V4) (A : Finset V5) : Prop := ∀ x ∈ X, x ∉ A → 0 < lam C A x

open Classical in
noncomputable def sgT (X : Finset V5) (C : V5 → V4) (A : Finset V5) : ℤ := if PosT X C A then 1 else -1

lemma posT_iff (hX : Config X) {A : Finset V5} (hA : IsFacet X A) {x : V5} (hx : x ∈ X) (hxA : x ∉ A) :
    PosT X C A ↔ 0 < lam C A x :=
  ⟨fun h => h x hx hxA, fun h _ hy hyA => (lam_same (facet_side hX hA hx hxA hy hyA)).mp h⟩

lemma facet_other {A : Finset V5} (h5 : 5 ≤ X.card) (hA : IsFacet X A) : ∃ x ∈ X, x ∉ A := by
  obtain ⟨x, hx⟩ : (X \ A).Nonempty := by rw [← card_pos, card_sdiff_of_subset hA.1, hA.2.1]; omega
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩

lemma sign_mul_pos {a b : ℝ} (h : 0 < b) : SignType.sign (a * b) = SignType.sign a := by
  rw [sign_mul, sign_pos h, mul_one]

open Classical in
/-- the degree as a sum over surface tetrahedra -/
lemma deg_set (hX : Config X) (h5 : 5 ≤ X.card) (g : GenU X C u) :
    shapeDegree X hX h5 C u = ∑ A ∈ tets X, sgT X C A * if ∀ j ∈ A, 0 < co C A u j then 1 else 0 := by
  unfold shapeDegree Surface.degree
  rw [surf_facets]
  refine sum_congr rfl fun A hA => ?_
  have hA := mem_tets.mp hA
  have h4 := hA.2.1
  have e : Surface.cs (en A) = A := by unfold Surface.cs; rw [Surface.cs_eq_image, en_img h4]
  have q := Surface.Qset_eq (o := orient X hX h5) (C := C) (z := u) (en_inj h4)
  rw [e] at q
  rw [q]; unfold Surface.Q
  have n0 := d4_ne g.g4 hA.1 h4
  obtain ⟨x, hx, hxA⟩ := facet_other h5 hA
  have hA' : IsFacet X {en A 0, en A 1, en A 2, en A 3} := by rwa [Surface.cs_eq_image, en_img h4]
  have hxA' : x ∉ ({en A 0, en A 1, en A 2, en A 3} : Finset V5) := by rwa [Surface.cs_eq_image, en_img h4]
  have s1 : SignType.sign (D5 ![en A 0, en A 1, en A 2, en A 3, ∑ x ∈ X, x]) = SignType.sign (dL A x) := by
    have := D5_facet hX h5 hA' x
    have p := (nf_spec hX h5 hA').2.1 x hx hxA'
    rw [dL_eq]; unfold d5
    generalize nf X {en A 0, en A 1, en A 2, en A 3} x = N at *
    rw [this, sign_mul_pos p]
  rw [orient_val, s1]
  have c : Covers (C (en A 0)) (C (en A 1)) (C (en A 2)) (C (en A 3)) u ↔ ∀ j ∈ A, 0 < co C A u j := by
    have r := co_rep (u := u) h4 n0
    rw [sum_en h4] at r
    rw [covers_iff' n0 r]
    constructor
    · rintro ⟨a, b, c, d⟩ j hj
      obtain ⟨i, rfl⟩ := en_ex h4 hj
      fin_cases i <;> assumption
    · intro h; exact ⟨h _ (en_mem h4 _), h _ (en_mem h4 _), h _ (en_mem h4 _), h _ (en_mem h4 _)⟩
  have s2 : (SignType.sign (dL A x) : ℤ) * SignType.sign (d4 C A) = sgT X C A := by
    unfold sgT
    rw [posT_iff hX hA hx hxA, ← SignType.coe_mul, ← sign_mul]
    change (SignType.sign (lam C A x) : ℤ) = _
    split_ifs with h
    · rw [sign_pos h]; rfl
    · rw [sign_neg (lt_of_le_of_ne (not_lt.mp h) (lam_ne hX g.g4 hA.1 h4 hx hxA))]; rfl
  unfold cov
  rw [if_congr c rfl rfl, ← s2]
  split_ifs
  · rw [mul_one]; rfl
  · rw [mul_zero, mul_zero]

lemma co_neg {T : Finset V5} (h4 : T.card = 4) (h0 : d4 C T ≠ 0) {j : V5} (hj : j ∈ T) :
    co C T (-u) j = - co C T u j := by
  refine co_uniq (a := fun j => - co C T u j) h4 h0 ?_ hj
  conv_lhs => rw [co_rep (u := u) h4 h0]
  rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by rw [neg_smul]

lemma GenU.neg (g : GenU X C u) : GenU X C (-u) :=
  ⟨g.g4, fun a ha b hb c hc h1 h2 h3 => by rw [D_neg1]; exact neg_ne_zero.mpr (g.gu a ha b hb c hc h1 h2 h3)⟩

open Classical in
/-- cones modulo one corner, for `u` and `-u`, at one tetrahedron -/
lemma four_cones {A : Finset V5} (h4 : A.card = 4) {f : V5 → ℝ} (h0 : ∀ j ∈ A, f j ≠ 0) :
    ∑ v ∈ A, ((if ∀ j ∈ A.erase v, 0 < f j then (1 : ℤ) else 0) + if ∀ j ∈ A.erase v, 0 < - f j then 1 else 0)
      = 4 * (if ∀ j ∈ A, 0 < f j then 1 else 0) + 4 * (if ∀ j ∈ A, 0 < - f j then 1 else 0)
        + if ∏ j ∈ A, f j < 0 then 1 else 0 := by
  obtain ⟨a, b, c, d, h1, h2, h3, h7, h5, h6, rfl⟩ := card_eq_four.mp h4
  have na := h0 a (by simp)
  have nb := h0 b (by simp)
  have nc := h0 c (by simp)
  have nd := h0 d (by simp)
  have ea : ({a, b, c, d} : Finset V5).erase a = {b, c, d} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have eb : ({a, b, c, d} : Finset V5).erase b = {a, c, d} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have ec : ({a, b, c, d} : Finset V5).erase c = {a, b, d} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have ed : ({a, b, c, d} : Finset V5).erase d = {a, b, c} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have m1 : a ∉ ({b, c, d} : Finset V5) := by simp [h1, h2, h3]
  have m2 : b ∉ ({c, d} : Finset V5) := by simp [h7, h5]
  have m3 : c ∉ ({d} : Finset V5) := by simp [h6]
  rw [sum_insert m1, sum_insert m2, sum_insert m3, sum_singleton, ea, eb, ec, ed,
    prod_insert m1, prod_insert m2, prod_insert m3, prod_singleton]
  simp only [forall_mem_insert, mem_singleton, forall_eq, neg_pos]
  rcases lt_or_gt_of_ne na with ha | ha <;> rcases lt_or_gt_of_ne nb with hb | hb <;>
    rcases lt_or_gt_of_ne nc with hc | hc <;> rcases lt_or_gt_of_ne nd with hd | hd <;>
    simp only [mneg, mnegn, mpos, mposn, ha, hb, hc, hd, ha.not_gt, hb.not_gt, hc.not_gt, hd.not_gt, and_true, true_and, and_false,
      false_and, ite_true, ite_false] <;> norm_num

open Classical in
/-- all four faces at `v` positive: 1; all four negative: -1; else 0 -/
noncomputable def kapT (C : V5 → V4) (v : V5) (T : Finset V5) : ℤ :=
  (if ∀ y ∈ T, 0 < lam C (insert v (T.erase y)) y then 1 else 0)
    - if ∀ y ∈ T, lam C (insert v (T.erase y)) y < 0 then 1 else 0

lemma sgn_of (r : ℝ) (h : r ≠ 0) : (SignType.sign r : ℤ) = if 0 < r then 1 else -1 := by
  split_ifs with k
  · rw [sign_pos k]; rfl
  · rw [sign_neg (lt_of_le_of_ne (not_lt.mp k) h)]; rfl

open Classical in
/-- cone counts modulo `v` at one hole tetrahedron -/
lemma cone_count (hX : Config X) (g : GenU X C u) {v : V5} {T : Finset V5} (hT : T ∈ hole X v) :
    ∑ y ∈ T, (if 0 < lam C (insert v (T.erase y)) y then (1 : ℤ) else -1) *
      (if ∀ j ∈ T.erase y, 0 < co C (insert v (T.erase y)) u j then 1 else 0) = kapT C v T := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
  obtain ⟨c, hc⟩ := exists_rep g a5 a4
  have hT0 : Nonempty T := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega); exact ⟨⟨x, hx⟩⟩
  let δ : T → ℝ := fun y => lam C (insert v (T.erase y.1)) y.1
  let c' : T → ℝ := fun y => c y.1
  have c4 : ∀ y ∈ T, (insert v (T.erase y)).card = 4 := fun y hy => by
    rw [← a6 y hy, card_erase_of_mem (mem_insert_of_mem hy), a4]
  have sX : ∀ y ∈ T, insert v (T.erase y) ⊆ X := fun y hy => by rw [← a6 y hy]; exact (erase_subset _ _).trans a5
  have yn : ∀ y ∈ T, y ∉ insert v (T.erase y) := fun y hy => by rw [← a6 y hy]; exact notMem_erase _ _
  have hδ : ∀ i, δ i ≠ 0 := fun i => lam_ne hX g.g4 (sX i i.2) (c4 i i.2) (a5 (mem_insert_of_mem i.2)) (yn i i.2)
  have face : ∀ i j : T, j ≠ i → co C (insert v (T.erase i.1)) u j.1 = c' j - c' i / δ i * δ j := by
    intro i j hij
    have hj : j.1 ∈ (insert v T).erase i.1 :=
      mem_erase.mpr ⟨fun e => hij (Subtype.ext e), mem_insert_of_mem j.2⟩
    have := co_face hX g a5 a4 hc (mem_insert_of_mem i.2) hj
    rw [a6 i i.2, a6 j j.2] at this; exact this
  have hne : ∀ i j, j ≠ i → c' j - c' i / δ i * δ j ≠ 0 := fun i j hij => by
    rw [← face i j hij]
    exact co_ne g (sX i i.2) (c4 i i.2) (mem_insert_of_mem (mem_erase.mpr ⟨fun e => hij (Subtype.ext e), j.2⟩))
  have p := pencil_count hδ hne
  rw [← sum_coe_sort]
  have l : ∑ i : T, (if 0 < lam C (insert v (T.erase i.1)) i.1 then (1 : ℤ) else -1) *
      (if ∀ j ∈ T.erase i.1, 0 < co C (insert v (T.erase i.1)) u j then 1 else 0)
      = ∑ i, (SignType.sign (δ i) : ℤ) * (if PC δ c' i then 1 else 0) := by
    refine sum_congr rfl fun i _ => ?_
    rw [sgn_of _ (hδ i)]
    have : (∀ j ∈ T.erase i.1, 0 < co C (insert v (T.erase i.1)) u j) ↔ PC δ c' i := by
      constructor
      · intro h j hj; rw [← face i j hj]
        exact h j.1 (mem_erase.mpr ⟨fun e => hj (Subtype.ext e), j.2⟩)
      · intro h j hj
        obtain ⟨h1, h2⟩ := mem_erase.mp hj
        have := h ⟨j, h2⟩ (fun e => h1 (congrArg Subtype.val e))
        rwa [← face i ⟨j, h2⟩ (fun e => h1 (congrArg Subtype.val e))] at this
    rw [if_congr this rfl rfl]
  rw [l, p]
  unfold kap kapT
  have e1 : (∀ i, 0 < δ i) ↔ ∀ y ∈ T, 0 < lam C (insert v (T.erase y)) y :=
    ⟨fun h y hy => h ⟨y, hy⟩, fun h i => h i.1 i.2⟩
  have e2 : (∀ i, δ i < 0) ↔ ∀ y ∈ T, lam C (insert v (T.erase y)) y < 0 :=
    ⟨fun h y hy => h ⟨y, hy⟩, fun h i => h i.1 i.2⟩
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]

open Classical in
/-- number of positive faces of `v + T` that contain `v` -/
noncomputable def posAt (C : V5 → V4) (v : V5) (T : Finset V5) : ℕ :=
  (T.filter fun y => 0 < lam C (insert v (T.erase y)) y).card

/-- pattern (5) or (1) -/
def Pat (C : V5 → V4) (v : V5) (T : Finset V5) : Prop := Pat5 C (insert v T) ∨ ∃ x ∈ T, Pat1 C (insert v T) x

open Classical in
lemma posSet_insert {v : V5} {T : Finset V5} (hT : T ∈ hole X v) : posSet C (insert v T) =
      if 0 < lam C T v then insert v (T.filter fun y => 0 < lam C (insert v (T.erase y)) y)
        else T.filter fun y => 0 < lam C (insert v (T.erase y)) y := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
  rw [posSet_eq a4, filter_insert, erase_insert a1]
  have : T.filter (fun i => 0 < lam C ((insert v T).erase i) i) = T.filter fun y => 0 < lam C (insert v (T.erase y)) y :=
    filter_congr fun y hy => by rw [a6 y hy]
  rw [this]

/-- the defect of a hole pair -/
noncomputable def dfc (C : V5 → V4) (v : V5) (T : Finset V5) : ℤ := posAt C v T - 1 - 3 * kapT C v T

open Classical in
/-- a hole pair without pattern (5) or (1) has a positive defect or an even number of positive faces -/
lemma pat_dfc (hX : Config X) (g : Gen4 X C) {v : V5} {T : Finset V5} (hT : T ∈ hole X v) :
    0 ≤ dfc C v T ∧ (if Pat C v T then (0 : ℤ) else 1) ≤ dfc C v T
      + if ¬ Odd (posSet C (insert v T)).card then 1 else 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
  have hs := posSet_insert (C := C) hT
  set F := T.filter fun y => 0 < lam C (insert v (T.erase y)) y with hF
  have hFT : F ⊆ T := filter_subset _ _
  have hvF : v ∉ F := fun h => a1 (hFT h)
  have ne : ∀ y ∈ T, lam C (insert v (T.erase y)) y ≠ 0 := fun y hy => by
    rw [← a6 y hy]
    exact lam_ne hX g ((erase_subset _ _).trans a5) (by rw [card_erase_of_mem (mem_insert_of_mem hy), a4])
      (a5 (mem_insert_of_mem hy)) (notMem_erase _ _)
  have k1 : (∀ y ∈ T, 0 < lam C (insert v (T.erase y)) y) ↔ F.card = 4 := by
    rw [← a3]
    constructor
    · intro h; rw [hF, filter_true_of_mem h]
    · intro h y hy
      have := eq_of_subset_of_card_le hFT h.ge
      rw [← this] at hy; exact (mem_filter.mp hy).2
  have k2 : (∀ y ∈ T, lam C (insert v (T.erase y)) y < 0) ↔ F.card = 0 := by
    rw [card_eq_zero, hF, filter_eq_empty_iff]
    exact ⟨fun h y hy => (h y hy).not_gt, fun h y hy => lt_of_le_of_ne (not_lt.mp (h hy)) (ne y hy)⟩
  have kp : kapT C v T = (if F.card = 4 then 1 else 0) - if F.card = 0 then 1 else 0 := by
    unfold kapT; rw [if_congr k1 rfl rfl, if_congr k2 rfl rfl]
  have pa : posAt C v T = F.card := rfl
  have hF4 : F.card ≤ 4 := a3 ▸ card_le_card hFT
  -- patterns
  have p5 : 0 < lam C T v → F.card = 4 → Pat C v T := fun h1 h2 => by
    left; unfold Pat5; rw [hs, ite_eq_left h1, eq_of_subset_of_card_le hFT (by rw [a3, h2])]
  have p1 : ¬ 0 < lam C T v → F.card = 1 → Pat C v T := fun h1 h2 => by
    obtain ⟨x, hx⟩ := card_eq_one.mp h2
    exact Or.inr ⟨x, hFT (by rw [hx]; exact mem_singleton_self x), by unfold Pat1; rw [hs, ite_eq_right h1, hx]⟩
  have cs : (posSet C (insert v T)).card = F.card + if 0 < lam C T v then 1 else 0 := by
    rw [hs]; split_ifs
    · rw [card_insert_of_notMem hvF]
    · rfl
  have hP : (if Pat C v T then (0 : ℤ) else 1) ≤ 1 := by split_ifs <;> norm_num
  have hO : ∀ m : ℕ, 0 ≤ if ¬ Odd m then (1 : ℤ) else 0 := fun m => by split_ifs <;> norm_num
  unfold dfc
  rw [cs]
  clear hs hvF k1 k2
  clear_value F
  generalize F.card = m at *
  by_cases h : 0 < lam C T v
  · rw [ite_eq_left h]
    have p5 := p5 h
    interval_cases m
    · have k : kapT C v T = -1 := kp.trans (by decide)
      rw [k, pa]; have := hO (0 + 1); constructor <;> push_cast <;> linarith
    · have k : kapT C v T = 0 := kp.trans (by decide)
      rw [k, pa, ite_eq_left (show ¬ Odd (1 + 1) by decide)]; constructor <;> push_cast <;> linarith
    · have k : kapT C v T = 0 := kp.trans (by decide)
      rw [k, pa]; have := hO (2 + 1); constructor <;> push_cast <;> linarith
    · have k : kapT C v T = 0 := kp.trans (by decide)
      rw [k, pa]; have := hO (3 + 1); constructor <;> push_cast <;> linarith
    · have k : kapT C v T = 1 := kp.trans (by decide)
      rw [k, pa, ite_eq_left (p5 rfl)]; have := hO (4 + 1); constructor <;> push_cast <;> linarith
  · rw [ite_eq_right h]
    have p1 := p1 h
    interval_cases m
    · have k : kapT C v T = -1 := kp.trans (by decide)
      rw [k, pa]; have := hO (0 + 0); constructor <;> push_cast <;> linarith
    · have k : kapT C v T = 0 := kp.trans (by decide)
      rw [k, pa, ite_eq_left (p1 rfl)]; have := hO (1 + 0); constructor <;> push_cast <;> linarith
    · have k : kapT C v T = 0 := kp.trans (by decide)
      rw [k, pa]; have := hO (2 + 0); constructor <;> push_cast <;> linarith
    · have k : kapT C v T = 0 := kp.trans (by decide)
      rw [k, pa]; have := hO (3 + 0); constructor <;> push_cast <;> linarith
    · have k : kapT C v T = 1 := kp.trans (by decide)
      rw [k, pa, ite_eq_left (show ¬ Odd (4 + 0) by decide)]; constructor <;> push_cast <;> linarith

open Classical in
/-- number of negative surface tetrahedra -/
noncomputable def numNeg (X : Finset V5) (C : V5 → V4) : ℕ := ((tets X).filter fun A => ¬ PosT X C A).card

section
variable (hX : Config X) (h6 : 6 ≤ X.card) (hall : AllEdges X)
include hX h6 hall

open Classical in
/-- one corner: cones modulo `v` over the star = sum of `kapT` over the hole -/
lemma cone_star (g : GenU X C u) {v : V5} (hv : v ∈ X) :
    ∑ A ∈ (tets X).filter (fun A => v ∈ A), sgT X C A * (if ∀ j ∈ A.erase v, 0 < co C A u j then 1 else 0)
      = ∑ T ∈ hole X v, kapT C v T := by
  have hs := hole_sum' hX hv h6 (fun τ y => (if 0 < lam C (insert v τ) y then (1 : ℤ) else -1) *
      (if ∀ j ∈ τ, 0 < co C (insert v τ) u j then 1 else 0))
    (fun A => sgT X C A * (if ∀ j ∈ A.erase v, 0 < co C A u j then 1 else 0)) 0
    (fun A hA hvA y hy hyA => by
      unfold sgT
      simp only [insert_erase hvA, posT_iff hX (mem_tets.mp hA) hy hyA])
    (fun τ hτ h3 a ha b hb haA hbA o => by
      have hvτ : v ∉ τ := fun h => (mem_erase.mp (hτ h)).1 rfl
      have := lam_opp g.g4 (insert_subset hv (hτ.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hvτ, h3]) o
      by_cases h : 0 < lam C (insert v τ) b <;> simp only [this, h, not_true, not_false_eq_true, ite_true, ite_false] <;> ring)
  rw [zero_mul, add_zero, sum_congr rfl fun T hT => cone_count hX g hT] at hs
  linarith

open Classical in
/-- one corner: positive faces -/
lemma pos_star (g : Gen4 X C) {v : V5} (hv : v ∈ X) :
    2 * ∑ T ∈ hole X v, (posAt C v T : ℤ) = 2 * (((tets X).filter fun A => v ∈ A).filter fun A => PosT X C A).card
      + (4 * (hole X v).card - ((tets X).filter fun A => v ∈ A).card) := by
  have hs := hole_sum' hX hv h6 (fun τ y => if 0 < lam C (insert v τ) y then (1 : ℤ) else 0)
    (fun A => if PosT X C A then 1 else 0) 1
    (fun A hA hvA y hy hyA => by simp only [insert_erase hvA, posT_iff hX (mem_tets.mp hA) hy hyA])
    (fun τ hτ h3 a ha b hb haA hbA o => by
      have hvτ : v ∉ τ := fun h => (mem_erase.mp (hτ h)).1 rfl
      have := lam_opp g (insert_subset hv (hτ.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hvτ, h3]) o
      by_cases h : 0 < lam C (insert v τ) b <;> simp [this, h])
  have e : ∀ T, (posAt C v T : ℤ) = ∑ y ∈ T, if 0 < lam C (insert v (T.erase y)) y then (1 : ℤ) else 0 := fun T => by
    unfold posAt; rw [card_filter]; push_cast; rfl
  rw [sum_congr rfl fun T _ => e T, hs, one_mul, card_filter (fun A => PosT X C A)]
  push_cast; rfl

omit hX h6 hall in
open Classical in
/-- every surface tetrahedron has four corners -/
lemma sum_corners (f : Finset V5 → V5 → ℤ) :
    ∑ v ∈ X, ∑ A ∈ (tets X).filter (fun A => v ∈ A), f A v = ∑ A ∈ tets X, ∑ v ∈ A, f A v := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  rw [← sum_filter]
  congr 1
  ext v; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_tets.mp hA).1 h, h⟩⟩

open Classical in
/-- **The degree identity** (P692, Theorem C, for shapes with all edges present). -/
theorem degree_identity (g : GenU X C u) (hgen : General X C u) (h5 : 5 ≤ X.card) :
    24 * shapeDegree X hX h5 C u + 5 * numNeg X C + 3 * numBad X C u + 2 * ∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T
      = 4 * (X.card : ℤ) ^ 2 - 14 * X.card := by
  have hgen' : General X C (-u) := by
    intro a b c d h
    obtain ⟨h0, h1, h2, h3, h4⟩ := hgen a b c d h
    exact ⟨h0, by rw [D_neg1]; exact neg_ne_zero.mpr h1, by rw [D_neg2]; exact neg_ne_zero.mpr h2,
      by rw [D_neg3]; exact neg_ne_zero.mpr h3, by rw [D_neg4]; exact neg_ne_zero.mpr h4⟩
  have dd := shapeDegree_indep hX h5 hgen' hgen
  set d := shapeDegree X hX h5 C u with hd
  set S := ∑ v ∈ X, ∑ T ∈ hole X v, kapT C v T with hS
  -- the two directions
  have s1 := sum_congr rfl fun v hv => cone_star hX h6 hall g (v := v) hv
  have s2 := sum_congr rfl fun v hv => cone_star hX h6 hall g.neg (v := v) hv
  rw [sum_corners (fun A v => sgT X C A * (if ∀ j ∈ A.erase v, 0 < co C A u j then 1 else 0))] at s1
  rw [sum_corners (fun A v => sgT X C A * (if ∀ j ∈ A.erase v, 0 < co C A (-u) j then 1 else 0))] at s2
  have s3 : 4 * d + 4 * d + ((numBad X C u : ℤ) - numNeg X C) = 2 * S := by
    have e : ∀ A ∈ tets X, (∑ v ∈ A, sgT X C A * (if ∀ j ∈ A.erase v, 0 < co C A u j then 1 else 0))
        + (∑ v ∈ A, sgT X C A * (if ∀ j ∈ A.erase v, 0 < co C A (-u) j then 1 else 0))
        = 4 * (sgT X C A * if ∀ j ∈ A, 0 < co C A u j then 1 else 0)
          + 4 * (sgT X C A * if ∀ j ∈ A, 0 < co C A (-u) j then 1 else 0)
          + ((if BadT X C u A then 1 else 0) - if ¬ PosT X C A then 1 else 0) := by
      intro A hA
      have hA := mem_tets.mp hA
      have n0 := d4_ne g.g4 hA.1 hA.2.1
      have c0 : ∀ j ∈ A, co C A u j ≠ 0 := fun j hj => co_ne g hA.1 hA.2.1 hj
      have f := four_cones hA.2.1 c0
      rw [← sum_add_distrib]
      have r1 : ∀ v ∈ A, (∀ j ∈ A.erase v, 0 < co C A (-u) j) ↔ ∀ j ∈ A.erase v, 0 < - co C A u j := fun v _ =>
        forall₂_congr fun j hj => by rw [co_neg hA.2.1 n0 (mem_erase.mp hj).2]
      have r2 : (∀ j ∈ A, 0 < co C A (-u) j) ↔ ∀ j ∈ A, 0 < - co C A u j :=
        forall₂_congr fun j hj => by rw [co_neg hA.2.1 n0 hj]
      rw [sum_congr rfl fun v hv => by rw [if_congr (r1 v hv) rfl rfl, ← mul_add], ← mul_sum, f, if_congr r2 rfl rfl]
      obtain ⟨x, hx, hxA⟩ := facet_other h5 hA
      have b := badT_iff (C := C) (u := u) hX hA hx hxA
      have p := posT_iff (C := C) hX hA hx hxA
      have ln := lam_ne hX g.g4 hA.1 hA.2.1 hx hxA
      have pn : ∏ j ∈ A, co C A u j ≠ 0 := prod_ne_zero_iff.mpr c0
      have key : sgT X C A * (if ∏ j ∈ A, co C A u j < 0 then 1 else 0)
          = (if BadT X C u A then 1 else 0) - if ¬ PosT X C A then 1 else 0 := by
        unfold sgT
        rw [if_congr b rfl rfl]
        unfold Bad
        rcases lt_or_gt_of_ne ln with l | l
        · have np : ¬ PosT X C A := fun h => (p.mp h).not_gt l
          simp only [np, mnegn l, ite_false, not_false_eq_true, ite_true]
          rcases lt_or_gt_of_ne pn with q | q <;> simp [q, q.not_gt]
        · have np : PosT X C A := p.mpr l
          simp only [np, mneg l, ite_true, not_true, ite_false]; ring
      rw [← key]; ring
    have := sum_congr rfl e
    rw [sum_add_distrib, s1, s2, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← deg_set hX h5 g, ← deg_set hX h5 g.neg, dd] at this
    unfold numBad numNeg
    rw [card_filter, card_filter]; push_cast
    linarith
  -- positive faces
  have t1 := sum_congr rfl fun v hv => pos_star hX h6 hall g.g4 (v := v) hv
  have hc : ∀ v ∈ X, (4 * ((hole X v).card : ℤ) - ((tets X).filter fun A => v ∈ A).card) = 2 * X.card - 10 := by
    intro v hv
    have a := card_hole hX hv h6 hall
    have b := card_star hall hX h5 hv
    omega
  rw [← mul_sum, sum_add_distrib, sum_congr rfl hc, ← mul_sum] at t1
  have t2 : ∑ v ∈ X, ((((tets X).filter fun A => v ∈ A).filter fun A => PosT X C A).card : ℤ)
      = 4 * ((tets X).card - numNeg X C) := by
    have a : ∀ v ∈ X, ((((tets X).filter fun A => v ∈ A).filter fun A => PosT X C A).card : ℤ)
        = ∑ A ∈ (tets X).filter (fun A => v ∈ A), if PosT X C A then 1 else 0 := fun v _ => by
      rw [card_filter]; push_cast; rfl
    rw [sum_congr rfl a, sum_corners (fun A _ => if PosT X C A then (1 : ℤ) else 0)]
    have b : ∀ A ∈ tets X, (∑ v ∈ A, if PosT X C A then (1 : ℤ) else 0) = 4 * (1 - if ¬ PosT X C A then 1 else 0) := by
      intro A hA
      rw [sum_const, (mem_tets.mp hA).2.1]; by_cases h : PosT X C A <;> simp [h]
    rw [sum_congr rfl b, ← mul_sum, sum_sub_distrib]
    unfold numNeg; rw [card_filter]; push_cast; simp
  have t3 : ∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T
      = ∑ v ∈ X, ∑ T ∈ hole X v, (posAt C v T : ℤ) - X.card * (X.card - 4) - 3 * S := by
    unfold dfc
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    have : ∑ v ∈ X, ((hole X v).card : ℤ) = X.card * (X.card - 4) := by
      rw [sum_congr rfl fun v hv => by
        have a := card_hole hX hv h6 hall
        have : ((hole X v).card : ℤ) = X.card - 4 := by omega
        exact this]
      rw [sum_const, nsmul_eq_mul]
    rw [this]
  have t4 := card_tets hall hX h5
  rw [t2, sum_const, nsmul_eq_mul] at t1
  rw [t3]
  linear_combination 3 * s3 + t1 + 4 * t4

end

end Shapes.P707
