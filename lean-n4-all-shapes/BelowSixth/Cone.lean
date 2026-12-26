import BelowSixth.Signs

/-!
# P707, step 2, part 2: a direction `u` written in the four image vectors of a tetrahedron
`bad`: the product rule fails for the tetrahedron and `u`.  Among the five faces of a simplex the product rule with `u`
fails for exactly 2 faces if the number of positive faces is odd, and for exactly 3 if it is even.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

/-- corners and `u` in general position -/
structure GenU (X : Finset V5) (C : V5 → V4) (u : V4) : Prop where
  g4 : Gen4 X C
  gu : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → D u (C a) (C b) (C c) ≠ 0

/-- the four coefficients of `u` with respect to `a, b, c, d` (times the determinant) -/
noncomputable def cf (a b c d u : V4) : Fin 4 → ℝ := ![D u b c d, D a u c d, D a b u d, D a b c u]

open Classical in
/-- the coefficient of `C j` when `u` is written in the image vectors of the corners of `T` -/
noncomputable def co (C : V5 → V4) (T : Finset V5) (u : V4) (j : V5) : ℝ :=
  if h : ∃ i, en T i = j then
    cf (C (en T 0)) (C (en T 1)) (C (en T 2)) (C (en T 3)) u h.choose / d4 C T else 0

variable {X : Finset V5} {C : V5 → V4} {u : V4}

lemma co_en {T : Finset V5} (h : T.card = 4) (i : Fin 4) :
    co C T u (en T i) = cf (C (en T 0)) (C (en T 1)) (C (en T 2)) (C (en T 3)) u i / d4 C T := by
  have hh : ∃ k, en T k = en T i := ⟨i, rfl⟩
  unfold co; rw [dif_pos hh, en_inj h hh.choose_spec]

lemma sum_en {M : Type*} [AddCommMonoid M] {T : Finset V5} (h : T.card = 4) (f : V5 → M) :
    ∑ j ∈ T, f j = f (en T 0) + f (en T 1) + f (en T 2) + f (en T 3) := by
  have : ∑ j ∈ univ.image (en T), f j = ∑ i, f (en T i) := sum_image fun a _ b _ e => en_inj h e
  rw [en_img h] at this
  rw [this, Fin.sum_univ_four]

lemma d4_ne (g : Gen4 X C) {T : Finset V5} (hT : T ⊆ X) (h : T.card = 4) : d4 C T ≠ 0 := by
  have i := en_inj h
  exact g _ (hT (en_mem h 0)) _ (hT (en_mem h 1)) _ (hT (en_mem h 2)) _ (hT (en_mem h 3)) (i.ne (by decide))
    (i.ne (by decide)) (i.ne (by decide)) (i.ne (by decide)) (i.ne (by decide)) (i.ne (by decide))

lemma co_uniq {T : Finset V5} (h : T.card = 4) (h0 : d4 C T ≠ 0) {a : V5 → ℝ} (hu : u = ∑ j ∈ T, a j • C j)
    {j : V5} (hj : j ∈ T) : co C T u j = a j := by
  obtain ⟨i, rfl⟩ := en_ex h hj
  rw [sum_en h] at hu
  rw [co_en h, div_eq_iff h0]
  fin_cases i
  exacts [coef0 hu, coef1 hu, coef2 hu, coef3 hu]

lemma co_rep {T : Finset V5} (h : T.card = 4) (h0 : d4 C T ≠ 0) : u = ∑ j ∈ T, co C T u j • C j := by
  obtain ⟨c0, c1, c2, c3, hu⟩ := exists_coef h0 u
  have key : ∀ i, co C T u (en T i) = ![c0, c1, c2, c3] i := by
    intro i
    rw [co_en h, div_eq_iff h0]
    fin_cases i
    exacts [coef0 hu, coef1 hu, coef2 hu, coef3 hu]
  rw [sum_en h, key 0, key 1, key 2, key 3]; exact hu

lemma co_ne (g : GenU X C u) {T : Finset V5} (hT : T ⊆ X) (h : T.card = 4) {j : V5} (hj : j ∈ T) : co C T u j ≠ 0 := by
  obtain ⟨i, rfl⟩ := en_ex h hj
  have inj := en_inj h
  have m := fun k => hT (en_mem h k)
  rw [co_en h]
  refine div_ne_zero ?_ (d4_ne g.g4 hT h)
  have G : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → D u (C (en T i)) (C (en T j)) (C (en T k)) ≠ 0 :=
    fun i j k h1 h2 h3 => g.gu _ (m i) _ (m j) _ (m k) (inj.ne h1) (inj.ne h2) (inj.ne h3)
  fin_cases i
  · exact G 1 2 3 (by decide) (by decide) (by decide)
  · change D _ u _ _ ≠ 0
    rw [D_swap12]; exact neg_ne_zero.mpr (G 0 2 3 (by decide) (by decide) (by decide))
  · change D _ _ u _ ≠ 0
    rw [D_swap23, D_swap12, neg_neg]; exact G 0 1 3 (by decide) (by decide) (by decide)
  · change D _ _ _ u ≠ 0
    rw [D_swap34, D_swap23, D_swap12, neg_neg]; exact neg_ne_zero.mpr (G 0 1 2 (by decide) (by decide) (by decide))

lemma lam_ne (hX : Config X) (g : Gen4 X C) {T : Finset V5} (hT : T ⊆ X) (h : T.card = 4) {x : V5} (hx : x ∈ X)
    (hxT : x ∉ T) : lam C T x ≠ 0 := mul_ne_zero (dL_ne hX hT h hx hxT) (d4_ne g hT h)

/-- the product rule with `u` fails for the tetrahedron `T`, seen from `x` -/
def Bad (C : V5 → V4) (u : V4) (T : Finset V5) (x : V5) : Prop := lam C T x * ∏ j ∈ T, co C T u j < 0

/-- coefficients of `u` in a face of a simplex, from any representation of `u` in all five vectors -/
lemma co_face (hX : Config X) (g : GenU X C u) {S : Finset V5} (hS : S ⊆ X) (h5 : S.card = 5) {c : V5 → ℝ}
    (hc : u = ∑ j ∈ S, c j • C j) {i : V5} (hi : i ∈ S) {j : V5} (hj : j ∈ S.erase i) :
    co C (S.erase i) u j = c j - c i / lam C (S.erase i) i * lam C (S.erase j) j := by
  classical
  have h4 : (S.erase i).card = 4 := by rw [card_erase_of_mem hi, h5]
  have hs := (erase_subset i S).trans hS
  have hne : lam C (S.erase i) i ≠ 0 := lam_ne hX g.g4 hs h4 (hS hi) (notMem_erase _ _)
  refine co_uniq (a := fun j => c j - c i / lam C (S.erase i) i * lam C (S.erase j) j) h4 (d4_ne g.g4 hs h4) ?_ hj
  have d := dep (C := C) h5
  have e : u = ∑ j ∈ S, (c j - c i / lam C (S.erase i) i * lam C (S.erase j) j) • C j := by
    simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum]
    rw [d, smul_zero, sub_zero]; exact hc
  rw [← add_sum_erase _ _ hi, div_mul_cancel₀ _ hne, sub_self, zero_smul, zero_add] at e
  exact e

lemma exists_rep (g : GenU X C u) {S : Finset V5} (hS : S ⊆ X) (h5 : S.card = 5) :
    ∃ c : V5 → ℝ, u = ∑ j ∈ S, c j • C j := by
  classical
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h4 : (S.erase i).card = 4 := by rw [card_erase_of_mem hi, h5]
  have hs := (erase_subset i S).trans hS
  refine ⟨fun j => if j = i then 0 else co C (S.erase i) u j, ?_⟩
  rw [← add_sum_erase _ _ hi]
  beta_reduce
  rw [ite_eq_left rfl, zero_smul, zero_add]
  refine (co_rep h4 (d4_ne g.g4 hs h4)).trans (sum_congr rfl fun j hj => ?_)
  rw [ite_eq_right (mem_erase.mp hj).1]

/-- five different real numbers: exactly two of them have an odd number of smaller ones, and three an even number -/
lemma ranks {S : Finset V5} (h5 : S.card = 5) {r : V5 → ℝ} (hr : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a ≠ r b) :
    (S.filter fun i => Odd (S.filter fun j => r j < r i).card).card = 2 := by
  classical
  let k : V5 → ℕ := fun i => (S.filter fun j => r j < r i).card
  have lt : ∀ a ∈ S, ∀ b ∈ S, r a < r b → k a < k b := by
    intro a ha b hb hab
    refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp hx; exact mem_filter.mpr ⟨h1, h2.trans hab⟩
    · exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨ha, hab⟩))).2
  have inj : Set.InjOn k S := by
    intro a ha b hb e
    by_contra hne
    rcases lt_or_gt_of_ne (hr a ha b hb hne) with h | h
    · exact (lt a ha b hb h).ne e
    · exact (lt b hb a ha h).ne e.symm
  have im : S.image k = range 5 := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
      rw [mem_range, ← h5]
      refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
      exact lt_irrefl _ (mem_filter.mp (h ha)).2
    · rw [card_image_of_injOn inj, h5, card_range]
  have : ((S.filter fun i => Odd (k i)).image k) = (range 5).filter Odd := by
    rw [← im]; ext n; simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨a, h1, rfl⟩, h2⟩
    · rintro ⟨⟨a, h1, rfl⟩, h2⟩; exact ⟨a, ⟨h1, h2⟩, rfl⟩
  have h := congrArg card this
  rw [card_image_of_injOn (inj.mono fun x hx => (mem_filter.mp hx).1)] at h
  exact h.trans (by decide)

lemma prod_neg_iff {S : Finset V5} {f : V5 → ℝ} (h : ∀ i ∈ S, f i ≠ 0) :
    ∏ i ∈ S, f i < 0 ↔ Odd (S.filter fun i => f i < 0).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ih := ih fun i hi => h i (mem_insert_of_mem hi)
    have h0 : ∏ i ∈ S, f i ≠ 0 := prod_ne_zero_iff.mpr fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert ha, filter_insert]
    rcases lt_or_gt_of_ne (h a (mem_insert_self _ _)) with hl | hl
    · rw [ite_eq_left hl, card_insert_of_notMem (by simp [ha]), Nat.odd_add_one, ← ih, mul_neg_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h1⟩) h2 <;> linarith
      · intro h1; exact Or.inr ⟨hl, lt_of_le_of_ne (not_lt.mp h1) h0.symm⟩
    · rw [ite_eq_right hl.not_gt, ← ih, mul_neg_iff]
      constructor
      · rintro (⟨_, h1⟩ | ⟨h1, _⟩)
        · exact h1
        · linarith
      · exact fun h1 => Or.inl ⟨hl, h1⟩

open Classical in
/-- **The faces of one simplex.**  The product rule with `u` fails for 2 faces if the number of positive faces is odd,
for 3 faces if it is even. -/
lemma bad_faces (hX : Config X) (g : GenU X C u) {S : Finset V5} (hS : S ⊆ X) (h5 : S.card = 5) :
    (S.filter fun i => Bad C u (S.erase i) i).card
      = if Odd (S.filter fun i => 0 < lam C (S.erase i) i).card then 2 else 3 := by
  obtain ⟨c, hc⟩ := exists_rep g hS h5
  set δ : V5 → ℝ := fun i => lam C (S.erase i) i with hδ
  have h4 : ∀ i ∈ S, (S.erase i).card = 4 := fun i hi => by rw [card_erase_of_mem hi, h5]
  have hs : ∀ i, S.erase i ⊆ X := fun i => (erase_subset i S).trans hS
  have d0 : ∀ i ∈ S, δ i ≠ 0 := fun i hi => lam_ne hX g.g4 (hs i) (h4 i hi) (hS hi) (notMem_erase _ _)
  let r : V5 → ℝ := fun i => c i / δ i
  have face : ∀ i ∈ S, ∀ j ∈ S.erase i, co C (S.erase i) u j = δ j * (r j - r i) := by
    intro i hi j hj
    rw [co_face hX g hS h5 hc hi hj]
    have := d0 j (mem_erase.mp hj).2
    change c j - c i / δ i * δ j = δ j * (c j / δ j - c i / δ i)
    field_simp
  have rne : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a ≠ r b := by
    intro a ha b hb hab e
    have := co_ne g (hs b) (h4 b hb) (mem_erase.mpr ⟨hab, ha⟩)
    rw [face b hb a (mem_erase.mpr ⟨hab, ha⟩), e, sub_self, mul_zero] at this
    exact this rfl
  -- number of positive and of negative faces
  have pn : (S.filter fun i => 0 < δ i).card + (S.filter fun i => δ i < 0).card = 5 := by
    rw [← h5, ← card_filter_add_card_filter_not (s := S) (fun i => 0 < δ i)]
    congr 2; ext i; simp only [mem_filter, not_lt, and_congr_right_iff]
    exact fun hi => ⟨fun h => h.le, fun h => lt_of_le_of_ne h (d0 i hi)⟩
  have Pn : (∏ i ∈ S, δ i < 0) ↔ ¬ Odd (S.filter fun i => 0 < δ i).card := by
    rw [prod_neg_iff d0]
    have : (S.filter fun i => δ i < 0).card = 5 - (S.filter fun i => 0 < δ i).card := by omega
    rw [this, Nat.not_odd_iff_even]
    have : (S.filter fun i => 0 < δ i).card ≤ 5 := by omega
    generalize (S.filter fun i => 0 < δ i).card = m at *
    interval_cases m <;> decide
  have P0 : ∏ i ∈ S, δ i ≠ 0 := prod_ne_zero_iff.mpr d0
  -- when is a face bad?
  have bad : ∀ i ∈ S, (Bad C u (S.erase i) i ↔
      (∏ j ∈ S, δ j < 0 ↔ ¬ Odd (S.filter fun j => r j < r i).card)) := by
    intro i hi
    unfold Bad
    rw [prod_congr rfl (face i hi), prod_mul_distrib, ← mul_assoc]
    change δ i * _ * _ < 0 ↔ _
    rw [mul_prod_erase _ _ hi]
    have q0 : ∀ j ∈ S.erase i, r j - r i ≠ 0 := fun j hj =>
      sub_ne_zero.mpr (rne j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1)
    have q1 := prod_neg_iff q0
    have q2 : ((S.erase i).filter fun j => r j - r i < 0) = S.filter fun j => r j < r i := by
      ext j; simp only [mem_filter, mem_erase, sub_neg]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => lt_irrefl _ (e ▸ h.2), h.1⟩, h.2⟩⟩
    rw [q2] at q1
    have q3 : ∏ j ∈ S.erase i, (r j - r i) ≠ 0 := prod_ne_zero_iff.mpr q0
    rw [← q1]
    rcases lt_or_gt_of_ne P0 with a | a <;> rcases lt_or_gt_of_ne q3 with b | b
    · simp [a, b, (mul_pos_of_neg_of_neg a b).not_gt]
    · simp [a, b.not_gt, mul_neg_of_neg_of_pos a b]
    · simp [a.not_gt, b, mul_neg_of_pos_of_neg a b]
    · simp [a.not_gt, b.not_gt, (mul_pos a b).not_gt]
  rw [filter_congr bad]
  have R := ranks h5 rne
  by_cases o : Odd (S.filter fun i => 0 < δ i).card
  · rw [ite_eq_left o]
    have : ¬ ∏ j ∈ S, δ j < 0 := fun h => Pn.mp h o
    rw [← R]; congr 1; ext i; simp [this]
  · rw [ite_eq_right o]
    have h1 : ∏ j ∈ S, δ j < 0 := Pn.mpr o
    have := card_filter_add_card_filter_not (s := S) (fun i => Odd (S.filter fun j => r j < r i).card)
    rw [R, h5] at this
    have e : (S.filter fun i => (∏ j ∈ S, δ j < 0 ↔ ¬ Odd (S.filter fun j => r j < r i).card))
        = S.filter fun i => ¬ Odd (S.filter fun j => r j < r i).card := by
      ext i; simp [h1]
    rw [e]; omega

end Shapes.P707
