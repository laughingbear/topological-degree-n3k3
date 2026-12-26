import Priced.Statement

/-!
# P881, section 4: the budget of one hole pair
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q : V5} {W : Wts}

open Classical in
/-- number `n` of negative surface faces of `p + T` that contain `p` -/
noncomputable def negF (X : Finset V5) (C : V5 → V4) (p : V5) (T : Finset V5) : ℕ :=
  (T.filter fun y => IsFacet X (insert p (T.erase y)) ∧ ¬ 0 < lam C (insert p (T.erase y)) y).card

open Classical in
/-- the signs of one hole pair -/
lemma pair_data (hX : Config X) (g : Gen4 X C) {T : Finset V5} (hT : T ∈ hole X p) :
    (posSet C (insert p T)).card = posAt C p T + (if decide (0 < lam C T p) = true then 1 else 0) ∧ (dfc C p T : ℝ) = dfn (posAt C p T) ∧
      (Pat C p T ↔ patn (decide (0 < lam C T p)) (posAt C p T)) ∧ posAt C p T ≤ 4 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
  have hs := posSet_insert (C := C) hT
  set F := T.filter fun y => 0 < lam C (insert p (T.erase y)) y with hF
  have hFT : F ⊆ T := filter_subset _ _
  have hvF : p ∉ F := fun h => a1 (hFT h)
  have ne : ∀ y ∈ T, lam C (insert p (T.erase y)) y ≠ 0 := fun y hy => by
    rw [← a6 y hy]
    exact lam_ne hX g ((erase_subset _ _).trans a5) (by rw [card_erase_of_mem (mem_insert_of_mem hy), a4])
      (a5 (mem_insert_of_mem hy)) (notMem_erase _ _)
  have k1 : (∀ y ∈ T, 0 < lam C (insert p (T.erase y)) y) ↔ F.card = 4 := by
    rw [← a3]
    constructor
    · intro h; rw [hF, filter_true_of_mem h]
    · intro h y hy
      have := eq_of_subset_of_card_le hFT h.ge
      rw [← this] at hy; exact (mem_filter.mp hy).2
  have k2 : (∀ y ∈ T, lam C (insert p (T.erase y)) y < 0) ↔ F.card = 0 := by
    rw [card_eq_zero, hF, filter_eq_empty_iff]
    exact ⟨fun h y hy => (h y hy).not_gt, fun h y hy => lt_of_le_of_ne (not_lt.mp (h hy)) (ne y hy)⟩
  have kp : kapT C p T = (if F.card = 4 then 1 else 0) - if F.card = 0 then 1 else 0 := by
    unfold kapT; rw [if_congr k1 rfl rfl, if_congr k2 rfl rfl]
  have pa : posAt C p T = F.card := rfl
  have hF4 : F.card ≤ 4 := a3 ▸ card_le_card hFT
  refine ⟨?_, ?_, ?_, hF4⟩
  · rw [hs, pa]
    by_cases h : 0 < lam C T p
    · rw [ite_eq_left h, card_insert_of_notMem hvF]; simp [h]
    · rw [ite_eq_right h]; simp [h]
  · unfold dfc; rw [kp, pa]; unfold dfn
    generalize F.card = m at *
    interval_cases m <;> norm_num
  · rw [pa]; unfold Pat patn Pat5 Pat1
    by_cases h : 0 < lam C T p
    · rw [hs, ite_eq_left h]
      simp only [h, decide_true, true_and, Bool.true_eq_false, false_and, or_false]
      constructor
      · rintro (e | ⟨x, hx, e⟩)
        · have := congrArg card e; rw [a4, card_insert_of_notMem hvF] at this; omega
        · have : p ∈ ({x} : Finset V5) := by rw [← e]; exact mem_insert_self _ _
          rw [mem_singleton] at this; exact absurd (this ▸ hx) a1
      · intro e; left; rw [eq_of_subset_of_card_le hFT (by rw [a3, e])]
    · rw [hs, ite_eq_right h]
      simp only [h, decide_false, Bool.false_eq_true, false_and, true_and, false_or]
      constructor
      · rintro (e | ⟨x, hx, e⟩)
        · exact absurd (by rw [e]; exact mem_insert_self _ _) hvF
        · rw [e, card_singleton]
      · intro e; right
        obtain ⟨x, hx⟩ := card_eq_one.mp e
        exact ⟨x, hFT (by rw [hx]; exact mem_singleton_self x), hx⟩

open Classical in
/-- **The budget of one hole pair** (P881, section 4). -/
lemma pair_budget (B : Budget W) (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X) (g : Gen4 X C)
    {T : Finset V5} (hT : T ∈ hole X p) :
    ∑ q ∈ T, wtP W X C p q T ≤ W.al + W.be * (4 - (posAt C p T : ℝ)) + W.de * (((inn X p T).card : ℝ) - 2)
      - (if (inn X p T).card = 1 then W.c0 / 2 else 0) + 70 * (dfc C p T : ℝ) + (if EvenP C T p then 21 else 0)
      - (if Pat C p T then 0 else 4) + negF X C p T * ((151 - 4 * W.be) / 4) := by
  obtain ⟨d1, d2, d3, d4⟩ := pair_data hX g hT
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
  set F := T.filter fun y => 0 < lam C (insert p (T.erase y)) y with hF
  have hFT : F ⊆ T := filter_subset _ _
  have pa : posAt C p T = F.card := rfl
  set I := inn X p T with hI
  have hIT : I ⊆ T := fun y hy => (mem_inn.mp hy).1
  have i1 := inn_pos hX h8 hall hp hT
  rw [← hI] at i1
  have hid : ∀ q ∈ T, (IsFacet X (insert p (T.erase q)) ↔ q ∉ I) := fun q hq => by rw [hI, mem_inn]; tauto
  -- the number of negative surface faces
  set N := T.filter fun y => IsFacet X (insert p (T.erase y)) ∧ ¬ 0 < lam C (insert p (T.erase y)) y with hN
  have nN : negF X C p T = N.card := rfl
  have n1 : N.card + I.card ≤ 4 := by
    rw [← a3, ← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) hIT)
    · exact disjoint_left.mpr fun y h h' => (hid y (hIT h')).mp (mem_filter.mp h).2.1 h'
  have n2 : N.card + F.card ≤ 4 := by
    rw [← a3, ← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) hFT)
    · exact disjoint_left.mpr fun y h h' => (mem_filter.mp h).2.2 (mem_filter.mp h').2
  have n3 : 4 ≤ F.card + N.card + I.card := by
    have : T ⊆ F ∪ N ∪ I := fun y hy => by
      by_cases h : y ∈ F
      · exact mem_union_left _ (mem_union_left _ h)
      by_cases h' : y ∈ I
      · exact mem_union_right _ h'
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, (hid y hy).mpr h', fun k => h (mem_filter.mpr ⟨hy, k⟩)⟩))
    have c := card_le_card this
    have c1 := card_union_le (F ∪ N) I
    have c2 := card_union_le F N
    omega
  have ev : (if EvenP C T p then (21 : ℝ) else 0) = if ¬ Odd (F.card + if decide (0 < lam C T p) = true then 1 else 0) then 21 else 0 := by
    unfold EvenP; rw [d1, pa]; congr!
  by_cases hc : Clean X C p T
  swap
  · -- not clean
    have w : ∑ q ∈ T, wtP W X C p q T = 4 * W.OM := by
      rw [sum_congr rfl fun q _ => show wtP W X C p q T = W.OM by unfold wtP; rw [ite_eq_right hc], sum_const, a3, nsmul_eq_mul]
      norm_num
    rw [w, ev, d2, if_congr d3 rfl rfl, nN, pa]
    refine B.om _ F.card I.card N.card i1 n3 (by omega) (by omega) fun hp1 => ?_
    -- a pattern that is not clean has a negative surface face
    by_contra h0
    refine hc ?_
    rcases d3.mpr hp1 with h | ⟨x, hx, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, hx, h, fun y hy hyx hf => h0 (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hf, fun k => ?_⟩⟩)⟩
      have : y ∈ posSet C (insert p T) := by
        rw [posSet_eq a4]; exact mem_filter.mpr ⟨mem_insert_of_mem hy, by rw [a6 y hy]; exact k⟩
      unfold Pat1 at h; rw [h, mem_singleton] at this; exact hyx this
  have is : ∀ q, innerSides X p q T = if q ∈ I then I.card - 1 else I.card := fun q => by
    rw [innerSides_eq]; split_ifs with h
    · exact card_erase_of_mem h
    · rw [erase_eq_of_notMem h]
  have split : ∀ a b : ℝ, ∑ q ∈ T, (if q ∈ I then a else b) = I.card * a + (4 - I.card) * b := by
    intro a b
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have e1 : T.filter (fun q => q ∈ I) = I := by ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hIT h, h⟩⟩
    have e2 := card_filter_add_card_filter_not (s := T) (fun q => q ∈ I)
    rw [e1, a3] at e2
    have e2' : (I.card : ℝ) + (T.filter fun q => ¬ q ∈ I).card = 4 := by exact_mod_cast e2
    rw [e1]
    have : ((T.filter fun q => ¬ q ∈ I).card : ℝ) = 4 - I.card := by linarith
    rw [this]
  have hP : Pat C p T := by
    rcases hc with h | ⟨x, hx, h, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, h⟩
  have hpn := d3.mp hP
  rw [pa] at hpn
  -- clean pairs: no extra price
  have rest : ∀ a : ℕ, F.card = a → (a = 4 ∨ a = 1) → N.card = 0 → W.al + W.be * (4 - (posAt C p T : ℝ)) + W.de * ((I.card : ℝ) - 2)
      - (if I.card = 1 then W.c0 / 2 else 0) + 70 * (dfc C p T : ℝ) + (if EvenP C T p then 21 else 0)
      - (if Pat C p T then 0 else 4) + negF X C p T * ((151 - 4 * W.be) / 4)
      = W.al + W.be * (4 - (a : ℝ)) + W.de * ((I.card : ℝ) - 2) - (if I.card = 1 then W.c0 / 2 else 0) := by
    intro a ha h h0
    rw [ev, d2, nN, h0, ite_eq_left hP, pa, ha]
    have odd : Odd (a + if decide (0 < lam C T p) = true then 1 else 0) := by
      rw [ha] at hpn
      rcases hpn with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; decide
      · rw [e1, e2]; decide
    have z : dfn a = 0 := by rcases h with rfl | rfl <;> norm_num [dfn]
    rw [z, ite_eq_right (not_not.mpr odd)]; push_cast; ring
  by_cases h5 : Pat5 C (insert p T)
  · -- pattern (5)
    have hFc : F.card = 4 := by
      have := congrArg card h5
      rw [d1, a4, pa] at this
      split_ifs at this <;> omega
    rw [rest 4 hFc (Or.inl rfl) (by omega)]
    have w : ∀ q ∈ T, wtP W X C p q T = if q ∈ I then (if I.card = 2 then W.u else if I.card = 3 then W.a2 else if I.card = 4 then W.bi else 0)
        else if I.card = 1 then W.m else if I.card = 2 then W.a1 else if I.card = 3 then W.bs else 0 := by
      intro q hq
      unfold wtP
      rw [ite_eq_left hc, ite_eq_left h5, if_congr (hid q hq) rfl rfl, is q]
      by_cases hqI : q ∈ I
      · simp only [hqI, not_true, ite_false, ite_true]
        have : I.card ≤ 4 := by omega
        generalize I.card = j at *
        interval_cases j <;> norm_num
      · simp only [hqI, not_false_eq_true, ite_true, ite_false]
    rw [sum_congr rfl w, split]
    have b1 := B.j1; have b2 := B.j2; have b3 := B.j3; have b4 := B.j4
    have : I.card ≤ 4 := by omega
    generalize I.card = j at *
    interval_cases j <;> norm_num <;> linarith
  · -- pattern (1), three inner negative faces
    obtain ⟨x, hxT, h1, hin⟩ := hc.resolve_left h5
    have hFc : F.card = 1 := by
      have := congrArg card h1
      rw [d1, card_singleton, pa] at this
      rcases hpn with ⟨_, e⟩ | ⟨_, e⟩
      · omega
      · exact e
    have hsub : T.erase x ⊆ I := fun y hy => mem_inn.mpr ⟨(mem_erase.mp hy).2, hin y (mem_erase.mp hy).2 (mem_erase.mp hy).1⟩
    have i3 : 3 ≤ I.card := by have := card_le_card hsub; rwa [card_erase_of_mem hxT, a3] at this
    have only : ∀ q, Pat1 C (insert p T) q → q = x := fun q h => by
      unfold Pat1 at h h1; rw [h1] at h; exact (singleton_injective h).symm
    have n0 : N.card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨y1, y2, y3⟩ := mem_filter.mp hy
      by_cases e : y = x
      · refine y3 ?_
        have : x ∈ posSet C (insert p T) := by unfold Pat1 at h1; rw [h1]; exact mem_singleton_self x
        rw [posSet_eq a4] at this
        have := (mem_filter.mp this).2
        rw [a6 x hxT] at this; rw [e]; exact this
      · exact hin y y1 e y2
    rw [rest 1 hFc (Or.inr rfl) n0]
    have w : ∀ q ∈ T.erase x, wtP W X C p q T = if I.card = 3 then W.M else W.b2 := by
      intro q hq
      obtain ⟨q1, q2⟩ := mem_erase.mp hq
      unfold wtP
      rw [ite_eq_left hc, ite_eq_right h5, ite_eq_right fun h => q1 (only q h), is q, ite_eq_left (hsub hq)]
      have : I.card ≤ 4 := by omega
      generalize I.card = j at *
      interval_cases j <;> norm_num
    have wx : wtP W X C p x T = if x ∈ I then W.h else W.Xb := by
      unfold wtP
      rw [ite_eq_left hc, ite_eq_right h5, ite_eq_left h1, if_congr (hid x hxT) rfl rfl]
      by_cases h : x ∈ I <;> simp [h]
    have hx3 : x ∈ I ↔ I.card = 4 := by
      constructor
      · intro h
        have : T ⊆ I := fun y hy => by
          by_cases e : y = x
          · rw [e]; exact h
          · exact hsub (mem_erase.mpr ⟨e, hy⟩)
        have := card_le_card this; omega
      · intro h; rw [eq_of_subset_of_card_le hIT (by omega)]; exact hxT
    rw [← add_sum_erase _ _ hxT, wx, sum_congr rfl w, sum_const, card_erase_of_mem hxT, a3, if_congr hx3 rfl rfl]
    have b1 := B.x3; have b2 := B.x4
    have : I.card ≤ 4 := by omega
    generalize I.card = j at *
    interval_cases j <;> norm_num <;> linarith

/-- at an edge of degree 3 the weights are not negative -/
lemma deg3_wtP (B : Budget W) (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
    (hk : edgeDeg X p q = 3) {T : Finset V5} (hT : T ∈ fan X p q) : 0 ≤ wtP W X C p q T := by
  classical
  have h0 := deg3_inner hX h8 hall hp hq hpq hk hT
  obtain ⟨t1, t2⟩ := mem_fan.mp hT
  unfold wtP
  by_cases hc : Clean X C p T
  · by_cases h5 : Pat5 C (insert p T)
    · simp [hc, h5, h0]
    · exfalso
      obtain ⟨x, hx, _, hin⟩ := hc.resolve_left h5
      have : 0 < ((T.erase q).erase x).card := by
        have a1 := pred_card_le_card_erase (s := T) (a := q)
        have a2 := pred_card_le_card_erase (s := T.erase q) (a := x)
        have := (hole_facts t1).2.2.1
        omega
      obtain ⟨y, hy⟩ := card_pos.mp this
      obtain ⟨y1, y2⟩ := mem_erase.mp hy
      unfold innerSides at h0
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 y2 (hin y (mem_erase.mp y2).2 y1)
  · rw [ite_eq_right hc]; exact B.om0

/-- the weights of CERT1 obey section 4 -/
theorem cert1_budget : Budget cert1 where
  j1 := by norm_num [cert1]
  j2 := by norm_num [cert1]
  j3 := by norm_num [cert1]
  j4 := by norm_num [cert1]
  x3 := by norm_num [cert1]
  x4 := by norm_num [cert1]
  om0 := by norm_num [cert1]
  c00 := by norm_num [cert1]
  om := by
    intro s a j n h1 h2 h3 h4 h5
    have : a ≤ 4 := by omega
    have : j ≤ 4 := by omega
    have : n ≤ 4 := by omega
    cases s <;> interval_cases a <;> interval_cases j <;> interval_cases n <;>
      first
        | omega
        | (exfalso; have := h5 (by unfold patn; decide); omega)
        | (unfold patn dfn cert1; norm_num [Nat.odd_iff])

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.pair_budget
#print axioms Shapes.P707.Priced.cert1_budget
