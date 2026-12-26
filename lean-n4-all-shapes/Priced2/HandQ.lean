import Priced.Section7

/-!
# P882: the hand part of P881 without the condition `0 ≤ c0`
CERT2 has `c0 < 0`.  Copies of `Pair`, `Sums`, `Section7`; new: `one_inner`, `pairs3_ge` (equality in the count of edges of degree 3).
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced.Q

open Classical in
/-- **Section 4 of P881: what the weights must obey.** `a` = positive faces at `v` (so `z = 4 - a`), `j` = inner faces,
`n` = negative surface faces; `n ≥ z - j`, `n ≤ 4 - j`, `n ≤ z`. (`Priced.Budget` without the line `0 ≤ c0`.) -/
structure Budget (W : Wts) : Prop where
  j1 : 3 * W.m ≤ W.al - W.de - W.c0 / 2
  j2 : 2 * W.u + 2 * W.a1 ≤ W.al
  j3 : W.bs + 3 * W.a2 ≤ W.al + W.de
  j4 : 4 * W.bi ≤ W.al + 2 * W.de
  x3 : W.Xb + 3 * W.M ≤ W.al + 3 * W.be + W.de
  x4 : W.h + 3 * W.b2 ≤ W.al + 3 * W.be + 2 * W.de
  om : ∀ (s : Bool) (a j n : ℕ), 1 ≤ j → 4 ≤ a + n + j → n + j ≤ 4 → n + a ≤ 4 → (patn s a → 1 ≤ n) →
    4 * W.OM ≤ W.al + W.be * (4 - a) + W.de * (j - 2) - (if j = 1 then W.c0 / 2 else 0) + 70 * dfn a
      + (if ¬ Odd (a + if s then 1 else 0) then 21 else 0) - (if patn s a then 0 else 4) + n * ((151 - 4 * W.be) / 4)
  om0 : 0 ≤ W.OM

/-- **a hole tetrahedron with exactly one inner side belongs to an edge of degree 3** (the other direction of `card_pairs3`) -/
lemma one_inner {X : Finset V5} (hX : Config X) {p q : V5} (hp : p ∈ X) {T : Finset V5} (hT : T ∈ hole X p) (hi : inn X p T = {q}) : edgeDeg X p q = 3 := by
  classical
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
  have hqT : q ∈ T := (mem_inn.mp (by rw [hi]; exact mem_singleton_self q)).1
  have fc : ∀ y ∈ T.erase q, IsFacet X (insert p (T.erase y)) := fun y hy => by
    by_contra h
    have : y ∈ inn X p T := mem_inn.mpr ⟨(mem_erase.mp hy).2, h⟩
    rw [hi, mem_singleton] at this
    exact (mem_erase.mp hy).1 this
  have sp : ∀ c : V5, ∃ g : V5 → ℝ, ∑ s ∈ insert p T, g s • s = c := fun c => by
    have li := hX.indep (insert p T) a5 (by rw [a4])
    have li' : LinearIndependent ℝ (fun s : (insert p T : Finset V5) => (s : V5)) := li
    have top := li'.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, a4]; simp)
    have : c ∈ Submodule.span ℝ ((insert p T : Finset V5) : Set V5) := by
      have e : Set.range (fun s : (insert p T : Finset V5) => (s : V5)) = ((insert p T : Finset V5) : Set V5) := by ext x; simp
      rw [← e, top]; exact Submodule.mem_top
    obtain ⟨g, _, h⟩ := Submodule.mem_span_finset.mp this
    exact ⟨g, h⟩
  have key : ((X.powersetCard 4).filter fun A => IsFacet X A ∧ p ∈ A ∧ q ∈ A) = (T.erase q).image fun y => insert p (T.erase y) := by
    ext A
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨A1, A2⟩, ⟨_, _, f, f0, f1⟩, pA, qA⟩
      obtain ⟨y, hy, yA⟩ : ∃ y ∈ T.erase q, y ∉ A := by
        by_contra h
        push Not at h
        have : insert p T ⊆ A := fun s hs => by
          rcases mem_insert.mp hs with rfl | hs
          · exact pA
          · by_cases e : s = q
            · rw [e]; exact qA
            · exact h s (mem_erase.mpr ⟨e, hs⟩)
        have := card_le_card this
        omega
      refine ⟨y, hy, ?_⟩
      have hyT := (mem_erase.mp hy).2
      symm
      refine eq_of_subset_of_card_le (fun c hc => ?_) (by rw [card_insert_of_notMem fun h => a1 (mem_erase.mp h).2, card_erase_of_mem hyT, a3, A2])
      obtain ⟨g, hg⟩ := sp c
      have gz : ∀ s ∈ T.erase q, 0 ≤ g s ∧ (g s = 0 → c ∈ insert p (T.erase s)) := fun s hs => by
        obtain ⟨_, _, z, z0, z1⟩ := fc s hs
        have sT := (mem_erase.mp hs).2
        have sn : s ∉ insert p (T.erase s) := fun h => by
          rcases mem_insert.mp h with e | h
          · exact a1 (e ▸ sT)
          · exact (mem_erase.mp h).1 rfl
        have zs := z1 s (a5 (mem_insert_of_mem sT)) sn
        have zc : z c = g s * z s := by
          rw [← hg, map_sum, sum_eq_single s]
          · rw [map_smul, smul_eq_mul]
          · intro b hb hbs
            rw [map_smul, z0 b, smul_zero]
            rcases mem_insert.mp hb with rfl | hb
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_erase.mpr ⟨hbs, hb⟩)
          · intro h; exact absurd (mem_insert_of_mem sT) h
        have zn : 0 ≤ z c := by
          by_cases h : c ∈ insert p (T.erase s)
          · rw [z0 c h]
          · exact (z1 c (A1 hc) h).le
        refine ⟨by rw [zc] at zn; exact nonneg_of_mul_nonneg_left zn zs, fun h0 => ?_⟩
        by_contra h
        have := z1 c (A1 hc) h
        rw [zc, h0, zero_mul] at this; exact lt_irrefl _ this
      have fc0 : ∑ s ∈ T.erase q, g s * f s = 0 := by
        have := f0 c hc
        rw [← hg, map_sum, sum_insert a1, ← add_sum_erase _ _ hqT] at this
        simp only [map_smul, smul_eq_mul, f0 p pA, f0 q qA, mul_zero, zero_add] at this
        exact this
      have fs : ∀ s ∈ T.erase q, 0 ≤ f s := fun s hs => by
        by_cases h : s ∈ A
        · rw [f0 s h]
        · exact (f1 s (a5 (mem_insert_of_mem (mem_erase.mp hs).2)) h).le
      have := (sum_eq_zero_iff_of_nonneg fun s hs => mul_nonneg (gz s hs).1 (fs s hs)).mp fc0 y hy
      have fy := f1 y (a5 (mem_insert_of_mem hyT)) yA
      exact (gz y hy).2 ((mul_eq_zero.mp this).resolve_right fy.ne')
    · rintro ⟨y, hy, rfl⟩
      have F := fc y hy
      exact ⟨⟨F.1, F.2.1⟩, F, mem_insert_self _ _, mem_insert_of_mem (mem_erase.mpr ⟨fun e => (mem_erase.mp hy).1 e.symm, hqT⟩)⟩
  unfold edgeDeg
  rw [show ((X.powersetCard 4).filter fun A => IsFacet X A ∧ p ∈ A ∧ q ∈ A).card = _ from congrArg card key, card_image_of_injOn, card_erase_of_mem hqT, a3]
  intro y hy y' hy' e
  have hy := (mem_erase.mp (mem_coe.mp hy)).2
  by_contra hne
  have : y ∈ insert p (T.erase y') := mem_insert_of_mem (mem_erase.mpr ⟨hne, hy⟩)
  have e : insert p (T.erase y) = insert p (T.erase y') := e
  rw [← e] at this
  rcases mem_insert.mp this with h | h
  · exact a1 (h ▸ hy)
  · exact (mem_erase.mp h).1 rfl

lemma pairs3_ge {X : Finset V5} (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) :
    ∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card ≤ (pairs3 X).card := by
  classical
  rw [← card_sigma]
  have ex : ∀ x ∈ X.sigma fun p => (hole X p).filter fun T => (inn X p T).card = 1, ∃ q, inn X x.1 x.2 = {q} := fun x hx =>
    card_eq_one.mp (mem_filter.mp (mem_sigma.mp hx).2).2
  choose! f hf using ex
  have F : ∀ x ∈ X.sigma fun p => (hole X p).filter fun T => (inn X p T).card = 1,
      x.1 ∈ X ∧ x.2 ∈ hole X x.1 ∧ f x ∈ x.2 ∧ f x ∈ X ∧ x.1 ≠ f x ∧ edgeDeg X x.1 (f x) = 3 := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    have h2 := (mem_filter.mp h2).1
    have m : f x ∈ x.2 := (mem_inn.mp (by rw [hf x hx]; exact mem_singleton_self _)).1
    obtain ⟨a1, a2, _⟩ := hole_facts h2
    exact ⟨h1, h2, m, (mem_erase.mp (a2 m)).2, fun e => a1 (e ▸ m), one_inner hX h1 h2 (hf x hx)⟩
  refine card_le_card_of_injOn (fun x => (x.1, f x)) (fun x hx => ?_) fun x hx y hy e => ?_
  · obtain ⟨h1, _, _, h4, h5, h6⟩ := F x hx
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_offDiag.mpr ⟨h1, h4, h5⟩, h6⟩)
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := F x hx
    obtain ⟨_, g2, g3, _⟩ := F y hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    dsimp only at *
    subst e1
    have c := card_fan hX h8 h1 h4 h5 hall
    have : (fan X x1 (f ⟨x1, x2⟩)).card ≤ 1 := by omega
    have := card_le_one.mp this x2 (mem_fan.mpr ⟨h2, h3⟩) y2 (mem_fan.mpr ⟨g2, by rw [e2]; exact g3⟩)
    rw [this]

/-- the weights of CERT2 (P882, section 2) -/
noncomputable def cert2 : Wts where
  c0 := -31293941 / 10000000
  al := 15382337 / 10000000
  be := -31291301 / 10000000
  de := 54760403 / 10000000
  m := -791039 / 1000000
  u := -1857823 / 10000000
  a1 := 9548987 / 10000000
  a2 := 447273 / 312500
  M := -2351 / 4000
  Xb := -381167 / 625000
  h := -46879 / 156250
  b2 := 11343163 / 10000000
  bs := 27204521 / 10000000
  bi := 31225783 / 10000000
  OM := 36567207 / 10000000

section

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

end
/-- the weights of CERT2 obey section 4 -/
theorem cert2_budget : Budget cert2 where
  j1 := by norm_num [cert2]
  j2 := by norm_num [cert2]
  j3 := by norm_num [cert2]
  j4 := by norm_num [cert2]
  x3 := by norm_num [cert2]
  x4 := by norm_num [cert2]
  om0 := by norm_num [cert2]
  om := by
    intro s a j n h1 h2 h3 h4 h5
    have : a ≤ 4 := by omega
    have : j ≤ 4 := by omega
    have : n ≤ 4 := by omega
    cases s <;> interval_cases a <;> interval_cases j <;> interval_cases n <;>
      first
        | omega
        | (exfalso; have := h5 (by unfold patn; decide); omega)
        | (unfold patn dfn cert2; norm_num [Nat.odd_iff])


section

variable {X : Finset V5} {C : V5 → V4} {W : Wts}

open Classical in
/-- sum over ordered pairs and fans = sum over hole tetrahedra and their corners (real numbers) -/
lemma sum_pairsR (f : V5 → V5 → Finset V5 → ℝ) :
    ∑ e ∈ X.offDiag, ∑ T ∈ fan X e.1 e.2, f e.1 e.2 T = ∑ p ∈ X, ∑ T ∈ hole X p, ∑ q ∈ T, f p q T := by
  have od : X.offDiag = (X ×ˢ X).filter fun e => e.1 ≠ e.2 := by
    ext e; rw [mem_offDiag, mem_filter, mem_product, and_assoc]
  rw [od, sum_filter, sum_product]
  refine sum_congr rfl fun p hp => ?_
  have a : ∀ q ∈ X, (if (p, q).1 ≠ (p, q).2 then ∑ T ∈ fan X (p, q).1 (p, q).2, f (p, q).1 (p, q).2 T else 0)
      = ∑ T ∈ hole X p, if q ∈ T then f p q T else 0 := by
    intro q _
    have e : fan X p q = (hole X p).filter fun T => q ∈ T := by ext T; rw [mem_fan, mem_filter]
    by_cases h : p = q
    · rw [ite_eq_right (by simpa using h)]
      symm; refine sum_eq_zero fun T hT => ite_eq_right ?_
      rw [← h]; exact (hole_facts hT).1
    · rw [ite_eq_left (by simpa using h)]; change ∑ T ∈ fan X p q, f p q T = _; rw [e, sum_filter]
  rw [sum_congr rfl a, sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter]; congr 1
  ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hole_sub hT h, h⟩⟩

lemma sum_swapR {M : Type*} [AddCommMonoid M] (f : V5 × V5 → M) : ∑ e ∈ X.offDiag, f (e.2, e.1) = ∑ e ∈ X.offDiag, f e := by
  refine sum_nbij' (fun e => (e.2, e.1)) (fun e => (e.2, e.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
  · intro e he
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp he
    exact mem_offDiag.mpr ⟨h2, h1, h3.symm⟩

variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X)
include hX h8 hall

open Classical in
/-- a negative surface tetrahedron is counted at its four corners -/
lemma sum_negF : ∑ p ∈ X, ∑ T ∈ hole X p, negF X C p T = 4 * numNeg X C := by
  have one : ∀ p ∈ X, ∑ T ∈ hole X p, (negF X C p T : ℤ) = ∑ A ∈ (tets X).filter (fun A => p ∈ A), if ¬ PosT X C A then 1 else 0 := by
    intro p hp
    have hs := hole_sum' hX hp (by omega) (fun τ _ => if insert p τ ∈ tets X ∧ ¬ PosT X C (insert p τ) then (1 : ℤ) else 0)
      (fun A => if ¬ PosT X C A then 1 else 0) 0
      (fun A hA hpA y _ _ => by simp [insert_erase hpA, hA])
      (fun τ hτ h3 a ha b hb haA hbA o => by
        have : insert p τ ∉ tets X := fun h => by
          have := facet_side hX (mem_tets.mp h) ha haA hb hbA; linarith
        simp [this])
    have e : ∀ T ∈ hole X p, (negF X C p T : ℤ) = ∑ y ∈ T, if insert p (T.erase y) ∈ tets X ∧ ¬ PosT X C (insert p (T.erase y)) then (1 : ℤ) else 0 := by
      intro T hT
      obtain ⟨a1, _, _, _, _, a6⟩ := hole_facts hT
      unfold negF; rw [card_filter]; push_cast
      refine sum_congr rfl fun y hy => if_congr ?_ rfl rfl
      rw [mem_tets]
      refine and_congr_right fun hf => not_congr ?_
      exact (posT_iff hX hf (hole_sub hT hy) (by rw [← a6 y hy]; exact notMem_erase _ _)).symm
    rw [sum_congr rfl e]; linarith
  have t : ∑ p ∈ X, ∑ T ∈ hole X p, (negF X C p T : ℤ) = 4 * numNeg X C := by
    rw [sum_congr rfl one, sum_corners (fun A _ => if ¬ PosT X C A then (1 : ℤ) else 0)]
    rw [sum_congr rfl fun A hA => show (∑ _v ∈ A, if ¬ PosT X C A then (1 : ℤ) else 0) = 4 * if ¬ PosT X C A then 1 else 0 by
      rw [sum_const, (mem_tets.mp hA).2.1, nsmul_eq_mul]; norm_num, ← mul_sum]
    unfold numNeg; rw [card_filter]; push_cast; rfl
  exact_mod_cast t

open Classical in
/-- number of even hole pairs -/
noncomputable def evenH (X : Finset V5) (C : V5 → V4) : ℕ := ∑ p ∈ X, ((hole X p).filter fun T => EvenP C T p).card
open Classical in
/-- number of hole pairs that are neither pattern (5) nor (1) -/
noncomputable def numNP (X : Finset V5) (C : V5 → V4) : ℕ := ∑ p ∈ X, ((hole X p).filter fun T => ¬ Pat C p T).card

open Classical in
/-- **Sections 3 and 4 of P881, added up** (ordered pairs of ends). -/
theorem sum_weights (B : Budget W) (g : Gen4 X C) :
    ∑ e ∈ pairsN X, (- W.c0 / 2 + ∑ T ∈ fan X e.1 e.2, wtP W X C e.1 e.2 T) ≤
      - W.eps * (X.card : ℝ) ^ 2 - X.card * (4 * W.al + 5 * W.be + 2 * W.de - W.c0 / 2)
        + 151 * numNeg X C + 70 * ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) + 21 * evenH X C - 4 * numNP X C := by
  let w : V5 × V5 → ℝ := fun e => ∑ T ∈ fan X e.1 e.2, wtP W X C e.1 e.2 T
  have s0 : ∑ e ∈ pairsN X, w e ≤ ∑ e ∈ X.offDiag, w e := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e he hn => ?_
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp he
    have h : edgeDeg X e.1 e.2 = 3 := by by_contra h; exact hn (mem_filter.mpr ⟨he, h⟩)
    exact sum_nonneg fun T hT => deg3_wtP B hX h8 hall hp hq hpq h hT
  have s1 : ∑ e ∈ X.offDiag, w e = ∑ p ∈ X, ∑ T ∈ hole X p, ∑ q ∈ T, wtP W X C p q T := sum_pairsR _
  have n1 := card_filter_add_card_filter_not (s := X.offDiag) (fun e => edgeDeg X e.1 e.2 = 3)
  rw [offDiag_card] at n1
  change (pairs3 X).card + (pairsN X).card = _ at n1
  have n1' : ((pairs3 X).card : ℝ) + (pairsN X).card = (X.card : ℝ) * X.card - X.card := by
    have : X.card ≤ X.card * X.card := Nat.le_mul_self _
    have h : ((pairs3 X).card : ℤ) + (pairsN X).card = (X.card : ℤ) * X.card - X.card := by zify [this] at n1; exact n1
    exact_mod_cast h
  have n3 := card_pairs3 hX h8 hall
  -- one corner
  have s2 : ∑ p ∈ X, ∑ T ∈ hole X p, ∑ q ∈ T, wtP W X C p q T ≤ ∑ p ∈ X, ∑ T ∈ hole X p,
      (W.al + W.be * (4 - (posAt C p T : ℝ)) + W.de * (((inn X p T).card : ℝ) - 2)
        - (if (inn X p T).card = 1 then W.c0 / 2 else 0) + 70 * (dfc C p T : ℝ) + (if EvenP C T p then 21 else 0)
        - (if Pat C p T then 0 else 4) + negF X C p T * ((151 - 4 * W.be) / 4)) :=
    sum_le_sum fun p hp => sum_le_sum fun T hT => pair_budget B hX h8 hall hp g hT
  have ch : ∀ p ∈ X, ((hole X p).card : ℝ) = X.card - 4 := fun p hp => by
    have : ((hole X p).card : ℝ) + 4 = X.card := by exact_mod_cast card_hole hX hp (by omega) hall
    linarith
  have c1 : ∑ p ∈ X, ∑ _T ∈ hole X p, (1 : ℝ) = X.card * (X.card - 4) := by
    rw [sum_congr rfl fun p hp => show ∑ _T ∈ hole X p, (1 : ℝ) = X.card - 4 by rw [sum_const, nsmul_eq_mul, mul_one, ch p hp],
      sum_const, nsmul_eq_mul]
  have c2 : ∑ p ∈ X, ∑ T ∈ hole X p, (posAt C p T : ℝ) = 4 * ((tets X).card - numNeg X C) + X.card * (X.card - 5) := by
    exact_mod_cast sum_posAt hX h8 hall g
  have c3 : ∑ p ∈ X, ∑ T ∈ hole X p, ((inn X p T).card : ℝ) = X.card * (2 * (X.card - 4) - 2) := by
    rw [sum_congr rfl fun p hp => show ∑ T ∈ hole X p, ((inn X p T).card : ℝ) = 2 * (X.card - 4) - 2 by
      have : ∑ T ∈ hole X p, ((inn X p T).card : ℝ) = 2 * (hole X p).card - 2 := by exact_mod_cast sum_inn hX h8 hall hp
      rw [this, ch p hp], sum_const, nsmul_eq_mul]
  have c4 : ∑ p ∈ X, ∑ T ∈ hole X p, (if (inn X p T).card = 1 then W.c0 / 2 else 0)
      = W.c0 / 2 * ((∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card : ℕ) : ℝ) := by
    push_cast; rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have c5 : ∑ p ∈ X, ∑ T ∈ hole X p, (if EvenP C T p then (21 : ℝ) else 0) = 21 * evenH X C := by
    unfold evenH; push_cast; rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have c6 : ∑ p ∈ X, ∑ T ∈ hole X p, (if Pat C p T then (0 : ℝ) else 4) = 4 * numNP X C := by
    unfold numNP; push_cast; rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter_add_sum_filter_not (hole X p) (fun T => Pat C p T), sum_congr rfl fun T hT => ite_eq_left (mem_filter.mp hT).2,
      sum_congr (s₁ := (hole X p).filter fun T => ¬ Pat C p T) rfl fun T hT => ite_eq_right (mem_filter.mp hT).2]
    rw [sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]
  have c7 : ∑ p ∈ X, ∑ T ∈ hole X p, (negF X C p T : ℝ) = 4 * numNeg X C := by exact_mod_cast sum_negF (C := C) hX h8 hall
  have c8 : ∑ p ∈ X, ∑ T ∈ hole X p, (dfc C p T : ℝ) = ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) := by push_cast; rfl
  have F : (2 : ℝ) * (tets X).card = (X.card : ℝ) ^ 2 - 3 * X.card := by exact_mod_cast card_tets hall hX (by omega)
  have key : ∑ p ∈ X, ∑ T ∈ hole X p,
      (W.al + W.be * (4 - (posAt C p T : ℝ)) + W.de * (((inn X p T).card : ℝ) - 2)
        - (if (inn X p T).card = 1 then W.c0 / 2 else 0) + 70 * (dfc C p T : ℝ) + (if EvenP C T p then 21 else 0)
        - (if Pat C p T then 0 else 4) + negF X C p T * ((151 - 4 * W.be) / 4))
      = (W.al + 4 * W.be - 2 * W.de) * ∑ p ∈ X, ∑ _T ∈ hole X p, (1 : ℝ) - W.be * ∑ p ∈ X, ∑ T ∈ hole X p, (posAt C p T : ℝ)
        + W.de * ∑ p ∈ X, ∑ T ∈ hole X p, ((inn X p T).card : ℝ) - ∑ p ∈ X, ∑ T ∈ hole X p, (if (inn X p T).card = 1 then W.c0 / 2 else 0)
        + 70 * ∑ p ∈ X, ∑ T ∈ hole X p, (dfc C p T : ℝ) + ∑ p ∈ X, ∑ T ∈ hole X p, (if EvenP C T p then (21 : ℝ) else 0)
        - ∑ p ∈ X, ∑ T ∈ hole X p, (if Pat C p T then (0 : ℝ) else 4)
        + ((151 - 4 * W.be) / 4) * ∑ p ∈ X, ∑ T ∈ hole X p, (negF X C p T : ℝ) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun T _ => by ring
  rw [key, c1, c2, c3, c4, c5, c6, c7, c8] at s2
  have n3' : ((pairs3 X).card : ℝ) ≤ ((∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card : ℕ) : ℝ) := by exact_mod_cast n3
  have n4 : ((∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card : ℕ) : ℝ) = (pairs3 X).card :=
    le_antisymm (by exact_mod_cast pairs3_ge hX h8 hall) n3'
  have m := le_of_eq (congrArg (fun t : ℝ => W.c0 / 2 * t) n4.symm)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have t := s0.trans (s1.le.trans s2)
  generalize ((∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card : ℕ) : ℝ) = j1 at *
  generalize ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) = dd at *
  have F' : ((tets X).card : ℝ) = ((X.card : ℝ) ^ 2 - 3 * X.card) / 2 := by linarith
  have N' : ((pairsN X).card : ℝ) = (X.card : ℝ) * X.card - X.card - (pairs3 X).card := by linarith
  rw [F'] at t; rw [N']; unfold Wts.eps
  change _ + ∑ e ∈ pairsN X, w e ≤ _
  linarith

end
/-- **The theorem of P881, section 7.** (`eps ≤ 70` is used for `V = 7` only; the page does not mention it.) -/
def Section7 : Prop := ∀ (W : Wts) (L : PatList), Budget W → W.eps ≤ 70 →
  45 ≤ 595 + 4 * W.al + 5 * W.be + 2 * W.de - W.c0 / 2 → PPrice L → HFin W L → PricedBound W.eps

section

variable {X : Finset V5} {C : V5 → V4} {u : V4} {W : Wts} {L : PatList}

/-- the number `G(pq)` with the damages cut at 3 is not negative -/
lemma star_ge (hP : PPrice L) (hH : HFin W L) {p q : V5} (s : Star X C p q) :
    0 ≤ - W.c0 + ∑ T ∈ fan X p q, wtP W X C p q T + ∑ T ∈ fan X q p, wtP W X C q p T + ∑ S ∈ ball X p q, (dmg X C p q S : ℝ) := by
  refine (hH X C p q s (fun S => min 3 (dmg X C p q S)) (fun S => min_le_left _ _) fun O r h => ?_).trans ?_
  · have a := hP X C p q s O r h
    have b := L.le3 X C p q O r h.2.2.2.2
    by_cases k : ∃ S ∈ O, 3 ≤ dmg X C p q S
    · obtain ⟨S, hS, h3⟩ := k
      have := single_le_sum (f := fun S => min 3 (dmg X C p q S)) (fun _ _ => Nat.zero_le _) hS
      omega
    · push Not at k
      rw [sum_congr rfl fun S hS => show min 3 (dmg X C p q S) = dmg X C p q S from min_eq_right (k S hS).le]; exact a
  · refine add_le_add le_rfl (sum_le_sum fun S _ => ?_)
    exact_mod_cast min_le_right 3 (dmg X C p q S)

open Classical in
/-- **Lemma 3 of P881**, for one general map: `70(2V² - 12d) ≥ eps V² + V(595 + 4al + 5be + 2de - c0/2) - 315`. -/
theorem lemma3 (B : Budget W) (hP : PPrice L) (hH : HFin W L) (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (h5 : 5 ≤ X.card)
    (g : GenU X C u) (hgen : General X C u) :
    W.eps * (X.card : ℝ) ^ 2 + X.card * (595 + 4 * W.al + 5 * W.be + 2 * W.de - W.c0 / 2) - 315
      ≤ 70 * (2 * (X.card : ℝ) ^ 2 - 12 * shapeDegree X hX h5 C u) := by
  have l1 := lemma1 hX (by omega) h5 hall g hgen
  have sw := sum_weights hX h8 hall B g.g4
  have sd := sum_dmg (C := C) hX (by omega)
  have ep := even_prices (X := X) (C := C)
  have eh := evenH_le (C := C) hX
  let w : V5 × V5 → ℝ := fun e => ∑ T ∈ fan X e.1 e.2, wtP W X C e.1 e.2 T
  have s := sum_nonneg fun e (he : e ∈ pairsN X) => by
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp h1
    exact star_ge hP hH (p := e.1) (q := e.2) ⟨hX, h8, hall, g.g4, hp, hq, hpq, h2⟩
  have sym : ∑ e ∈ pairsN X, w (e.2, e.1) = ∑ e ∈ pairsN X, w e := by
    unfold pairsN; rw [sum_filter, sum_filter, ← sum_swapR fun e => if ¬ edgeDeg X e.1 e.2 = 3 then w e else 0]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp he
    exact if_congr (by rw [edgeDeg_comm hX h8 hp hq hpq]) rfl rfl
  have e1 : ∑ e ∈ pairsN X, (- W.c0 + ∑ T ∈ fan X e.1 e.2, wtP W X C e.1 e.2 T + ∑ T ∈ fan X e.2 e.1, wtP W X C e.2 e.1 T
      + ∑ S ∈ ball X e.1 e.2, (dmg X C e.1 e.2 S : ℝ))
      = 2 * ∑ e ∈ pairsN X, (- W.c0 / 2 + w e) + ((∑ e ∈ pairsN X, ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S : ℕ) : ℝ) := by
    change ∑ e ∈ pairsN X, (- W.c0 + w e + w (e.2, e.1) + ∑ S ∈ ball X e.1 e.2, (dmg X C e.1 e.2 S : ℝ)) = _
    push_cast
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sym, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  rw [e1] at s
  have sd' : ((∑ e ∈ pairsN X, ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S : ℕ) : ℝ) ≤
      2 * (24 * numNeg X C + 4 * numNP X C + 3 * (evL X C 2).card + (evL X C 3).card) := by exact_mod_cast sd
  have eh' : (evenH X C : ℝ) ≤ (evL X C 1).card := by exact_mod_cast eh
  have n2 : (0 : ℝ) ≤ (evL X C 2).card := Nat.cast_nonneg _
  change ∑ e ∈ pairsN X, (- W.c0 / 2 + w e) ≤ _ at sw
  rw [l1]
  generalize ((∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) : ℝ) = dd at *
  generalize ((∑ e ∈ pairsN X, ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S : ℕ) : ℝ) = dm at *
  generalize ∑ e ∈ pairsN X, (- W.c0 / 2 + w e) = ww at *
  linarith

/-- the bound for `d` -/
lemma one_side (B : Budget W) (h45 : 45 ≤ 595 + 4 * W.al + 5 * W.be + 2 * W.de - W.c0 / 2) (hP : PPrice L) (hH : HFin W L) (hX : Config X)
    (h5 : 5 ≤ X.card) (hall : AllEdges X) (h8 : 8 ≤ X.card) (z : V4) (hC : General X C z) :
    (shapeDegree X hX h5 C z : ℝ) ≤ (1 / 6 - W.eps / 840) * (X.card : ℝ) ^ 2 := by
  obtain ⟨C', x, T, e⟩ := exists_total hX h5 (hall.verts hX h5) hC
  have g : GenU X C' z := ⟨T.t4, T.tz⟩
  have hgen : General X C' z := by
    intro a b c d hf
    have hs := hf.1
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Surface.facet_ne (K := surf X hX h5) (mem_facets.mpr hf)
    have ha := hs (show a ∈ _ by simp)
    have hb := hs (show b ∈ _ by simp)
    have hc := hs (show c ∈ _ by simp)
    have hd := hs (show d ∈ _ by simp)
    refine ⟨T.t4 a ha b hb c hc d hd n1 n2 n3 n4 n5 n6, T.tz b hb c hc d hd n4 n5 n6, ?_, ?_, ?_⟩
    · rw [D_swap12]; exact neg_ne_zero.mpr (T.tz a ha c hc d hd n2 n3 n6)
    · rw [D_swap23, D_swap12, neg_neg]; exact T.tz a ha b hb d hd n1 n3 n5
    · rw [D_swap34, D_swap23, D_swap12, neg_neg]; exact neg_ne_zero.mpr (T.tz a ha b hb c hc n1 n2 n4)
  have h := lemma3 B hP hH hX h8 hall h5 g hgen
  rw [e] at h
  have n0 : (8 : ℝ) ≤ X.card := by exact_mod_cast h8
  have k := mul_le_mul_of_nonneg_left h45 (show (0 : ℝ) ≤ X.card by linarith)
  linarith

/-- **The theorem of P881, section 7**: the bound follows from (P-price) and (H). -/
theorem section7 : Section7 := by
  intro W L B he h45 hP hH X hX h5 C z h7 hall hC
  rcases Nat.lt_or_ge X.card 8 with h | h
  · have t := twelve_degree_le hX h5 (by omega) (hall.verts hX h5) hC
    have t' : (12 : ℝ) * |(shapeDegree X hX h5 C z : ℝ)| ≤ 2 * (X.card : ℝ) ^ 2 - 7 * X.card := by exact_mod_cast t
    have a : (X.card : ℝ) = 7 := by exact_mod_cast (show X.card = 7 by omega)
    rw [a] at t' ⊢; linarith
  · have a := one_side B h45 hP hH hX h5 hall h z hC
    have b := one_side B h45 hP hH hX h5 hall h _ hC.refl
    rw [degree_refl hX h5] at b
    push_cast at b
    exact abs_le.mpr ⟨by linarith, a⟩

end
/-- with the weights of CERT2 only (P-price) and (H) are left (for a list `L` of patterns) -/
theorem cert2_from (L : PatList) (hP : PPrice L) (hH : HFin cert2 L) : PricedBound (523987 / 20000000) := by
  have e : cert2.eps = 523987 / 20000000 := by unfold Wts.eps cert2; norm_num
  rw [← e]
  exact section7 cert2 L cert2_budget (by rw [e]; norm_num) (by unfold cert2; norm_num) hP hH

end Shapes.P707.Priced.Q
#print axioms Shapes.P707.Priced.Q.pairs3_ge
#print axioms Shapes.P707.Priced.Q.cert2_from
