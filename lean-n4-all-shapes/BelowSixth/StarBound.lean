import BelowSixth.BallTree2

/-!
# P707, step 2, part 14: the bound for one star, and how often a bad fact is used in one star (Lemma L', first half)
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q : V5}

lemma wt_ge (T : Finset V5) : -21 ≤ wt X C p q T := by
  unfold wt; split_ifs <;> norm_num

open Classical in
/-- the triangles of the two fans that are not clean -/
noncomputable def unclean (X : Finset V5) (C : V5 → V4) (p q : V5) : ℕ :=
  ((fan X p q).filter fun T => ¬ Clean X C p T).card + ((fan X q p).filter fun T => ¬ Clean X C q T).card

open Classical in
/-- facts that a star can use: at most 8 corners beyond, all corners among `p`, `q` and the ring -/
noncomputable def starFacts (X : Finset V5) (C : V5 → V4) (p q : V5) : Finset (Finset V5 × Finset V5) :=
  ((X.powersetCard 4) ×ˢ X.powerset).filter fun f => Beyond X f.1 f.2 ∧ ¬ Right X C f.1 f.2 ∧ f.2.card ≤ 8 ∧
    (p ∈ f.1 ∪ f.2 ∨ q ∈ f.1 ∪ f.2) ∧ f.1 ∪ f.2 ⊆ insert p (insert q (ring' X p q))

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
  (hk : edgeDeg X p q ≠ 3)
include hX h8 hall hp hq hpq hk

/-- the whole star: `F10 = -100 +` weights on the ball -/
lemma F10_eq : F10 X C p q = -100 + partWt X C p q (ball X p q) := by
  classical
  have hk' : edgeDeg X q p ≠ 3 := by rwa [← edgeDeg_comm hX h8 hp hq hpq]
  have s1 := sum_border hX h8 hall hp hq hpq hk (fun T => wt X C p q T)
  have s2 := sum_border hX h8 hall hq hp hpq.symm hk' (fun T => wt X C q p T)
  rw [ball_comm (p := q) (q := p)] at s2
  unfold F10 partWt
  simp only [sum_add_distrib]
  rw [← s1, ← s2]; ring

lemma partWt_union {U V : Finset (Finset V5)} (d : Disjoint U V) :
    partWt X C p q (U ∪ V) = partWt X C p q U + partWt X C p q V := by
  unfold partWt; rw [sum_union d]

open Classical in
/-- number of faces of tetrahedra of `Z` that are glued to tetrahedra of the ball -/
lemma parts_bound (hLB : LocalBound) (h20 : 20 ≤ X.card) (g : Gen4 X C) (Z : Finset (Finset V5)) (hZ : Z ⊆ ball X p q)
    (hclean : ∀ S ∈ ball X p q, S ∉ Z → ∀ a ∈ S, (insert q (S.erase a) ∈ fan X p q → Clean X C p (insert q (S.erase a))) ∧
      (insert p (S.erase a) ∈ fan X q p → Clean X C q (insert p (S.erase a))))
    (hbad : ∀ A ⊆ ball X p q, Disjoint A Z → ¬ BadPart X C p q A) :
    ∀ (n : ℕ) (W : Finset (Finset V5)), W.card = n → W ⊆ ball X p q → Disjoint W Z →
      (∀ S ∈ W, ∀ S' ∈ ball X p q, S' ∉ Z → (S ∩ S').card = 3 → S' ∈ W) →
      (if W.Nonempty then 101 else 0) - 200 * ((∑ S ∈ W, (S.filter fun a => ∃ S' ∈ Z, S.erase a ⊆ S').card : ℕ) : ℤ)
        ≤ partWt X C p q W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW dZ hcl
    rcases W.eq_empty_or_nonempty with rfl | hne
    · simp [partWt]
    -- a smallest closed part of `W`
    let P := W.powerset.filter fun U => U.Nonempty ∧ ∀ S ∈ U, ∀ S' ∈ W, (S ∩ S').card = 3 → S' ∈ U
    have hP : P.Nonempty := ⟨W, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, hne, fun _ _ S' h _ => h⟩⟩
    obtain ⟨U, hU, hmin⟩ := exists_min_image P card hP
    obtain ⟨u1, u2, u3⟩ := mem_filter.mp hU
    have u1 := mem_powerset.mp u1
    have cU : Conn U := by
      intro V hV hVne hVcl
      have m : V ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (hV.trans u1), hVne, fun S hS S' hS' h =>
        hVcl S hS S' (u3 S (hV hS) S' hS' h) h⟩
      exact eq_of_subset_of_card_le hV (hmin _ m)
    have dU : Disjoint U Z := disjoint_of_subset_left u1 dZ
    have key := hLB X C p q U hX h20 hall g hp hq hpq (u1.trans hW) u2 cU
      (fun S hS a ha => hclean S (hW (u1 hS)) (disjoint_left.mp dU hS) a ha)
      (fun A hA => hbad A ((hA.trans u1).trans hW) (disjoint_of_subset_left hA dU))
    -- open ends of `U` lead to `Z`
    have oe : openEnds X p q U = ∑ S ∈ U, (S.filter fun a => ∃ S' ∈ Z, S.erase a ⊆ S').card := by
      unfold openEnds
      refine sum_congr rfl fun S hS => ?_
      congr 1
      refine filter_congr fun a ha => ?_
      have c4 := ball4 hX h8 hall hp hq hpq hk (hW (u1 hS))
      constructor
      · rintro ⟨S', h1, h2, h3⟩
        refine ⟨S', ?_, h3⟩
        by_contra hn
        have ne : S ≠ S' := fun e => h2 (e ▸ hS)
        have ad := (adj_of (by rw [card_erase_of_mem ha, c4.1]) c4.1 (ball4 hX h8 hall hp hq hpq hk h1).1 (erase_subset _ _) h3 ne).1
        exact h2 (u3 S hS S' (hcl S (u1 hS) S' h1 hn ad) ad)
      · rintro ⟨S', h1, h3⟩
        exact ⟨S', hZ h1, fun h => disjoint_left.mp dU h h1, h3⟩
    rw [oe] at key
    -- the rest
    have hlt : (W \ U).card < n := by
      rw [card_sdiff_of_subset u1, hn]
      have := card_pos.mpr u2; have := card_le_card u1; omega
    have rest := ih _ hlt (W \ U) rfl (sdiff_subset.trans hW) (disjoint_of_subset_left sdiff_subset dZ) (by
      intro S hS S' hS' hSZ h
      obtain ⟨s1, s2⟩ := mem_sdiff.mp hS
      refine mem_sdiff.mpr ⟨hcl S s1 S' hS' hSZ h, fun h' => s2 (u3 S' h' S s1 (by rwa [inter_comm]))⟩)
    have dUW : Disjoint U (W \ U) := disjoint_sdiff
    have e1 := partWt_union (C := C) hX h8 hall hp hq hpq hk dUW
    have e2 := sum_union (f := fun S => (S.filter fun a => ∃ S' ∈ Z, S.erase a ⊆ S').card) dUW
    rw [union_sdiff_of_subset u1] at e1 e2
    rw [e1, e2, ite_eq_left hne]
    have : (0 : ℤ) ≤ if (W \ U).Nonempty then 101 else 0 := by split_ifs <;> norm_num
    push_cast at *
    linarith

open Classical in
/-- **The bound for one star.**  `Z` = tetrahedra of bad parts and those with a triangle that is not clean. -/
lemma star_bound (hLB : LocalBound) (h20 : 20 ≤ X.card) (g : Gen4 X C) :
    1 - 901 * ((7 * (2 * (starFacts X C p q).card) + unclean X C p q : ℕ) : ℤ) ≤ F10 X C p q := by
  have hk' : edgeDeg X q p ≠ 3 := by rwa [← edgeDeg_comm hX h8 hp hq hpq]
  have tr := ball_tree hX h8 hall hp hq hpq hk
  obtain ⟨bc1, bc2⟩ := ball_corners hX h8 hall hp hq hpq hk
  set B := ball X p q with hB
  -- a largest family of disjoint bad parts
  let Fam := B.powerset.powerset.filter fun 𝓕 : Finset (Finset (Finset V5)) =>
    (∀ A ∈ 𝓕, BadPart X C p q A) ∧ ∀ A ∈ 𝓕, ∀ A' ∈ 𝓕, A ≠ A' → Disjoint A A'
  have hFam : Fam.Nonempty := ⟨∅, mem_filter.mpr ⟨by simp, by simp, by simp⟩⟩
  obtain ⟨𝓕, hF, hmax⟩ := exists_max_image Fam card hFam
  obtain ⟨f0, f1, f2⟩ := mem_filter.mp hF
  -- the facts behind the parts
  have ex : ∀ A ∈ 𝓕, ∃ f : Finset V5 × Finset V5, Usable X p q A f.1 f.2 ∧ ¬ Right X C f.1 f.2 := fun A hA => by
    obtain ⟨_, _, _, _, T, B', h⟩ := f1 A hA; exact ⟨(T, B'), h⟩
  choose! φ φ1 φ2 using ex
  have four : ∀ {A}, A ∈ 𝓕 → ∀ S ∈ A, S.card = 4 := fun {A} hA S hS => tr.c4 S ((f1 A hA).1 hS)
  have mem : ∀ A ∈ 𝓕, φ A ∈ starFacts X C p q := by
    intro A hA
    obtain ⟨b1, b2, b3, b4, _⟩ := f1 A hA
    obtain ⟨u1, u2, u3, u4⟩ := φ1 A hA
    have cc := conn_corners b3 (four hA) b2
    have c1 : ((φ A).1 ∪ (φ A).2).card = 4 + (φ A).2.card := by
      rw [card_union_of_disjoint, u1.2.1]
      exact disjoint_left.mpr fun x h h' => (mem_sdiff.mp (u1.2.2.1 h')).2 h
    have c2 := card_le_card u2
    have c3 := card_insert_le p (insert q (A.biUnion id))
    have c4 := card_insert_le q (A.biUnion id)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨u1.1, u1.2.1⟩,
      mem_powerset.mpr (u1.2.2.1.trans sdiff_subset)⟩, u1, φ2 A hA, by omega, u3, u2.trans ?_⟩
    refine insert_subset_insert _ (insert_subset_insert _ ?_)
    rw [← bc1]; exact biUnion_subset_biUnion_of_subset_left _ b1
  -- every fact is used at most twice
  have twice : ∀ f ∈ starFacts X C p q, (𝓕.filter fun A => φ A = f).card ≤ 2 := by
    intro f _
    by_contra! h3
    obtain ⟨A1, A2, A3, a1, a2, a3, n12, n13, n23⟩ := two_lt_card_iff.mp h3
    obtain ⟨m1, e1⟩ := mem_filter.mp a1
    obtain ⟨m2, e2'⟩ := mem_filter.mp a2
    obtain ⟨m3, e3⟩ := mem_filter.mp a3
    have d12 := f2 _ m1 _ m2 n12
    have d13 := f2 _ m1 _ m3 n13
    have d23 := f2 _ m2 _ m3 n23
    have us : ∀ A ∈ 𝓕, φ A = f → Usable X p q A f.1 f.2 := fun A h e => e ▸ φ1 A h
    have U1 := us _ m1 e1
    have U2 := us _ m2 e2'
    have U3 := us _ m3 e3
    obtain ⟨T, B'⟩ := f
    simp only at U1 U2 U3
    by_cases sp : B' = ∅ ∧ p ∈ T ∧ q ∈ T
    · -- the fact `p q c c'`: only two fan triangles
      obtain ⟨s1, s2, s3⟩ := sp
      set e := (T.erase p).erase q with he
      have ce : e.card = 2 := by
        rw [he, card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, s3⟩), card_erase_of_mem s2, U1.1.2.1]
      have pe : p ∉ e := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
      have eX : e ⊆ X := ((erase_subset _ _).trans (erase_subset _ _)).trans U1.1.1
      have tri : ∀ A ∈ 𝓕, Usable X p q A T B' → ∃ S ∈ A, ∃ τ ∈ sideTri X p q e, τ ⊆ S := by
        intro A hA hU
        obtain ⟨S, hS, a, ha, h1, h2⟩ := hU.2.2.2 s1 s2 s3
        have hSB := (f1 A hA).1 hS
        have c4 := ball4 hX h8 hall hp hq hpq hk hSB
        exact ⟨S, hS, S.erase a, mem_sideTri.mpr ⟨⟨(erase_subset _ _).trans c4.2.1, by rw [card_erase_of_mem ha, c4.1]⟩, h1,
          (fanTri_iff hX h8 hall hp hq hpq hk hSB).mpr h2⟩, erase_subset _ _⟩
      obtain ⟨S1, k1, τ1, t1, r1⟩ := tri _ m1 U1
      obtain ⟨S2, k2, τ2, t2, r2⟩ := tri _ m2 U2
      obtain ⟨S3, k3, τ3, t3, r3⟩ := tri _ m3 U3
      have ne : ∀ {τ τ' S S' : Finset V5} {A A' : Finset (Finset V5)}, A ∈ 𝓕 → A' ∈ 𝓕 → Disjoint A A' → S ∈ A → S' ∈ A' →
          τ ∈ sideTri X p q e → τ ⊆ S → τ' ⊆ S' → τ ≠ τ' := by
        intro τ τ' S S' A A' hA hA' hd hS hS' ht h h' eq
        have m := mem_sideTri.mp ht
        have := fan_one hX h8 hall hp hq hpq hk m.1.2 m.2.2 ((f1 A hA).1 hS) ((f1 A' hA').1 hS') h (eq ▸ h')
        exact disjoint_left.mp hd hS (this ▸ hS')
      have two := side_two hX h8 hall hp hq hpq hk ce pe (notMem_erase _ _) eX ⟨τ1, t1⟩
      have : ({τ1, τ2, τ3} : Finset (Finset V5)).card ≤ 2 := by
        rw [← two]; refine card_le_card fun x hx => ?_
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne m1 m2 d12 k1 k2 t1 r1 r2, ne m1 m3 d13 k1 k3 t1 r1 r3⟩), card_pair (ne m2 m3 d23 k2 k3 t2 r2 r3)] at this
      omega
    · -- three ring corners
      have dTB : Disjoint T B' := disjoint_left.mpr fun x h h' => (mem_sdiff.mp (U1.1.2.2.1 h')).2 h
      have cTB : (T ∪ B').card = 4 + B'.card := by rw [card_union_of_disjoint dTB, U1.1.2.1]
      set R := ((T ∪ B').erase p).erase q with hR
      have cR : 3 ≤ R.card := by
        have a1 := pred_card_le_card_erase (s := T ∪ B') (a := p)
        have a2 := pred_card_le_card_erase (s := (T ∪ B').erase p) (a := q)
        rcases B'.eq_empty_or_nonempty with h0 | h0
        · have : ¬ (p ∈ T ∧ q ∈ T) := fun h => sp ⟨h0, h⟩
          rw [h0, union_empty] at a1 a2 hR
          have c4 := U1.1.2.1
          by_cases hpT : p ∈ T
          · have hqT : q ∉ T.erase p := fun h => this ⟨hpT, (mem_erase.mp h).2⟩
            rw [hR, erase_eq_of_notMem hqT]; omega
          · rw [hR, erase_eq_of_notMem hpT]; rw [erase_eq_of_notMem hpT] at a2; omega
        · have := card_pos.mpr h0; rw [hR]; omega
      obtain ⟨τ, hτ, c3⟩ := exists_subset_card_eq cR
      have tch : ∀ A, Usable X p q A T B' → ∀ c ∈ τ, ∃ S ∈ A, c ∈ S := by
        intro A hU c hc
        have h := hτ hc
        rw [hR, mem_erase, mem_erase] at h
        have := hU.2.1 h.2.2
        rw [mem_insert, mem_insert] at this
        obtain ⟨S, h1, h2⟩ := mem_biUnion.mp ((this.resolve_left h.2.1).resolve_left h.1)
        exact ⟨S, h1, h2⟩
      refine tr.not_three c3 (fun c hc => bc2 c ?_) (f1 _ m1).1 (f1 _ m2).1 (f1 _ m3).1 d12 d13 d23 (f1 _ m1).2.2.1 (f1 _ m2).2.2.1
        (f1 _ m3).2.2.1 (tch _ U1) (tch _ U2) (tch _ U3)
      obtain ⟨S, h1, h2⟩ := tch _ U1 c hc
      exact mem_biUnion.mpr ⟨S, (f1 _ m1).1 h1, h2⟩
  have c𝓕 : 𝓕.card ≤ 2 * (starFacts X C p q).card := by
    have := card_le_mul_card_image_of_maps_to (s := 𝓕) (t := starFacts X C p q) (f := φ) mem 2 twice
    exact this
  -- the set `Z`
  let Z0 := 𝓕.biUnion id
  let bd : Finset V5 → Prop := fun S => ∃ a ∈ S, (insert q (S.erase a) ∈ fan X p q ∧ ¬ Clean X C p (insert q (S.erase a))) ∨
    (insert p (S.erase a) ∈ fan X q p ∧ ¬ Clean X C q (insert p (S.erase a)))
  let Z1 := B.filter bd
  let Z := Z0 ∪ Z1
  have z0 : Z0 ⊆ B := by
    intro S hS; obtain ⟨A, h1, h2⟩ := mem_biUnion.mp hS; exact (f1 A h1).1 h2
  have hZ : Z ⊆ B := union_subset z0 (filter_subset _ _)
  have cZ0 : Z0.card ≤ 7 * 𝓕.card := by
    rw [mul_comm]; exact card_biUnion_le_card_mul _ _ _ fun A hA => (f1 A hA).2.2.2.1
  have cZ1 : Z1.card ≤ unclean X C p q := by
    have s1 := sum_border hX h8 hall hp hq hpq hk (fun T => if Clean X C p T then 0 else 1)
    have s2 := sum_border hX h8 hall hq hp hpq.symm hk' (fun T => if Clean X C q T then 0 else 1)
    rw [ball_comm (p := q) (q := p)] at s2
    have u : (unclean X C p q : ℤ) = ∑ T ∈ fan X p q, (if Clean X C p T then 0 else 1)
        + ∑ T ∈ fan X q p, (if Clean X C q T then 0 else 1) := by
      unfold unclean; rw [card_filter, card_filter]; push_cast
      congr 1 <;> exact sum_congr rfl fun T _ => by split_ifs <;> simp_all
    have : (Z1.card : ℤ) ≤ unclean X C p q := by
      rw [u, ← s1, ← s2, ← sum_add_distrib, card_filter]; push_cast
      refine sum_le_sum fun S _ => ?_
      have n1 : ∀ a ∈ S, (0 : ℤ) ≤ if insert q (S.erase a) ∈ fan X p q then (if Clean X C p (insert q (S.erase a)) then 0 else 1) else 0 :=
        fun a _ => by split_ifs <;> norm_num
      have n2 : ∀ a ∈ S, (0 : ℤ) ≤ if insert p (S.erase a) ∈ fan X q p then (if Clean X C q (insert p (S.erase a)) then 0 else 1) else 0 :=
        fun a _ => by split_ifs <;> norm_num
      by_cases h : bd S
      · rw [ite_eq_left h]
        obtain ⟨a, ha, h | h⟩ := h
        · have := single_le_sum n1 ha
          rw [ite_eq_left h.1, ite_eq_right h.2] at this
          linarith [sum_nonneg n2]
        · have := single_le_sum n2 ha
          rw [ite_eq_left h.1, ite_eq_right h.2] at this
          linarith [sum_nonneg n1]
      · rw [ite_eq_right h]; linarith [sum_nonneg n1, sum_nonneg n2]
    exact_mod_cast this
  have cZ : Z.card ≤ 7 * (2 * (starFacts X C p q).card) + unclean X C p q := by
    have := card_union_le Z0 Z1
    change Z.card ≤ _ at this
    omega
  -- the parts outside `Z`
  have hcl : ∀ S ∈ B, S ∉ Z → ∀ a ∈ S, (insert q (S.erase a) ∈ fan X p q → Clean X C p (insert q (S.erase a))) ∧
      (insert p (S.erase a) ∈ fan X q p → Clean X C q (insert p (S.erase a))) := by
    intro S hS hSZ a ha
    have : ¬ bd S := fun h => hSZ (mem_union_right _ (mem_filter.mpr ⟨hS, h⟩))
    constructor
    · intro h; by_contra hn; exact this ⟨a, ha, Or.inl ⟨h, hn⟩⟩
    · intro h; by_contra hn; exact this ⟨a, ha, Or.inr ⟨h, hn⟩⟩
  have hbad : ∀ A ⊆ B, Disjoint A Z → ¬ BadPart X C p q A := by
    intro A hA hd hbA
    have hd0 : ∀ A' ∈ 𝓕, Disjoint A A' := fun A' hA' => disjoint_left.mpr fun S h h' =>
      disjoint_left.mp hd h (mem_union_left _ (mem_biUnion.mpr ⟨A', hA', h'⟩))
    have hn : A ∉ 𝓕 := fun h => by
      obtain ⟨S, hS⟩ := hbA.2.1
      exact disjoint_left.mp (hd0 A h) hS hS
    have m : insert A 𝓕 ∈ Fam := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr hA) (mem_powerset.mp f0)), ?_, ?_⟩
      · intro A' h; rcases mem_insert.mp h with rfl | h
        exacts [hbA, f1 A' h]
      · intro A1 h1 A2 h2 h12
        rcases mem_insert.mp h1 with e1 | h1 <;> rcases mem_insert.mp h2 with e2 | h2
        · exact absurd (e1.trans e2.symm) h12
        · rw [e1]; exact hd0 A2 h2
        · rw [e2]; exact (hd0 A1 h1).symm
        · exact f2 A1 h1 A2 h2 h12
    have := hmax _ m
    rw [card_insert_of_notMem hn] at this; omega
  have pb := parts_bound hX h8 hall hp hq hpq hk hLB h20 g Z hZ hcl hbad _ (B \ Z) rfl sdiff_subset sdiff_disjoint
    (fun S _ S' hS' hSZ _ => mem_sdiff.mpr ⟨hS', hSZ⟩)
  have F := F10_eq (C := C) hX h8 hall hp hq hpq hk
  rw [F, ← hB]
  rcases Z.eq_empty_or_nonempty with hZ0 | hZne
  · -- no exceptions
    have hBne : B.Nonempty := by
      have := card_ball hX h8 hp hq hpq hall
      have : 3 ≤ edgeDeg X p q := by omega
      exact card_pos.mp (by rw [← hB] at *; omega)
    rw [hZ0, sdiff_empty, ite_eq_left hBne] at pb
    have : ∑ S ∈ B, (S.filter fun a => ∃ S' ∈ (∅ : Finset (Finset V5)), S.erase a ⊆ S').card = 0 :=
      sum_eq_zero fun S _ => by rw [card_eq_zero, filter_eq_empty_iff]; simp
    rw [this] at pb
    have : (0 : ℤ) ≤ ((7 * (2 * (starFacts X C p q).card) + unclean X C p q : ℕ) : ℤ) := Nat.cast_nonneg _
    push_cast at *; linarith
  · -- weights on `Z`, and glued triangles towards `Z`
    have e := partWt_union (C := C) hX h8 hall hp hq hpq hk (U := B \ Z) (V := Z) sdiff_disjoint
    rw [sdiff_union_of_subset hZ] at e
    -- every tetrahedron of `Z` pays at most 800
    let gl : Finset V5 → ℕ := fun S' => (S'.filter fun a => ¬ FanTri X p q (S'.erase a)).card
    have g1 : ∑ S ∈ B \ Z, (S.filter fun a => ∃ S' ∈ Z, S.erase a ⊆ S').card ≤ ∑ S' ∈ Z, gl S' := by
      have a : ∀ S ∈ B \ Z, (S.filter fun a => ∃ S' ∈ Z, S.erase a ⊆ S').card ≤ (Z.filter fun S' => Adj S S').card := by
        intro S hS
        obtain ⟨hS, hSZ⟩ := mem_sdiff.mp hS
        have c4 := tr.c4 S hS
        have ch : ∀ a ∈ S.filter (fun a => ∃ S' ∈ Z, S.erase a ⊆ S'), ∃ S' ∈ Z, S.erase a ⊆ S' := fun a ha => (mem_filter.mp ha).2
        choose! f h1 h2 using ch
        have h3 : ∀ a ∈ S.filter (fun a => ∃ S' ∈ Z, S.erase a ⊆ S'), Adj S (f a) ∧ S ∩ f a = S.erase a := fun a ha =>
          adj_of (by rw [card_erase_of_mem (mem_filter.mp ha).1, c4]) c4 (tr.c4 _ (hZ (h1 a ha))) (erase_subset _ _) (h2 a ha)
            fun e => hSZ (e ▸ h1 a ha)
        refine card_le_card_of_injOn f (fun a ha => mem_coe.mpr (mem_filter.mpr ⟨h1 a ha, (h3 a ha).1⟩)) ?_
        intro a ha b hb hab
        by_contra hne
        have : a ∈ S.erase b := mem_erase.mpr ⟨hne, (mem_filter.mp ha).1⟩
        rw [← (h3 b hb).2, ← hab, (h3 a ha).2] at this
        exact (mem_erase.mp this).1 rfl
      refine (sum_le_sum a).trans ?_
      have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B \ Z) (t := Z) (fun S S' => Adj S S')
      refine h.le.trans (sum_le_sum fun S' hS' => ?_)
      change _ ≤ (S'.filter fun a => ¬ FanTri X p q (S'.erase a)).card
      rw [glued_card hX h8 hall hp hq hpq hk (hZ hS')]
      refine card_le_card fun S hS => ?_
      obtain ⟨s1, s2⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨sdiff_subset s1, s2.symm⟩
    have g2 : -(800 * (Z.card : ℤ)) ≤ partWt X C p q Z - 200 * (∑ S' ∈ Z, gl S' : ℕ) := by
      unfold partWt; push_cast
      rw [mul_sum, ← sum_sub_distrib]
      have : -(800 * (Z.card : ℤ)) = ∑ S' ∈ Z, (-800 : ℤ) := by rw [sum_const, nsmul_eq_mul]; ring
      rw [this]
      refine sum_le_sum fun S hS => ?_
      have hSB := hZ hS
      have e4 : (-800 : ℤ) = ∑ a ∈ S, (-200 : ℤ) := by rw [sum_const, tr.c4 S hSB]; norm_num
      have e5 : (200 : ℤ) * gl S = ∑ a ∈ S, if ¬ FanTri X p q (S.erase a) then (200 : ℤ) else 0 := by
        change (200 : ℤ) * ((S.filter fun a => ¬ FanTri X p q (S.erase a)).card : ℕ) = _
        rw [card_filter]; push_cast; rw [mul_sum]; exact sum_congr rfl fun a _ => by split_ifs <;> norm_num
      rw [e4, e5, ← sum_sub_distrib]
      refine sum_le_sum fun a ha => ?_
      have nb := not_both hX h8 hall hp hq hpq hk hSB ha
      have w1 := wt_ge (X := X) (C := C) (p := p) (q := q) (insert q (S.erase a))
      have w2 := wt_ge (X := X) (C := C) (p := q) (q := p) (insert p (S.erase a))
      rw [if_congr (not_congr (fanTri_iff hX h8 hall hp hq hpq hk hSB)) rfl rfl]
      by_cases x : insert q (S.erase a) ∈ fan X p q <;> by_cases y : insert p (S.erase a) ∈ fan X q p
      · exact absurd ⟨x, y⟩ nb
      all_goals simp only [x, y, ite_true, ite_false, or_true, true_or, or_false, not_true, not_false_eq_true]; linarith
    have p0 : (0 : ℤ) ≤ if (B \ Z).Nonempty then 101 else 0 := by split_ifs <;> norm_num
    have g1' : ((∑ S ∈ B \ Z, (S.filter fun a => ∃ S' ∈ Z, S.erase a ⊆ S').card : ℕ) : ℤ) ≤ (∑ S' ∈ Z, gl S' : ℕ) := by exact_mod_cast g1
    have cZ' : (Z.card : ℤ) ≤ ((7 * (2 * (starFacts X C p q).card) + unclean X C p q : ℕ) : ℤ) := by exact_mod_cast cZ
    have z1 : (1 : ℤ) ≤ Z.card := by exact_mod_cast card_pos.mpr hZne
    rw [e]
    linarith

end

end Shapes.P707
