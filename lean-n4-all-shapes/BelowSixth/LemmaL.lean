import BelowSixth.Relations

/-!
# P707, step 2, part 16: Lemma L', second half: in how many stars can a bad fact be used, and how many bad facts are there
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {u : V4} {p q : V5}

/-- the link of a corner is planar: three corners and three corners are not all joined in it -/
lemma not_k33 (hX : Config X) (hq : q ∈ X) {τ π : Finset V5} (hτ : τ.card = 3) (hπ : π.card = 3) (d : Disjoint τ π)
    (qτ : q ∉ τ) (qπ : q ∉ π) (h : ∀ c ∈ τ, ∀ r ∈ π, ∃ T ∈ tets X, q ∈ T ∧ c ∈ T ∧ r ∈ T) : False := by
  classical
  obtain ⟨c0, hc0⟩ := card_pos.mp (show 0 < τ.card by omega)
  obtain ⟨r0, hr0⟩ := card_pos.mp (show 0 < π.card by omega)
  have τX : τ ⊆ X := fun c hc => by obtain ⟨T, h1, _, h3, _⟩ := h c hc r0 hr0; exact (mem_tets.mp h1).1 h3
  have πX : π ⊆ X := fun r hr => by obtain ⟨T, h1, _, _, h3⟩ := h c0 hc0 r hr; exact (mem_tets.mp h1).1 h3
  set Y := insert q (τ ∪ π) with hY
  have hYX : Y ⊆ X := insert_subset hq (union_subset τX πX)
  have cY : Y.card = 7 := by
    rw [hY, card_insert_of_notMem (by rw [mem_union, not_or]; exact ⟨qτ, qπ⟩), card_union_of_disjoint d, hτ, hπ]
  have hXY := hX.mono hYX
  have h5 : 5 ≤ Y.card := by omega
  have face : ∀ c ∈ τ, ∀ r ∈ π, IsFace Y {q, c, r} := by
    intro c hc r hr
    obtain ⟨T, h1, h2, h3, h4⟩ := h c hc r hr
    have cr : c ≠ r := fun e => disjoint_left.mp d hc (e ▸ hr)
    have s3 : ({q, c, r} : Finset V5).card = 3 := by
      rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun e => qτ (e ▸ hc), fun e => qπ (e ▸ hr)⟩), card_pair cr]
    have sT : ({q, c, r} : Finset V5) ⊆ T := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    refine ((mem_tets.mp h1).face hX sT s3).mono hYX ?_
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ hc)
    · exact mem_insert_of_mem (mem_union_right _ hr)
  let S := star hXY h5 {q}
  have mS : ∀ t, t ∈ S ↔ IsFacet Y t ∧ q ∈ t := fun t => by rw [mem_star, singleton_subset_iff]
  have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := τ ×ˢ π) (t := S) (fun e t => e.1 ∈ t ∧ e.2 ∈ t)
  have a : ∀ e ∈ τ ×ˢ π, (bipartiteAbove (fun (e : V5 × V5) t => e.1 ∈ t ∧ e.2 ∈ t) S e).card = 2 := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_product.mp he
    obtain ⟨a, b, hab, ha, hb, hf⟩ := facets_at_face hXY h5 (face e.1 h1 e.2 h2)
    have : bipartiteAbove (fun (e : V5 × V5) t => e.1 ∈ t ∧ e.2 ∈ t) S e = {insert a {q, e.1, e.2}, insert b {q, e.1, e.2}} := by
      ext t
      rw [bipartiteAbove, mem_filter, mS, mem_insert, mem_singleton, ← hf t]
      constructor
      · rintro ⟨⟨b1, b2⟩, b3, b4⟩
        exact ⟨b1, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption⟩
      · rintro ⟨b1, b2⟩; exact ⟨⟨b1, b2 (by simp)⟩, b2 (by simp), b2 (by simp)⟩
    rw [this, card_pair]
    intro e'
    have : a ∈ insert b ({q, e.1, e.2} : Finset V5) := e' ▸ mem_insert_self _ _
    exact (mem_insert.mp this).elim hab (mem_sdiff.mp ha).2
  have b : ∀ t ∈ S, (bipartiteBelow (fun (e : V5 × V5) t => e.1 ∈ t ∧ e.2 ∈ t) (τ ×ˢ π) t).card ≤ 2 := by
    intro t ht
    obtain ⟨h1, h2⟩ := (mS t).mp ht
    have e : bipartiteBelow (fun (e : V5 × V5) t => e.1 ∈ t ∧ e.2 ∈ t) (τ ×ˢ π) t = (τ ∩ t) ×ˢ (π ∩ t) := by
      ext e; simp only [bipartiteBelow, mem_filter, mem_product, mem_inter]; tauto
    rw [e, card_product]
    have d' : Disjoint (τ ∩ t) (π ∩ t) := disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left d)
    have s : (τ ∩ t) ∪ (π ∩ t) ⊆ t.erase q := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_erase.mpr ⟨fun e => qτ (e ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
      · exact mem_erase.mpr ⟨fun e => qπ (e ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have c := card_le_card s
    rw [card_union_of_disjoint d', card_erase_of_mem h2, h1.2.1] at c
    generalize (τ ∩ t).card = m at *
    generalize (π ∩ t).card = k at *
    have : m ≤ 3 := by omega
    interval_cases m <;> omega
  have s2 := sum_le_sum b
  rw [← dc, sum_congr rfl a, sum_const, sum_const, card_product, hτ, hπ, smul_eq_mul, smul_eq_mul] at s2
  have ne : S.Nonempty := card_pos.mp (by omega)
  have cc := corner_count hXY h5 ne
  have nn : (nbrs hXY h5 q).card ≤ 6 := by
    have : nbrs hXY h5 q ⊆ Y.erase q := fun x hx => by
      unfold nbrs at hx
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hx; exact mem_erase.mpr ⟨h2, h1⟩
    have := card_le_card this
    rwa [card_erase_of_mem (mem_insert_self _ _), cY] at this
  change S.card + 4 = _ at cc
  omega

open Classical in
/-- all bad facts with at most 8 corners beyond -/
noncomputable def badFacts (X : Finset V5) (C : V5 → V4) : Finset (Finset V5 × Finset V5) :=
  ((X.powersetCard 4) ×ˢ X.powerset).filter fun f => Beyond X f.1 f.2 ∧ ¬ Right X C f.1 f.2 ∧ f.2.card ≤ 8

lemma mem_badFacts {f : Finset V5 × Finset V5} : f ∈ badFacts X C ↔ Beyond X f.1 f.2 ∧ ¬ Right X C f.1 f.2 ∧ f.2.card ≤ 8 := by
  classical
  unfold badFacts
  rw [mem_filter, mem_product, mem_powersetCard, mem_powerset, and_iff_right_iff_imp]
  exact fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.1.trans sdiff_subset⟩

lemma mem_starFacts {f : Finset V5 × Finset V5} : f ∈ starFacts X C p q ↔ f ∈ badFacts X C ∧
    (p ∈ f.1 ∪ f.2 ∨ q ∈ f.1 ∪ f.2) ∧ f.1 ∪ f.2 ⊆ insert p (insert q (ring' X p q)) := by
  classical
  unfold starFacts badFacts; rw [mem_filter, mem_filter]; tauto

open Classical in
/-- **A fact can be used in at most 192 stars** (ordered pairs of ends). -/
lemma stars_per_fact (hX : Config X) {f : Finset V5 × Finset V5} (hf : f ∈ badFacts X C) :
    ((pairsN X).filter fun e => f ∈ starFacts X C e.1 e.2).card ≤ 192 := by
  obtain ⟨b1, _, b3⟩ := mem_badFacts.mp hf
  set R := f.1 ∪ f.2 with hR
  have cR : R.card = 4 + f.2.card := by
    rw [hR, card_union_of_disjoint (disjoint_left.mpr fun x h h' => (mem_sdiff.mp (b1.2.2.1 h')).2 h), b1.2.1]
  have RX : R ⊆ X := union_subset b1.1 (b1.2.2.1.trans sdiff_subset)
  -- partners of a corner of `R` outside `R`
  let pr : V5 → Finset V5 := fun q => (X \ R).filter fun p => ∀ c ∈ R.erase q, ∃ T ∈ tets X, p ∈ T ∧ q ∈ T ∧ c ∈ T
  have cpr : ∀ q ∈ R, (pr q).card ≤ 2 := by
    intro q hq
    by_contra! h3
    obtain ⟨π, hπ, cπ⟩ := exists_subset_card_eq (show 3 ≤ (pr q).card by omega)
    obtain ⟨τ, hτ, cτ⟩ := exists_subset_card_eq (show 3 ≤ (R.erase q).card by rw [card_erase_of_mem hq]; omega)
    have out : ∀ r ∈ π, r ∉ R := fun r hr => (mem_sdiff.mp (mem_filter.mp (hπ hr)).1).2
    refine not_k33 hX (RX hq) cτ cπ (disjoint_left.mpr fun x h h' => out x h' (mem_erase.mp (hτ h)).2)
      (fun h => (mem_erase.mp (hτ h)).1 rfl) (fun h => out q h hq) fun c hc r hr => ?_
    obtain ⟨T, h1, h2, h4, h5⟩ := (mem_filter.mp (hπ hr)).2 c (hτ hc)
    exact ⟨T, h1, h4, h5, h2⟩
  have cov : (pairsN X).filter (fun e => f ∈ starFacts X C e.1 e.2) ⊆
      (R ×ˢ R) ∪ ((R.biUnion fun q => (pr q).image fun p => (p, q)) ∪ (R.biUnion fun q => (pr q).image fun p => (q, p))) := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp (mem_filter.mp h1).1
    obtain ⟨_, h3, h4⟩ := mem_starFacts.mp h2
    change e.1 ∈ R ∨ e.2 ∈ R at h3
    change R ⊆ _ at h4
    have rg : ∀ c ∈ R, c ≠ e.1 → c ≠ e.2 → ∃ T ∈ tets X, e.1 ∈ T ∧ e.2 ∈ T ∧ c ∈ T := fun c hc c1 c2 => by
      have := h4 hc
      rw [mem_insert, mem_insert] at this
      exact (mem_filter.mp ((this.resolve_left c1).resolve_left c2)).2.2.2
    by_cases p1 : e.1 ∈ R
    · by_cases q1 : e.2 ∈ R
      · exact mem_union_left _ (mem_product.mpr ⟨p1, q1⟩)
      · refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨e.1, p1, mem_image.mpr ⟨e.2, mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hq, q1⟩, fun c hc => ?_⟩, rfl⟩⟩))
        obtain ⟨c1, c2⟩ := mem_erase.mp hc
        obtain ⟨T, t1, t2, t3, t4⟩ := rg c c2 c1 fun h => q1 (h ▸ c2)
        exact ⟨T, t1, t3, t2, t4⟩
    · have q1 := h3.resolve_left p1
      refine mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨e.2, q1, mem_image.mpr ⟨e.1, mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hp, p1⟩, fun c hc => ?_⟩, rfl⟩⟩))
      obtain ⟨c1, c2⟩ := mem_erase.mp hc
      exact rg c c2 (fun h => p1 (h ▸ c2)) c1
  have r12 : R.card ≤ 12 := by omega
  have u1 : (R.biUnion fun q => (pr q).image fun p => (p, q)).card ≤ R.card * 2 :=
    card_biUnion_le_card_mul _ _ _ fun q hq => card_image_le.trans (cpr q hq)
  have u2 : (R.biUnion fun q => (pr q).image fun p => (q, p)).card ≤ R.card * 2 :=
    card_biUnion_le_card_mul _ _ _ fun q hq => card_image_le.trans (cpr q hq)
  have c := (card_le_card cov).trans (card_union_le _ _)
  have c' := card_union_le (R.biUnion fun q => (pr q).image fun p => (p, q)) (R.biUnion fun q => (pr q).image fun p => (q, p))
  rw [card_product] at c
  have : R.card * R.card ≤ 12 * 12 := Nat.mul_le_mul r12 r12
  omega

open Classical in
/-- **Number of bad facts.** -/
lemma card_badFacts (hX : Config X) (g : Gen4 X C) (h5 : 5 ≤ X.card) :
    ((badFacts X C).card : ℝ) ≤ numNeg X C + (∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) + 3960 * costE X C := by
  let P0 := (badFacts X C).filter fun f => f.2 = ∅
  let P1 := (badFacts X C).filter fun f => ∃ v ∈ f.2, EvenP C f.1 v
  let P2 := (badFacts X C).filter fun f => ¬ f.2 = ∅ ∧ ¬ ∃ v ∈ f.2, EvenP C f.1 v
  have cov : badFacts X C ⊆ P0 ∪ (P1 ∪ P2) := by
    intro f hf
    by_cases h1 : f.2 = ∅
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, h1⟩)
    · by_cases h2 : ∃ v ∈ f.2, EvenP C f.1 v
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hf, h2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hf, h1, h2⟩))
  have c := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have c0 : P0.card ≤ numNeg X C := by
    refine card_le_card_of_injOn (fun f => f.1) (fun f hf => ?_) fun f hf f' hf' e => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp hf
      obtain ⟨b1, b2, _⟩ := mem_badFacts.mp h1
      rw [h2] at b1 b2
      have t : IsFacet X f.1 := by
        obtain ⟨a1, a2, _, y, y0, _, y1⟩ := b1
        exact ⟨a1, a2, y, y0, fun x hx hxT => y1 x hx hxT (notMem_empty _)⟩
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_tets.mpr t, fun hP => b2 ⟨fun _ x hx => ?_, fun v h => ?_, fun h => ?_⟩⟩)
      · exact (pos_iff t.2.1 x).mpr (hP x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
      · exact absurd h.symm (singleton_ne_empty v)
      · simp at h
    · exact Prod.ext e ((mem_filter.mp hf).2.trans (mem_filter.mp hf').2.symm)
  -- even pairs
  have c1 : (P1.card : ℝ) ≤ 3960 * costE X C := by
    have ex : ∀ f ∈ P1, ∃ v ∈ f.2, EvenP C f.1 v := fun f hf => (mem_filter.mp hf).2
    choose! w w1 w2 using ex
    have fact : ∀ f ∈ P1, Beyond X f.1 f.2 ∧ f.2.card ≤ 8 ∧ w f ∈ X \ f.1 ∧ f.2 = side X f.1 (w f) := fun f hf => by
      obtain ⟨b1, _, b3⟩ := mem_badFacts.mp (mem_filter.mp hf).1
      exact ⟨b1, b3, b1.2.2.1 (w1 f hf), beyond_eq_side hX b1 (w1 f hf)⟩
    let Q := (X.powersetCard 4).sigma fun T => X \ T
    have e : costE X C = ∑ x ∈ Q, if EvenP C x.1 x.2 then wL (lev X x.1 x.2) else 0 := by unfold costE; rw [sum_sigma]
    have inj : Set.InjOn (fun f => (⟨f.1, w f⟩ : Σ _ : Finset V5, V5)) P1 := by
      intro f hf f' hf' h
      have h1 : f.1 = f'.1 := congrArg Sigma.fst h
      have h2 : w f = w f' := eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp h).2
      exact Prod.ext h1 (by rw [(fact f hf).2.2.2, (fact f' hf').2.2.2, h1, h2])
    have sub : P1.image (fun f => (⟨f.1, w f⟩ : Σ _ : Finset V5, V5)) ⊆ Q := by
      intro x hx; obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
      have := fact f hf
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨this.1.1, this.1.2.1⟩, this.2.2.1⟩
    have s := sum_le_sum_of_subset_of_nonneg (f := fun x : (Σ _ : Finset V5, V5) => if EvenP C x.1 x.2 then wL (lev X x.1 x.2) else 0)
      sub fun x _ _ => by split_ifs; exacts [wL_nonneg _, le_rfl]
    rw [← e, sum_image inj] at s
    have low : ∀ f ∈ P1, (1 / 3960 : ℝ) ≤ if EvenP C f.1 (w f) then wL (lev X f.1 (w f)) else 0 := by
      intro f hf
      obtain ⟨h1, h2, _, h4⟩ := fact f hf
      rw [ite_eq_left (w2 f hf)]
      have : lev X f.1 (w f) = f.2.card := by unfold lev; rw [← h4]
      rw [this]
      have h0 : 1 ≤ f.2.card := card_pos.mpr ⟨_, w1 f hf⟩
      generalize f.2.card = m at *
      interval_cases m <;> unfold wL <;> norm_num
    have := (sum_le_sum low).trans s
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  -- pairs of level 1 with a positive defect
  have c2 : (P2.card : ℤ) ≤ ∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T := by
    have ex : ∀ f ∈ P2, ∃ v, f.2 = {v} ∧ f.1 ∈ hole X v ∧ 1 ≤ dfc C v f.1 := by
      intro f hf
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hf
      obtain ⟨b1, b2, _⟩ := mem_badFacts.mp h1
      push Not at h3
      have odd : ∀ v ∈ f.2, Odd (posSet C (insert v f.1)).card := fun v hv => not_not.mp (h3 v hv)
      obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr h2
      by_cases c1 : f.2.card = 1
      · obtain ⟨v, hv⟩ := card_eq_one.mp c1
        have hh : f.1 ∈ hole X v := mem_hole.mpr (hv ▸ b1)
        refine ⟨v, hv, hh, ?_⟩
        have pd := (pat_dfc hX g hh).2
        rw [ite_eq_right (not_not.mpr (odd v (hv ▸ mem_singleton_self v)))] at pd
        have np : ¬ Pat C v f.1 := fun hP => b2 ⟨fun h => absurd h h2, fun v' h' => by
          have : v' = v := (singleton_injective (hv.symm.trans h')).symm
          rw [this]; exact hP, fun h => by omega⟩
        rw [ite_eq_right np] at pd; linarith
      · exfalso
        exact b2 ⟨fun h => absurd h h2, fun v' h' => absurd (by rw [h', card_singleton]) c1, fun _ v hv => odd v hv⟩
    choose! w w1 w2 w3 using ex
    rw [sum_sigma']
    have inj : Set.InjOn (fun f => (⟨w f, f.1⟩ : Σ _ : V5, Finset V5)) P2 := by
      intro f hf f' hf' h
      have h1 : w f = w f' := congrArg Sigma.fst h
      have h2 : f.1 = f'.1 := eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp h).2
      exact Prod.ext h2 (by rw [w1 f hf, w1 f' hf', h1])
    have sub : P2.image (fun f => (⟨w f, f.1⟩ : Σ _ : V5, Finset V5)) ⊆ X.sigma fun v => hole X v := by
      intro x hx; obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
      exact mem_sigma.mpr ⟨(mem_sdiff.mp ((mem_hole.mp (w2 f hf)).2.2.1 (mem_singleton_self _))).1, w2 f hf⟩
    have s := sum_le_sum_of_subset_of_nonneg (f := fun x : (Σ _ : V5, Finset V5) => dfc C x.1 x.2) sub
      fun x hx _ => (pat_dfc hX g (mem_sigma.mp hx).2).1
    rw [sum_image inj] at s
    have := (sum_le_sum w3).trans s
    rw [sum_const, nsmul_eq_mul, mul_one] at this; exact this
  have c' : ((badFacts X C).card : ℝ) ≤ P0.card + (P1.card + P2.card) := by exact_mod_cast c
  have c0' : (P0.card : ℝ) ≤ numNeg X C := by exact_mod_cast c0
  have c2' : (P2.card : ℝ) ≤ (∑ v ∈ X, ∑ T ∈ hole X v, dfc C v T : ℤ) := by exact_mod_cast c2
  linarith

open Classical in
/-- pairs that are not clean -/
lemma numUnclean_le (hX : Config X) (h8 : 8 ≤ X.card) (g : Gen4 X C) :
    numUnclean X C ≤ (badFacts X C).card + 4 * numNeg X C := by
  -- without pattern (5) or (1)
  have a1 : ∑ v ∈ X, ((hole X v).filter fun T => ¬ Pat C v T).card ≤ (badFacts X C).card := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun x => (x.2, {x.1})) (fun x hx => ?_) fun x hx y hy h => ?_
    · obtain ⟨_, h2⟩ := mem_sigma.mp hx
      obtain ⟨h3, h4⟩ := mem_filter.mp h2
      refine mem_coe.mpr (mem_badFacts.mpr ⟨mem_hole.mp h3, fun hR => h4 (hR.2.1 _ rfl), by simp⟩)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Sigma.ext (singleton_injective h2) (heq_of_eq h1)
  -- pattern (1) with a negative face on the border
  have a2 : ∀ p ∈ X, ((hole X p).filter fun T => ¬ Clean X C p T).card ≤ ((hole X p).filter fun T => ¬ Pat C p T).card
      + (((tets X).filter fun A => p ∈ A).filter fun A => ¬ PosT X C A).card := by
    intro p hp
    have cov : (hole X p).filter (fun T => ¬ Clean X C p T) ⊆ (hole X p).filter (fun T => ¬ Pat C p T) ∪
        (hole X p).filter fun T => ∃ y ∈ T, IsFacet X (insert p (T.erase y)) ∧ ¬ 0 < lam C (insert p (T.erase y)) y := by
      intro T hT
      obtain ⟨h1, h2⟩ := mem_filter.mp hT
      by_cases hP : Pat C p T
      swap
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, hP⟩)
      refine mem_union_right _ (mem_filter.mpr ⟨h1, ?_⟩)
      rcases hP with h | ⟨x, hx, h⟩
      · exact absurd (Or.inl h) h2
      by_contra! hh
      refine h2 (Or.inr ⟨x, hx, h, fun y hy hyx hf => ?_⟩)
      have hpos := hh y hy hf
      obtain ⟨a1, _, _, a4, _, a6⟩ := hole_facts h1
      have : y ∈ posSet C (insert p T) := by
        rw [posSet_eq a4]; exact mem_filter.mpr ⟨mem_insert_of_mem hy, by rw [a6 y hy]; exact hpos⟩
      unfold Pat1 at h; rw [h, mem_singleton] at this; exact hyx this
    refine (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    have ex : ∀ T ∈ (hole X p).filter (fun T => ∃ y ∈ T, IsFacet X (insert p (T.erase y)) ∧ ¬ 0 < lam C (insert p (T.erase y)) y),
        ∃ y ∈ T, IsFacet X (insert p (T.erase y)) ∧ ¬ 0 < lam C (insert p (T.erase y)) y := fun T hT => (mem_filter.mp hT).2
    choose! f f1 f2 f3 using ex
    refine card_le_card_of_injOn (fun T => insert p (T.erase (f T))) (fun T hT => ?_) fun T hT T' hT' h => ?_
    · have h1 := (mem_filter.mp hT).1
      obtain ⟨a1, a2, _, a4, _, a6⟩ := hole_facts h1
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_tets.mpr (f2 T hT), mem_insert_self _ _⟩, fun hP => f3 T hT ?_⟩)
      refine hP _ (hole_sub h1 (f1 T hT)) ?_
      change f T ∉ insert p (T.erase (f T))
      rw [← a6 _ (f1 T hT)]; exact notMem_erase _ _
    · -- the cap over a border triangle is unique
      have h1 := (mem_filter.mp hT).1
      have h1' := (mem_filter.mp hT').1
      obtain ⟨a1, a2, a3, _⟩ := hole_facts h1
      obtain ⟨a1', a2', _⟩ := hole_facts h1'
      have e : T.erase (f T) = T'.erase (f T') := by
        have n : p ∉ T.erase (f T) := fun h => a1 (mem_erase.mp h).2
        have n' : p ∉ T'.erase (f T') := fun h => a1' (mem_erase.mp h).2
        rw [← erase_insert n, ← erase_insert n']; exact congrArg (fun S => S.erase p) h
      have cs := caps_spec hX hp (by omega) ((erase_subset (f T) T).trans a2) (by rw [card_erase_of_mem (f1 T hT), a3])
      rw [ite_eq_left (mem_tets.mpr (f2 T hT))] at cs
      obtain ⟨a, _, _, ha⟩ := cs
      have m : f T ∈ caps X p (T.erase (f T)) := by
        unfold caps; rw [mem_filter, insert_erase (f1 T hT)]
        exact ⟨mem_sdiff.mpr ⟨a2 (f1 T hT), notMem_erase _ _⟩, h1⟩
      have m' : f T' ∈ caps X p (T.erase (f T)) := by
        rw [e]; unfold caps; rw [mem_filter, insert_erase (f1 T' hT')]
        exact ⟨mem_sdiff.mpr ⟨a2' (f1 T' hT'), notMem_erase _ _⟩, h1'⟩
      rw [ha, mem_singleton] at m m'
      rw [← insert_erase (f1 T hT), ← insert_erase (f1 T' hT'), e, m, m']
  have a3 : ∑ p ∈ X, (((tets X).filter fun A => p ∈ A).filter fun A => ¬ PosT X C A).card = 4 * numNeg X C := by
    have h := sum_corners (X := X) (fun A _ => if ¬ PosT X C A then (1 : ℤ) else 0)
    have l : ∑ v ∈ X, ∑ A ∈ (tets X).filter (fun A => v ∈ A), (if ¬ PosT X C A then (1 : ℤ) else 0)
        = ((∑ p ∈ X, (((tets X).filter fun A => p ∈ A).filter fun A => ¬ PosT X C A).card : ℕ) : ℤ) := by
      push_cast; exact sum_congr rfl fun v _ => by rw [card_filter]; push_cast; rfl
    have r : ∑ A ∈ tets X, ∑ _v ∈ A, (if ¬ PosT X C A then (1 : ℤ) else 0) = ((4 * numNeg X C : ℕ) : ℤ) := by
      unfold numNeg; rw [card_filter]; push_cast; rw [mul_sum]
      exact sum_congr rfl fun A hA => by rw [sum_const, (mem_tets.mp hA).2.1, nsmul_eq_mul]; push_cast; rfl
    rw [l, r] at h; exact_mod_cast h
  have s := sum_le_sum a2
  rw [sum_add_distrib, a3] at s
  unfold numUnclean
  omega

end Shapes.P707
