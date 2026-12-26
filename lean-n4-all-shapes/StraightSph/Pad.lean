import StraightSph.Thm1

/-!
# P822: adding corners inside a tetrahedron
-/
open Finset TwoPolygons

namespace Straight

lemma ind_uniq {S : Finset V4} (h : LinearIndepOn ℝ id (S : Set V4)) {f g : V4 → ℝ} (e : ∑ x ∈ S, f x • x = ∑ x ∈ S, g x • x) : ∀ x ∈ S, f x = g x := by
  intro x hx
  have := linearIndepOn_finset_iff.mp h (fun x => f x - g x) (by simp only [id, sub_smul, sum_sub_distrib]; rw [e, sub_self]) x hx
  linarith

/-- the new corner -/
noncomputable def ctr (T : Finset V4) : V4 := ∑ x ∈ T, x
/-- the tetrahedra around it -/
noncomputable def star (T : Finset V4) : Finset (Finset V4) := T.image fun c => insert (ctr T) (T.erase c)

variable {T : Finset V4}

lemma ctr_eq (T : Finset V4) : ctr T = ∑ x ∈ T, (1 : ℝ) • x := by simp [ctr]

lemma ctr_not (h4 : T.card = 4) (h : LinearIndepOn ℝ id (T : Set V4)) : ctr T ∉ T := by
  classical
  intro hm
  obtain ⟨c, hc, hne⟩ : ∃ c ∈ T, c ≠ ctr T := by
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (T.erase (ctr T)).card by rw [card_erase_of_mem hm, h4]; omega)
    exact ⟨c, (mem_erase.mp hc).2, (mem_erase.mp hc).1⟩
  have e : ∑ x ∈ T, (1 : ℝ) • x = ∑ x ∈ T, (if x = ctr T then (1 : ℝ) else 0) • x := by
    rw [← ctr_eq]; simp [ite_smul, hm]
  have := ind_uniq h e c hc
  simp [hne] at this

/-- coordinates in `T` of a vector written with the new corner -/
lemma new_co {c : V4} (hc : c ∈ T) (hn : ctr T ∉ T) (g : V4 → ℝ) : ∑ x ∈ insert (ctr T) (T.erase c), g x • x = ∑ x ∈ T, (g (ctr T) + if x = c then 0 else g x) • x := by
  classical
  rw [sum_insert fun h => hn (mem_erase.mp h).2]
  simp only [add_smul, sum_add_distrib]
  congr 1
  · have e := congrArg (fun y => g (ctr T) • y) (ctr_eq T)
    rw [e, smul_sum]
    exact sum_congr rfl fun x _ => by rw [one_smul]
  · rw [← add_sum_erase _ _ hc, ite_eq_left rfl, zero_smul, zero_add]
    exact sum_congr rfl fun x hx => by rw [ite_eq_right (mem_erase.mp hx).1]

lemma new_ind {c : V4} (hc : c ∈ T) (h4 : T.card = 4) (h : LinearIndepOn ℝ id (T : Set V4)) : LinearIndepOn ℝ id ((insert (ctr T) (T.erase c) : Finset V4) : Set V4) := by
  classical
  have hn := ctr_not h4 h
  rw [linearIndepOn_finset_iff]
  intro g hg x hx
  simp only [id] at hg
  rw [new_co hc hn] at hg
  have k := ind_uniq h (f := _) (g := fun _ => 0) (hg.trans (by simp))
  have k0 : g (ctr T) = 0 := by simpa using k c hc
  rcases mem_insert.mp hx with rfl | hx
  · exact k0
  · obtain ⟨h1, h2⟩ := mem_erase.mp hx
    have := k x h2
    simpa [k0, h1] using this

lemma cone_of {S : Finset V4} {v : V4} (g : V4 → ℝ) (hg : ∀ x ∈ S, 0 ≤ g x) (e : v = ∑ x ∈ S, g x • x) : v ∈ cone S := by
  classical
  refine ⟨fun x => if x ∈ S then g x else 0, fun x => by (try dsimp only); split_ifs with h; exacts [hg x h, le_rfl], ?_⟩
  rw [e]; exact sum_congr rfl fun x hx => by simp [hx]

/-- drop corners with coefficient zero -/
lemma cone_drop {S S' : Finset V4} {v : V4} (hs : S' ⊆ S) (g : V4 → ℝ) (hg : ∀ x ∈ S', 0 ≤ g x) (h0 : ∀ x ∈ S, x ∉ S' → g x = 0) (e : v = ∑ x ∈ S, g x • x) : v ∈ cone S' := by
  refine cone_of g hg ?_
  rw [e]; exact (sum_subset hs fun x hx hn => by rw [h0 x hx hn, zero_smul]).symm

/-- **one new corner inside `T`** -/
theorem step {K : Finset (Finset V4)} (hK : StraightSphere K) (hT : T ∈ K) : StraightSphere (K.erase T ∪ star T) ∧ ctr T ∉ corners K ∧ corners (K.erase T ∪ star T) = insert (ctr T) (corners K) := by
  classical
  have h4 := hK.card4 T hT
  have hi := hK.indep T hT
  have hn := ctr_not h4 hi
  have nc : ctr T ∉ corners K := by
    intro hm
    obtain ⟨T', hT', hx⟩ := mem_biUnion.mp hm
    change ctr T ∈ T' at hx
    have h1 : ctr T ∈ cone T ∩ cone T' := ⟨cone_of (fun _ => 1) (fun _ _ => zero_le_one) (ctr_eq T), cone_of (fun x => if x = ctr T then 1 else 0) (fun x _ => by (try dsimp only); split_ifs <;> norm_num) (by simp [ite_smul, hx])⟩
    rw [hK.face T hT T' hT'] at h1
    obtain ⟨g, _, e⟩ := h1
    have e' : ∑ x ∈ T, (1 : ℝ) • x = ∑ x ∈ T, (if x ∈ T ∩ T' then g x else 0) • x := by
      rw [← ctr_eq, e, ← sum_subset (inter_subset_left (s₁ := T) (s₂ := T')) fun x _ hx => by rw [ite_eq_right hx, zero_smul]]
      exact sum_congr rfl fun x hx => by rw [ite_eq_left hx]
    have sub : T ⊆ T' := fun x hx => by
      by_contra hxn
      have := ind_uniq hi e' x hx
      rw [ite_eq_right fun q => hxn (mem_inter.mp q).2] at this
      norm_num at this
    have : T = T' := eq_of_subset_of_card_le sub (by rw [h4, hK.card4 T' hT'])
    exact hn (this ▸ hx)
  have ms : ∀ {U : Finset V4}, U ∈ star T ↔ ∃ c ∈ T, U = insert (ctr T) (T.erase c) := by
    intro U; simp only [star, mem_image, eq_comm]
  -- a vector in a new cone, in the old coordinates
  have old : ∀ {c v}, c ∈ T → v ∈ cone (insert (ctr T) (T.erase c)) → ∃ g : V4 → ℝ, (∀ x, 0 ≤ g x) ∧ v = ∑ x ∈ insert (ctr T) (T.erase c), g x • x ∧ v = ∑ x ∈ T, (g (ctr T) + if x = c then 0 else g x) • x := by
    rintro c v hc ⟨g, g0, e⟩
    exact ⟨g, g0, e, e.trans (new_co hc hn g)⟩
  have inT : ∀ {c v}, c ∈ T → v ∈ cone (insert (ctr T) (T.erase c)) → v ∈ cone T := by
    intro c v hc hv
    obtain ⟨g, g0, _, e⟩ := old hc hv
    refine cone_of _ (fun x _ => ?_) e
    (try dsimp only); split_ifs
    · simpa using g0 _
    · exact add_nonneg (g0 _) (g0 _)
  have mix : ∀ T' ∈ K.erase T, ∀ c ∈ T, cone T' ∩ cone (insert (ctr T) (T.erase c)) ⊆ cone (T' ∩ insert (ctr T) (T.erase c)) := by
    rintro T' hT' c hc v ⟨h1, h2⟩
    obtain ⟨hne, hT'⟩ := mem_erase.mp hT'
    obtain ⟨g, g0, _, e⟩ := old hc h2
    have h3 : v ∈ cone (T ∩ T') := by rw [← hK.face T hT T' hT']; exact ⟨inT hc h2, h1⟩
    obtain ⟨f, f0, ef⟩ := h3
    have ef' : v = ∑ x ∈ T, (if x ∈ T' then f x else 0) • x := by
      rw [ef, ← sum_subset (inter_subset_left (s₁ := T) (s₂ := T')) fun x hx hx' => by rw [ite_eq_right fun q => hx' (mem_inter.mpr ⟨hx, q⟩), zero_smul]]
      exact sum_congr rfl fun x hx => by rw [ite_eq_left (mem_inter.mp hx).2]
    have co := ind_uniq hi (e.symm.trans ef')
    obtain ⟨d, hd, hdn⟩ : ∃ d ∈ T, d ∉ T' := by
      by_contra q; push Not at q
      exact hne (eq_of_subset_of_card_le q (by rw [h4, hK.card4 T' hT'])).symm
    have a0 : g (ctr T) = 0 := by
      have := co d hd
      rw [ite_eq_right hdn] at this
      have a := g0 (ctr T); have b := g0 d
      split_ifs at this <;> linarith
    refine cone_drop (S := T ∩ T') (S' := T' ∩ (T.erase c)) (fun x hx => ?_) f (fun x _ => f0 x) (fun x hx hxn => ?_) ef |> fun h => cone_mono (inter_subset_inter_left (subset_insert _ _)) h
    · exact mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hx).2).2, (mem_inter.mp hx).1⟩
    · obtain ⟨x1, x2⟩ := mem_inter.mp hx
      have xc : x = c := by
        by_contra q; exact hxn (mem_inter.mpr ⟨x2, mem_erase.mpr ⟨q, x1⟩⟩)
      have := co x x1
      rw [ite_eq_left xc, ite_eq_left x2, a0] at this
      linarith
  have two : ∀ c ∈ T, ∀ d ∈ T, cone (insert (ctr T) (T.erase c)) ∩ cone (insert (ctr T) (T.erase d)) ⊆ cone (insert (ctr T) (T.erase c) ∩ insert (ctr T) (T.erase d)) := by
    rintro c hc d hd v ⟨h1, h2⟩
    by_cases hcd : c = d
    · subst hcd; rwa [Finset.inter_self]
    obtain ⟨g, g0, e1, e2⟩ := old hc h1
    obtain ⟨f, f0, _, e4⟩ := old hd h2
    have co := ind_uniq hi (e2.symm.trans e4)
    have a1 := co c hc
    have a2 := co d hd
    rw [ite_eq_left rfl, ite_eq_right hcd] at a1
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hcd)] at a2
    have gd : g d = 0 := by have := f0 c; have := g0 d; linarith
    refine cone_drop inter_subset_left g (fun x _ => g0 x) (fun x hx hxn => ?_) e1
    rcases mem_insert.mp hx with rfl | hx
    · exact absurd (mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩) hxn
    · have : x = d := by
        by_contra q
        exact hxn (mem_inter.mpr ⟨mem_insert_of_mem hx, mem_insert_of_mem (mem_erase.mpr ⟨q, (mem_erase.mp hx).2⟩)⟩)
      rw [this, gd]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, nc, ?_⟩
  · intro U hU
    rcases mem_union.mp hU with hU | hU
    · exact hK.card4 U (mem_erase.mp hU).2
    · obtain ⟨c, hc, rfl⟩ := ms.mp hU
      rw [card_insert_of_notMem fun h => hn (mem_erase.mp h).2, card_erase_of_mem hc, h4]
  · intro U hU
    rcases mem_union.mp hU with hU | hU
    · exact hK.indep U (mem_erase.mp hU).2
    · obtain ⟨c, hc, rfl⟩ := ms.mp hU
      exact new_ind hc h4 hi
  · intro v
    obtain ⟨U, hU, hv⟩ := hK.cover v
    by_cases hUT : U = T
    · subst hUT
      obtain ⟨g, g0, e⟩ := hv
      obtain ⟨c, hc, hmin⟩ := exists_min_image U g (card_pos.mp (by omega))
      refine ⟨_, mem_union_right _ (ms.mpr ⟨c, hc, rfl⟩), cone_of (fun x => if x = ctr U then g c else g x - g c) (fun x hx => ?_) ?_⟩
      · (try dsimp only); split_ifs with h
        · exact g0 c
        · have := hmin x (mem_erase.mp ((mem_insert.mp hx).resolve_left h)).2; linarith
      · rw [new_co hc hn, e]
        refine sum_congr rfl fun x hx => ?_
        (try dsimp only)
        rw [ite_eq_left rfl]
        have : x ≠ ctr U := fun q => hn (q ▸ hx)
        congr 1
        split_ifs with h
        · rw [h, add_zero]
        · ring
    · exact ⟨U, mem_union_left _ (mem_erase.mpr ⟨hUT, hU⟩), hv⟩
  · intro U hU U' hU'
    refine Set.Subset.antisymm ?_ (Set.subset_inter (cone_mono inter_subset_left) (cone_mono inter_subset_right))
    rcases mem_union.mp hU with hU | hU <;> rcases mem_union.mp hU' with hU' | hU'
    · exact (hK.face U (mem_erase.mp hU).2 U' (mem_erase.mp hU').2).le
    · obtain ⟨c, hc, rfl⟩ := ms.mp hU'
      exact mix U hU c hc
    · obtain ⟨c, hc, rfl⟩ := ms.mp hU
      rw [Set.inter_comm, Finset.inter_comm]; exact mix U' hU' c hc
    · obtain ⟨c, hc, rfl⟩ := ms.mp hU
      obtain ⟨d, hd, rfl⟩ := ms.mp hU'
      exact two c hc d hd
  · ext x
    simp only [corners, mem_biUnion, mem_union, mem_insert, id]
    constructor
    · rintro ⟨U, hU | hU, hx⟩
      · exact Or.inr ⟨U, (mem_erase.mp hU).2, hx⟩
      · obtain ⟨c, hc, rfl⟩ := ms.mp hU
        rcases mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr ⟨T, hT, (mem_erase.mp hx).2⟩
    · have pick : ∀ y : V4, ∃ c ∈ T, c ≠ y := fun y => by
        obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (T.erase y).card by have := pred_card_le_card_erase (s := T) (a := y); omega)
        exact ⟨c, (mem_erase.mp hc).2, (mem_erase.mp hc).1⟩
      rintro (rfl | ⟨U, hU, hx⟩)
      · obtain ⟨c, hc, _⟩ := pick 0
        exact ⟨_, Or.inr (ms.mpr ⟨c, hc, rfl⟩), mem_insert_self _ _⟩
      · by_cases hUT : U = T
        · subst hUT
          obtain ⟨c, hc, hne⟩ := pick x
          exact ⟨_, Or.inr (ms.mpr ⟨c, hc, rfl⟩), mem_insert_of_mem (mem_erase.mpr ⟨hne.symm, hx⟩)⟩
        · exact ⟨U, Or.inl (mem_erase.mpr ⟨hUT, hU⟩), hx⟩

/-- **`r` new corners inside `T`**, placed in the same way in every sphere that has the tetrahedron `T` -/
theorem pad (r : ℕ) : ∀ T : Finset V4, ∃ (P : Finset (Finset V4)) (X : Finset V4), ∀ K, StraightSphere K → T ∈ K →
    StraightSphere (K.erase T ∪ P) ∧ X.card = r ∧ Disjoint X (corners K) ∧ corners (K.erase T ∪ P) = corners K ∪ X ∧ (∀ U ∈ P, U ∉ K.erase T) ∧
      ∀ t ⊆ T, t.card ≤ 3 → ∃ U ∈ P, t ⊆ U := by
  classical
  induction r with
  | zero =>
    intro T
    refine ⟨{T}, ∅, fun K hK hT => ?_⟩
    have e : K.erase T ∪ {T} = K := by rw [union_comm, ← insert_eq, insert_erase hT]
    rw [e]
    exact ⟨hK, rfl, disjoint_empty_left _, by simp, by simp, fun t ht _ => ⟨T, by simp, ht⟩⟩
  | succ r ih =>
    intro T
    rcases T.eq_empty_or_nonempty with h0 | ⟨c0, hc0⟩
    · exact ⟨∅, ∅, fun K hK hT => absurd (hK.card4 T hT) (by rw [h0]; simp)⟩
    set T1 := insert (ctr T) (T.erase c0) with hT1
    obtain ⟨P, X, h⟩ := ih T1
    refine ⟨(star T).erase T1 ∪ P, insert (ctr T) X, fun K hK hT => ?_⟩
    obtain ⟨s1, s2, s3⟩ := step hK hT
    have m1 : T1 ∈ star T := mem_image_of_mem _ hc0
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h _ s1 (mem_union_right _ m1)
    have new : ∀ U ∈ star T, U ∉ K := by
      intro U hU hUK
      obtain ⟨c, _, rfl⟩ := mem_image.mp hU
      exact s2 (mem_biUnion.mpr ⟨_, hUK, mem_insert_self _ _⟩)
    have e : K.erase T ∪ ((star T).erase T1 ∪ P) = (K.erase T ∪ star T).erase T1 ∪ P := by
      rw [erase_union_distrib, erase_eq_of_notMem (s := K.erase T) fun q => new _ m1 (mem_erase.mp q).2, union_assoc]
    rw [e]
    rw [s3] at g3 g4
    refine ⟨g1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fun q => disjoint_left.mp g3 q (mem_insert_self _ _), g2]
    · rw [disjoint_insert_left]
      exact ⟨s2, disjoint_of_subset_right (subset_insert _ _) g3⟩
    · rw [g4]; ext x; simp only [mem_union, mem_insert]; tauto
    · intro U hU hUK
      rcases mem_union.mp hU with hU | hU
      · exact new U (mem_erase.mp hU).2 (mem_erase.mp hUK).2
      · refine g5 U hU (mem_erase.mpr ⟨?_, mem_union_left _ hUK⟩)
        rintro rfl; exact new _ m1 (mem_erase.mp hUK).2
    · intro t ht h3
      have h4 := hK.card4 T hT
      obtain ⟨c, hc, hcn⟩ : ∃ c ∈ T, c ∉ t := by
        by_contra q; push Not at q
        have := card_le_card (show T ⊆ t from q); omega
      have sub : t ⊆ insert (ctr T) (T.erase c) := fun x hx => mem_insert_of_mem (mem_erase.mpr ⟨fun q => hcn (q ▸ hx), ht hx⟩)
      by_cases hcc : insert (ctr T) (T.erase c) = T1
      · obtain ⟨U, hU, hU'⟩ := g6 t (hcc ▸ sub) h3
        exact ⟨U, mem_union_right _ hU, hU'⟩
      · exact ⟨_, mem_union_left _ (mem_erase.mpr ⟨hcc, mem_image_of_mem _ hc⟩), sub⟩

/-- **The bracket of Theorem 1: every number of corners from 9 on** -/
theorem theorem1all : Theorem1all := by
  classical
  intro n hn
  obtain ⟨K, M, h1, h2, ⟨h3, h3'⟩, h4⟩ := theorem1 (n / 3) (by omega)
  obtain ⟨T, hT, _⟩ := h1.cover 0
  obtain ⟨P, X, h⟩ := pad (n - 3 * (n / 3)) T
  obtain ⟨g1, g2, g3, g4, _, g6⟩ := h K h1 hT
  refine ⟨_, M, g1, ?_, ⟨fun t ht => ⟨(h3 t ht).1, ?_⟩, h3'⟩, h4⟩
  · rw [g4, card_union_of_disjoint g3.symm, h2, g2]; omega
  · obtain ⟨U, hU, htU⟩ := (h3 t ht).2
    by_cases hUT : U = T
    · obtain ⟨U', hU', q⟩ := g6 t (hUT ▸ htU) (h3 t ht).1.le
      exact ⟨U', mem_union_right _ hU', q⟩
    · exact ⟨U, mem_union_left _ (mem_erase.mpr ⟨hUT, hU⟩), htU⟩

end Straight
#print axioms Straight.theorem1all
