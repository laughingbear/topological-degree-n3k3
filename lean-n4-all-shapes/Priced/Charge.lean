import Priced.Sums
import Priced.Exact
import Priced.Place

/-!
# P881, Lemma 2: no broken fact is charged beyond its price
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4}

/-- **The planar step of Lemma 2** (instead of `K_(3,3)`: count the surface tetrahedra at `e` in the hull of six corners).
`T` a surface tetrahedron, `e` a corner of it; at most one further corner is joined to the three others in the link of `e`. -/
lemma one_end {Z : Finset V5} (hZ : Config Z) {T : Finset V5} (hT : IsFacet Z T) {e x y : V5} (he : e ∈ T) (hx : x ∈ Z) (hxT : x ∉ T)
    (hy : y ∈ Z) (hyT : y ∉ T) (hxy : x ≠ y) (h1 : ∀ c ∈ T.erase e, IsFace Z {e, c, x}) (h2 : ∀ c ∈ T.erase e, IsFace Z {e, c, y}) : False := by
  classical
  set Y := insert x (insert y T) with hY
  have hYZ : Y ⊆ Z := insert_subset hx (insert_subset hy hT.1)
  have cY : Y.card = 6 := by
    rw [hY, card_insert_of_notMem (by rw [mem_insert, not_or]; exact ⟨hxy, hxT⟩), card_insert_of_notMem hyT, hT.2.1]
  have hXY := hZ.mono hYZ
  have h5 : 5 ≤ Y.card := by omega
  have TY : T ⊆ Y := (subset_insert _ _).trans (subset_insert _ _)
  have fT : IsFacet Y T := by
    obtain ⟨_, a2, l, l0, l1⟩ := hT
    exact ⟨TY, a2, l, l0, fun z hz => l1 z (hYZ hz)⟩
  set τ := T.erase e with hτ
  set π : Finset V5 := {x, y} with hπ
  have cτ : τ.card = 3 := by rw [hτ, card_erase_of_mem he, hT.2.1]
  have cπ : π.card = 2 := card_pair hxy
  have πT : ∀ r ∈ π, r ∉ T := fun r hr => by
    rcases mem_insert.mp hr with rfl | hr
    · exact hxT
    · rw [mem_singleton.mp hr]; exact hyT
  have face : ∀ c ∈ τ, ∀ r ∈ π, IsFace Y {e, c, r} := by
    intro c hc r hr
    have s : ({e, c, r} : Finset V5) ⊆ Y := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact TY he
      · exact TY (mem_erase.mp hc).2
      · rcases mem_insert.mp hr with rfl | hr
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hr]; exact mem_insert_of_mem (mem_insert_self _ _)
    rcases mem_insert.mp hr with rfl | hr'
    · exact (h1 c hc).mono hYZ s
    · rw [mem_singleton.mp hr'] at s ⊢; exact (h2 c hc).mono hYZ s
  let S := star hXY h5 {e}
  have mS : ∀ t, t ∈ S ↔ IsFacet Y t ∧ e ∈ t := fun t => by rw [mem_star, singleton_subset_iff]
  have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := τ ×ˢ π) (t := S) (fun e t => e.1 ∈ t ∧ e.2 ∈ t)
  have a : ∀ z ∈ τ ×ˢ π, (bipartiteAbove (fun (e : V5 × V5) t => e.1 ∈ t ∧ e.2 ∈ t) S z).card = 2 := by
    intro z hz
    obtain ⟨k1, k2⟩ := mem_product.mp hz
    obtain ⟨a, b, hab, ha, hb, hf⟩ := facets_at_face hXY h5 (face z.1 k1 z.2 k2)
    have : bipartiteAbove (fun (e : V5 × V5) t => e.1 ∈ t ∧ e.2 ∈ t) S z = {insert a {e, z.1, z.2}, insert b {e, z.1, z.2}} := by
      ext t
      rw [bipartiteAbove, mem_filter, mS, mem_insert, mem_singleton, ← hf t]
      constructor
      · rintro ⟨⟨b1, b2⟩, b3, b4⟩
        exact ⟨b1, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption⟩
      · rintro ⟨b1, b2⟩; exact ⟨⟨b1, b2 (by simp)⟩, b2 (by simp), b2 (by simp)⟩
    rw [this, card_pair]
    intro e'
    have : a ∈ insert b ({e, z.1, z.2} : Finset V5) := e' ▸ mem_insert_self _ _
    exact (mem_insert.mp this).elim hab (mem_sdiff.mp ha).2
  have b : ∀ t ∈ S, (bipartiteBelow (fun (e : V5 × V5) t => e.1 ∈ t ∧ e.2 ∈ t) (τ ×ˢ π) t).card ≤ if t = T then 0 else 2 := by
    intro t ht
    obtain ⟨k1, k2⟩ := (mS t).mp ht
    have e1 : bipartiteBelow (fun (e : V5 × V5) t => e.1 ∈ t ∧ e.2 ∈ t) (τ ×ˢ π) t = (τ ∩ t) ×ˢ (π ∩ t) := by
      ext z; simp only [bipartiteBelow, mem_filter, mem_product, mem_inter]; tauto
    rw [e1, card_product]
    split_ifs with htT
    · have : π ∩ t = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr => πT r (mem_inter.mp hr).1 (htT ▸ (mem_inter.mp hr).2)
      rw [this, card_empty, mul_zero]
    have d' : Disjoint (τ ∩ t) (π ∩ t) := disjoint_left.mpr fun r h h' => πT r (mem_inter.mp h').1 (mem_erase.mp (mem_inter.mp h).1).2
    have s : (τ ∩ t) ∪ (π ∩ t) ⊆ t.erase e := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hz).1).1, (mem_inter.mp hz).2⟩
      · exact mem_erase.mpr ⟨fun k => πT z (mem_inter.mp hz).1 (k ▸ he), (mem_inter.mp hz).2⟩
    have c := card_le_card s
    rw [card_union_of_disjoint d', card_erase_of_mem k2, k1.2.1] at c
    generalize (τ ∩ t).card = m at *
    generalize (π ∩ t).card = k at *
    have : m ≤ 3 := by omega
    interval_cases m <;> omega
  have TS : T ∈ S := (mS T).mpr ⟨fT, he⟩
  have s2 := sum_le_sum b
  rw [← dc, sum_congr rfl a, sum_const, card_product, cτ, cπ, smul_eq_mul, ← add_sum_erase _ _ TS, ite_eq_left rfl,
    sum_congr rfl fun t ht => ite_eq_right (mem_erase.mp ht).1, sum_const, card_erase_of_mem TS, smul_eq_mul] at s2
  have cc := corner_count hXY h5 ⟨T, TS⟩
  have nn : (nbrs hXY h5 e).card ≤ 5 := by
    have : nbrs hXY h5 e ⊆ Y.erase e := fun z hz => by
      unfold nbrs at hz
      obtain ⟨k1, k2, _⟩ := mem_filter.mp hz; exact mem_erase.mpr ⟨k2, k1⟩
    have := card_le_card this
    rwa [card_erase_of_mem (TY he), cY] at this
  change S.card + 4 = _ at cc
  omega

lemma ring_face (hX : Config X) {a b c : V5} (h : c ∈ ring' X a b) (hab : a ≠ b) : IsFace X {a, c, b} := by
  classical
  obtain ⟨_, h1, h2, T, t1, t2, t3, t4⟩ := mem_filter.mp h
  refine (mem_tets.mp t1).face hX ?_ ?_
  · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1.symm, hab⟩), card_pair h2]

open Classical in
/-- **F0: a negative surface tetrahedron is used in at most four stars** (one end is a corner of it) -/
lemma count_F0 (hX : Config X) : ∑ e ∈ X.offDiag, (F0 X C e.1 e.2).card ≤ 4 * numNeg X C := by
  have r : 4 * numNeg X C = (((tets X).filter fun A => ¬ PosT X C A).sigma fun A => A).card := by
    rw [card_sigma, sum_congr rfl fun A hA => (mem_tets.mp (mem_filter.mp hA).1).2.1, sum_const, smul_eq_mul, mul_comm]; rfl
  rw [← card_sigma, r]
  refine card_le_card_of_injOn (fun x => (⟨x.2, x.1.1⟩ : Σ _ : Finset V5, V5)) (fun x hx => ?_) fun x hx y hy h => ?_
  · obtain ⟨_, h2⟩ := mem_sigma.mp hx
    obtain ⟨k1, k2, k3, _⟩ := mem_filter.mp h2
    exact mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨k1, k2⟩, k3⟩)
  · obtain ⟨⟨a, b⟩, T⟩ := x
    obtain ⟨⟨a', b'⟩, T'⟩ := y
    have e1 : T = T' := congrArg Sigma.fst h
    subst e1
    have e2 : a = a' := eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp h).2
    subst e2
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    obtain ⟨h1', h2'⟩ := mem_sigma.mp hy
    obtain ⟨_, hb, hab⟩ := mem_offDiag.mp h1
    obtain ⟨_, hb', hab'⟩ := mem_offDiag.mp h1'
    obtain ⟨k1, _, k3, k4, k5⟩ := mem_filter.mp h2
    obtain ⟨_, _, _, k4', k5'⟩ := mem_filter.mp h2'
    have : b = b' := by
      by_contra hne
      exact one_end hX (mem_tets.mp k1) k3 hb k4 hb' k4' hne (fun c hc => ring_face hX (k5 hc) hab) fun c hc => ring_face hX (k5' hc) hab'
    rw [this]

open Classical in
/-- **F1: a hole pair is used in at most four stars** -/
lemma count_F1 (hX : Config X) (h6 : 6 ≤ X.card) : ∑ e ∈ X.offDiag, (F1 X C e.1 e.2).card ≤ 4 * numNP X C := by
  have r : 4 * numNP X C = (((X.sigma fun c => hole X c).filter fun x => ¬ Pat C x.1 x.2).sigma fun x => x.2).card := by
    rw [card_sigma, sum_congr rfl fun x hx => (hole_facts (mem_sigma.mp (mem_filter.mp hx).1).2).2.2.1, sum_const, smul_eq_mul, mul_comm]
    congr 1; unfold numNP; rw [← card_sigma]; congr 1
    ext ⟨c, T⟩; simp only [mem_sigma, mem_filter]; tauto
  rw [← card_sigma, r]
  refine card_le_card_of_injOn (fun x => (⟨x.2, x.1.1⟩ : Σ _ : (Σ _ : V5, Finset V5), V5)) (fun x hx => ?_) fun x hx y hy h => ?_
  · obtain ⟨_, h2⟩ := mem_sigma.mp hx
    obtain ⟨k1, k2, k3, _⟩ := mem_filter.mp h2
    exact mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨k1, k2⟩, k3⟩)
  · obtain ⟨⟨a, b⟩, f⟩ := x
    obtain ⟨⟨a', b'⟩, f'⟩ := y
    have e1 : f = f' := congrArg Sigma.fst h
    subst e1
    have e2 : a = a' := eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp h).2
    subst e2
    obtain ⟨c, T⟩ := f
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    obtain ⟨h1', h2'⟩ := mem_sigma.mp hy
    obtain ⟨_, hb, hab⟩ := mem_offDiag.mp h1
    obtain ⟨_, hb', hab'⟩ := mem_offDiag.mp h1'
    obtain ⟨k1, _, k3, k4, k6, k5⟩ := mem_filter.mp h2
    obtain ⟨_, _, _, k4', k6', k5'⟩ := mem_filter.mp h2'
    obtain ⟨cX, hT⟩ := mem_sigma.mp k1
    simp only at k3 k4 k5 k6 k4' k5' k6' cX hT hab hab' hb hb'
    have cT := (hole_facts hT).1
    have fc : ∀ {b}, a ≠ b → b ≠ c → insert c (T.erase a) ⊆ ring' X a b → ∀ d ∈ T.erase a, IsFace (X.erase c) {a, d, b} := by
      intro b hab hbc hr d hd
      have f := ring_face hX (hr (mem_insert_of_mem hd)) hab
      refine f.mono (erase_subset _ _) fun z hz => mem_erase.mpr ⟨?_, f.1 hz⟩
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact fun e => cT (e ▸ k3)
      · exact fun e => cT (e ▸ (mem_erase.mp hd).2)
      · exact hbc
    have : b = b' := by
      by_contra hne
      exact one_end (hX.mono (erase_subset c X)) (mem_tets.mp ((tets_erase hX cX h6).mpr (Or.inr hT))) k3 (mem_erase.mpr ⟨k6, hb⟩) k4
        (mem_erase.mpr ⟨k6', hb'⟩) k4' hne (fc hab k6 k5) (fc hab' k6' k5')
    rw [this]

open Classical in
/-- even pairs of level `L` -/
noncomputable def evL (X : Finset V5) (C : V5 → V4) (L : ℕ) : Finset (Σ _ : Finset V5, V5) :=
  ((X.powersetCard 4).sigma fun T => X \ T).filter fun x => EvenP C x.1 x.2 ∧ lev X x.1 x.2 = L

lemma mem_evL {L : ℕ} {T : Finset V5} {v : V5} : (⟨T, v⟩ : Σ _ : Finset V5, V5) ∈ evL X C L ↔
    (T ⊆ X ∧ T.card = 4) ∧ (v ∈ X ∧ v ∉ T) ∧ EvenP C T v ∧ lev X T v = L := by
  classical
  unfold evL; rw [mem_filter, mem_sigma, mem_powersetCard, mem_sdiff]; simp only [and_assoc]

/-- a fact `(T,B)` gives an even pair of level `|B|` -/
lemma evL_of (hX : Config X) {T B : Finset V5} (h : Beyond X T B) {v : V5} (hv : v ∈ B) (he : EvenP C T v) :
    (⟨T, v⟩ : Σ _ : Finset V5, V5) ∈ evL X C B.card := by
  classical
  have := mem_sdiff.mp (h.2.2.1 hv)
  exact mem_evL.mpr ⟨⟨h.1, h.2.1⟩, this, he, by unfold lev; rw [← beyond_eq_side hX h hv]⟩

open Classical in
/-- **F2: the star is determined by the pair** -/
lemma count_F2 (hX : Config X) : ∑ e ∈ X.offDiag, ((ball X e.1 e.2).filter fun S => EvenP C S e.1).card ≤ (evL X C 2).card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun x => (⟨x.2, x.1.1⟩ : Σ _ : Finset V5, V5)) (fun x hx => ?_) fun x hx y hy h => ?_
  · obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    obtain ⟨k1, k2⟩ := mem_filter.mp h2
    have := evL_of hX (mem_ball.mp k1) (mem_insert_self _ _) k2
    rw [card_pair (mem_offDiag.mp h1).2.2] at this
    exact mem_coe.mpr this
  · obtain ⟨⟨a, b⟩, T⟩ := x
    obtain ⟨⟨a', b'⟩, T'⟩ := y
    have e1 : T = T' := congrArg Sigma.fst h
    subst e1
    have e2 : a = a' := eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp h).2
    subst e2
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    obtain ⟨h1', h2'⟩ := mem_sigma.mp hy
    have s := beyond_eq_side hX (mem_ball.mp (mem_filter.mp h2).1) (mem_insert_self _ _)
    have s' := beyond_eq_side hX (mem_ball.mp (mem_filter.mp h2').1) (mem_insert_self _ _)
    have hab := (mem_offDiag.mp h1).2.2
    simp only at s s' hab
    have : b ∈ ({a, b'} : Finset V5) := by rw [s', ← s]; simp
    rcases mem_insert.mp this with e | e
    · exact absurd e.symm hab
    · rw [mem_singleton.mp e]

open Classical in
/-- **F3: the star is determined by the pair** (two orders of its ends) -/
lemma count_F3 (hX : Config X) : ∑ e ∈ X.offDiag, (F3 X C e.1 e.2).card ≤ 2 * (evL X C 3).card := by
  have r : 2 * (evL X C 3).card = ((evL X C 3).sigma fun x => (side X x.1 x.2).erase x.2).card := by
    rw [card_sigma, sum_congr rfl fun x hx => ?_, sum_const, smul_eq_mul, mul_comm]
    obtain ⟨T, v⟩ := x
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, _, a5⟩ := mem_evL.mp hx
    rw [card_erase_of_mem (side_self hX a1 a2 a3 a4)]; unfold lev at a5; change (side X T v).card - 1 = 2; omega
  have fact : ∀ {a b c : V5} {T : Finset V5}, a ≠ b → (⟨c, T⟩ : Σ _ : V5, Finset V5) ∈ F3 X C a b →
      ({a, b, c} : Finset V5) = side X T c ∧ c ≠ a ∧ c ≠ b ∧ (⟨T, c⟩ : Σ _ : Finset V5, V5) ∈ evL X C 3 := by
    intro a b c T hab h
    obtain ⟨_, k1, _, k3, k4⟩ := mem_filter.mp h
    obtain ⟨_, n1, n2, _⟩ := mem_filter.mp (k1 (mem_insert_self _ _))
    have m : c ∈ ({a, b, c} : Finset V5) := by simp
    refine ⟨beyond_eq_side hX k3 m, n1, n2, ?_⟩
    have := evL_of hX k3 m k4
    rwa [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, fun e => n1 e.symm⟩),
      card_pair fun e => n2 e.symm] at this
  rw [← card_sigma, r]
  refine card_le_card_of_injOn (fun x => (⟨⟨x.2.2, x.2.1⟩, x.1.1⟩ : Σ _ : (Σ _ : Finset V5, V5), V5)) (fun x hx => ?_) fun x hx y hy h => ?_
  · obtain ⟨⟨a, b⟩, ⟨c, T⟩⟩ := x
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    obtain ⟨f1, f2, _, f4⟩ := fact (mem_offDiag.mp h1).2.2 h2
    refine mem_coe.mpr (mem_sigma.mpr ⟨f4, mem_erase.mpr ⟨fun e => f2 e.symm, ?_⟩⟩)
    change a ∈ side X T c
    rw [← f1]; simp
  · obtain ⟨⟨a, b⟩, ⟨c, T⟩⟩ := x
    obtain ⟨⟨a', b'⟩, ⟨c', T'⟩⟩ := y
    obtain ⟨g1, g2⟩ := (Sigma.mk.injEq _ _ _ _).mp h
    obtain ⟨g3, g4⟩ := (Sigma.mk.injEq _ _ _ _).mp g1
    simp only at g3
    subst g3
    have g4 := eq_of_heq g4
    simp only at g4
    subst g4
    have g2 := eq_of_heq g2
    simp only at g2
    subst g2
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    obtain ⟨h1', h2'⟩ := mem_sigma.mp hy
    have hab := (mem_offDiag.mp h1).2.2
    obtain ⟨f1, _, f3, _⟩ := fact hab h2
    obtain ⟨f1', _, _, _⟩ := fact (mem_offDiag.mp h1').2.2 h2'
    have : b ∈ ({a, b', c} : Finset V5) := by rw [f1', ← f1]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | e | e
    · exact absurd e.symm hab
    · rw [e]
    · exact absurd e.symm f3

open Classical in
lemma evenH_le (hX : Config X) : evenH X C ≤ (evL X C 1).card := by
  unfold evenH; rw [← card_sigma]
  refine card_le_card_of_injOn (fun x => (⟨x.2, x.1⟩ : Σ _ : Finset V5, V5)) (fun x hx => ?_) fun x _ y _ h => ?_
  · obtain ⟨_, h2⟩ := mem_sigma.mp hx
    obtain ⟨k1, k2⟩ := mem_filter.mp h2
    have := evL_of hX (mem_hole.mp k1) (mem_singleton_self _) k2
    rw [card_singleton] at this; exact mem_coe.mpr this
  · obtain ⟨g1, g2⟩ := (Sigma.mk.injEq _ _ _ _).mp h
    exact Sigma.ext (eq_of_heq g2) (heq_of_eq g1)

open Classical in
/-- **the prices of the even pairs**: 21, 3.5 and 1 units at levels 1, 2, 3 -/
lemma even_prices : 21 * ((evL X C 1).card : ℝ) + 7 / 2 * (evL X C 2).card + (evL X C 3).card ≤ 105 * costE X C := by
  let Q := (X.powersetCard 4).sigma fun T => X \ T
  have e : costE X C = ∑ x ∈ Q, if EvenP C x.1 x.2 then wL (lev X x.1 x.2) else 0 := by unfold costE; rw [sum_sigma]
  have c : ∀ L, ((evL X C L).card : ℝ) = ∑ x ∈ Q, if EvenP C x.1 x.2 ∧ lev X x.1 x.2 = L then 1 else 0 := fun L => by
    unfold evL; rw [card_filter]; push_cast; rfl
  rw [e, c, c, c, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : EvenP C x.1 x.2
  swap
  · simp [h]
  simp only [h, true_and, ite_true]
  have p := wL_nonneg (lev X x.1 x.2)
  by_cases h1 : lev X x.1 x.2 = 1
  · rw [h1]; unfold wL; norm_num
  by_cases h2 : lev X x.1 x.2 = 2
  · rw [h2]; unfold wL; norm_num
  by_cases h3 : lev X x.1 x.2 = 3
  · rw [h3]; unfold wL; norm_num
  simp only [h1, h2, h3, ite_false]; linarith

open Classical in
lemma fib {α β : Type*} (B : Finset β) (A : Finset α) (f : α → β) [∀ S, DecidablePred fun x => f x = S] : ∑ S ∈ B, (A.filter fun x => f x = S).card ≤ A.card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun S _ => filter_subset _ _)
  · intro S _ S' _ hne
    exact disjoint_left.mpr fun x h h' => hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)

open Classical in
/-- charges put on the tetrahedra of `B` by the facts with the end `a` -/
lemma half_sum (B : Finset (Finset V5)) (a b : V5) : ∑ S ∈ B, half X C B a b S ≤
    6 * (F0 X C a b).card + (F1 X C a b).card + 3 * (B.filter fun S => EvenP C S a).card := by
  unfold half
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h1 : ∑ S ∈ B, ((F0 X C a b).filter fun T => S ∈ places B (T.erase a)).card ≤ 2 * (F0 X C a b).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := F0 X C a b) (fun S T => S ∈ places B (T.erase a))
    unfold bipartiteAbove bipartiteBelow at this
    rw [this, mul_comm]
    refine (sum_le_sum fun T _ => (card_le_card fun S hS => (mem_filter.mp hS).2).trans (places_card (T.erase a))).trans ?_
    rw [sum_const, smul_eq_mul]
  have h2 : ∑ S ∈ B, ((F1 X C a b).filter fun x => place B (insert x.1 (x.2.erase a)) = S).card ≤ (F1 X C a b).card :=
    fib B (F1 X C a b) fun x => place B (insert x.1 (x.2.erase a))
  have h3 : ∑ S ∈ B, (if EvenP C S a then 3 else 0) = 3 * (B.filter fun S => EvenP C S a).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  omega

open Classical in
/-- **All charges of all stars** (ordered pairs of ends) -/
lemma sum_dmg (hX : Config X) (h6 : 6 ≤ X.card) : ∑ e ∈ pairsN X, ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S ≤
    2 * (24 * numNeg X C + 4 * numNP X C + 3 * (evL X C 2).card + (evL X C 3).card) := by
  let H : V5 × V5 → ℕ := fun e => 6 * (F0 X C e.1 e.2).card + (F1 X C e.1 e.2).card + 3 * ((ball X e.1 e.2).filter fun S => EvenP C S e.1).card
  have one : ∀ e ∈ X.offDiag, ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S ≤ H e + H (e.2, e.1) + (F3 X C e.1 e.2).card := by
    intro e _
    unfold dmg
    rw [sum_add_distrib, sum_add_distrib]
    have a := half_sum (X := X) (C := C) (ball X e.1 e.2) e.1 e.2
    have b := half_sum (X := X) (C := C) (ball X e.1 e.2) e.2 e.1
    have c : ∑ S ∈ ball X e.1 e.2, ((F3 X C e.1 e.2).filter fun x => place (ball X e.1 e.2) (insert x.1 x.2) = S).card ≤ (F3 X C e.1 e.2).card :=
      fib (ball X e.1 e.2) (F3 X C e.1 e.2) fun x => place (ball X e.1 e.2) (insert x.1 x.2)
    have d : H (e.2, e.1) = 6 * (F0 X C e.2 e.1).card + (F1 X C e.2 e.1).card + 3 * ((ball X e.1 e.2).filter fun S => EvenP C S e.2).card := by
      change _ + 3 * ((ball X e.2 e.1).filter fun S => EvenP C S e.2).card = _
      rw [ball_comm (p := e.2)]
    rw [d]; exact Nat.add_le_add (Nat.add_le_add a b) c
  have s := (sum_le_sum_of_subset (f := fun e : V5 × V5 => ∑ S ∈ ball X e.1 e.2, dmg X C e.1 e.2 S) (filter_subset (fun e => ¬ edgeDeg X e.1 e.2 = 3) X.offDiag)).trans (sum_le_sum one)
  rw [sum_add_distrib, sum_add_distrib, sum_swapR H] at s
  have hH : ∑ e ∈ X.offDiag, H e = 6 * ∑ e ∈ X.offDiag, (F0 X C e.1 e.2).card + ∑ e ∈ X.offDiag, (F1 X C e.1 e.2).card
      + 3 * ∑ e ∈ X.offDiag, ((ball X e.1 e.2).filter fun S => EvenP C S e.1).card := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  have a0 := count_F0 (C := C) hX
  have a1 := count_F1 (C := C) hX h6
  have a2 := count_F2 (C := C) hX
  have a3 := count_F3 (C := C) hX
  change ∑ e ∈ pairsN X, _ ≤ _ at s
  omega

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.sum_dmg
