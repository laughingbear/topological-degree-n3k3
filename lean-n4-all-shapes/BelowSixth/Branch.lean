import BelowSixth.BallTree2

/-!
# P707, section 5: branches of the tree of tetrahedra
`Br U V S`: `V` is a connected part of `U` and only its tetrahedron `S` may have neighbours in `U` outside `V`.
`split`: without `S` such a part falls into parts of the same kind, one for each neighbour of `S` in `V`.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {B U V W : Finset (Finset V5)} {S S' N : Finset V5}

lemma conn_single (S : Finset V5) : Conn {S} := by
  intro U' h hne _
  rcases subset_singleton_iff.mp h with rfl | rfl
  · simp at hne
  · rfl

/-- two connected sets with a common element or an adjacent pair -/
lemma conn_union (hU : Conn U) (hV : Conn V) (h : ∃ A ∈ U, ∃ A' ∈ V, A = A' ∨ (A ∩ A').card = 3) : Conn (U ∪ V) := by
  classical
  intro W hW hne hcl
  obtain ⟨A, hA, A', hA', hAA⟩ := h
  have cU : (W ∩ U).Nonempty → U ⊆ W := fun hn => by
    have := hU (W ∩ U) inter_subset_right hn (fun X hX Y hY hc =>
      mem_inter.mpr ⟨hcl X (mem_inter.mp hX).1 Y (mem_union_left _ hY) hc, hY⟩)
    rw [← this]; exact inter_subset_left
  have cV : (W ∩ V).Nonempty → V ⊆ W := fun hn => by
    have := hV (W ∩ V) inter_subset_right hn (fun X hX Y hY hc =>
      mem_inter.mpr ⟨hcl X (mem_inter.mp hX).1 Y (mem_union_right _ hY) hc, hY⟩)
    rw [← this]; exact inter_subset_left
  have both : U ⊆ W ∧ V ⊆ W := by
    obtain ⟨X, hX⟩ := hne
    rcases mem_union.mp (hW hX) with h | h
    · have u := cU ⟨X, mem_inter.mpr ⟨hX, h⟩⟩
      refine ⟨u, ?_⟩
      rcases hAA with rfl | e
      · exact cV ⟨A, mem_inter.mpr ⟨u hA, hA'⟩⟩
      · exact cV ⟨A', mem_inter.mpr ⟨hcl A (u hA) A' (mem_union_right _ hA') e, hA'⟩⟩
    · have v := cV ⟨X, mem_inter.mpr ⟨hX, h⟩⟩
      refine ⟨?_, v⟩
      rcases hAA with rfl | e
      · exact cU ⟨A, mem_inter.mpr ⟨v hA', hA⟩⟩
      · exact cU ⟨A, mem_inter.mpr ⟨hcl A' (v hA') A (mem_union_left _ hA) (by rwa [inter_comm]), hA⟩⟩
  exact subset_antisymm hW (union_subset both.1 both.2)

open Classical in
/-- the part of `W` that hangs together with `N` -/
noncomputable def comp (W : Finset (Finset V5)) (N : Finset V5) : Finset (Finset V5) :=
  W.filter fun A => ∃ V ⊆ W, Conn V ∧ N ∈ V ∧ A ∈ V

lemma comp_sub : comp W N ⊆ W := by classical exact filter_subset _ _
lemma mem_comp_self (h : N ∈ W) : N ∈ comp W N := by
  classical exact mem_filter.mpr ⟨h, {N}, singleton_subset_iff.mpr h, conn_single N, by simp, by simp⟩

lemma comp_closed {A A' : Finset V5} (h : A ∈ comp W N) (hA' : A' ∈ W) (hc : (A ∩ A').card = 3) : A' ∈ comp W N := by
  classical
  obtain ⟨_, V, h1, h2, h3, h4⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hA', V ∪ {A'}, union_subset h1 (singleton_subset_iff.mpr hA'),
    conn_union h2 (conn_single A') ⟨A, h4, A', by simp, Or.inr hc⟩, mem_union_left _ h3, by simp⟩

lemma comp_conn : Conn (comp W N) := by
  classical
  intro V hV hne hcl
  -- every connected set through `N` that meets `V` lies in `V`
  have key : ∀ Z ⊆ W, Conn Z → N ∈ Z → (V ∩ Z).Nonempty → Z ⊆ V := by
    intro Z h1 h2 h3 h4
    have sub : Z ⊆ comp W N := fun A hA => mem_filter.mpr ⟨h1 hA, Z, h1, h2, h3, hA⟩
    have := h2 (V ∩ Z) inter_subset_right h4 (fun X hX Y hY hc => mem_inter.mpr ⟨hcl X (mem_inter.mp hX).1 Y (sub hY) hc, hY⟩)
    rw [← this]; exact inter_subset_left
  obtain ⟨A, hA⟩ := hne
  obtain ⟨_, Z, z1, z2, z3, z4⟩ := mem_filter.mp (hV hA)
  have hN : N ∈ V := key Z z1 z2 z3 ⟨A, mem_inter.mpr ⟨hA, z4⟩⟩ z3
  refine subset_antisymm hV fun A' hA' => ?_
  obtain ⟨_, Z, z1, z2, z3, z4⟩ := mem_filter.mp hA'
  exact key Z z1 z2 z3 ⟨N, mem_inter.mpr ⟨hN, z3⟩⟩ z4

/-- a part `V` of `U` whose only exit is at `S` -/
structure Br (U V : Finset (Finset V5)) (S : Finset V5) : Prop where
  sub : V ⊆ U
  conn : Conn V
  mem : S ∈ V
  exit : ∀ A ∈ V, A ≠ S → ∀ A' ∈ U, (A ∩ A').card = 3 → A' ∈ V

open Classical in
/-- the branch behind the neighbour `N` of `S` -/
noncomputable def beh (V : Finset (Finset V5)) (S N : Finset V5) : Finset (Finset V5) := comp (V.erase S) N

variable (tr : Tree B)
include tr

lemma beh_one (hV : V ⊆ B) (hS : S ∈ V) {N' : Finset V5} (hN : N ∈ V) (hne : N ≠ S) (hN' : N' ∈ beh V S N) (h1 : (S ∩ N).card = 3)
    (h2 : (S ∩ N').card = 3) : N = N' := by
  classical
  by_contra hd
  have sub : beh V S N ⊆ V.erase S := comp_sub
  have m := mem_comp_self (W := V.erase S) (N := N) (mem_erase.mpr ⟨hne, hN⟩)
  have := tr.cross_le (U := {S}) (V := beh V S N) (singleton_subset_iff.mpr (hV hS)) ((sub.trans (erase_subset _ _)).trans hV)
    (disjoint_singleton_left.mpr fun h => (mem_erase.mp (sub h)).1 rfl) (conn_single S) comp_conn (singleton_nonempty S) ⟨N, m⟩
  have two : ({(S, N), (S, N')} : Finset (Finset V5 × Finset V5)).card ≤ cross {S} (beh V S N) := by
    unfold cross
    refine card_le_card fun x hx => ?_
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨by simp, m⟩, h1⟩
    · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_product.mpr ⟨by simp, hN'⟩, h2⟩
  rw [card_pair (fun h => hd (Prod.mk.inj h).2)] at two
  omega

/-- the branch behind a neighbour is a part of the same kind -/
theorem beh_br (hU : U ⊆ B) (h : Br U V S) (hN : N ∈ V) (hne : N ≠ S) (h3 : (S ∩ N).card = 3) : Br U (beh V S N) N := by
  classical
  have sub : beh V S N ⊆ V.erase S := comp_sub
  have m := mem_comp_self (W := V.erase S) (N := N) (mem_erase.mpr ⟨hne, hN⟩)
  refine ⟨(sub.trans (erase_subset _ _)).trans h.sub, comp_conn, m, fun A hA hAN A' hA' hc => ?_⟩
  have hAV := mem_erase.mp (sub hA)
  have hA'V := h.exit A hAV.2 hAV.1 A' hA' hc
  refine comp_closed hA (mem_erase.mpr ⟨?_, hA'V⟩) hc
  rintro rfl
  exact hAN (beh_one tr (h.sub.trans hU) h.mem hN hne hA h3 (by rwa [inter_comm])).symm

/-- branches behind different neighbours are disjoint -/
theorem beh_disj (hU : U ⊆ B) (h : Br U V S) {N' : Finset V5} (hN : N ∈ V) (hne : N ≠ S) (h3 : (S ∩ N).card = 3)
    (hN' : N' ∈ V) (hne' : N' ≠ S) (h3' : (S ∩ N').card = 3) (hd : N ≠ N') : Disjoint (beh V S N) (beh V S N') := by
  classical
  rw [disjoint_left]
  intro A hA hA'
  obtain ⟨_, Z, z1, z2, z3, z4⟩ := mem_filter.mp hA
  obtain ⟨_, Z', z1', z2', z3', z4'⟩ := mem_filter.mp hA'
  have : N' ∈ beh V S N := mem_filter.mpr ⟨mem_erase.mpr ⟨hne', hN'⟩, Z ∪ Z', union_subset z1 z1',
    conn_union z2 z2' ⟨A, z4, A, z4', Or.inl rfl⟩, mem_union_left _ z3, mem_union_right _ z3'⟩
  exact hd (beh_one tr (h.sub.trans hU) h.mem hN hne this h3 h3')

omit tr in
/-- `S` and the branches behind its neighbours are everything -/
theorem beh_cover (h : Br U V S) : ∀ A ∈ V, A = S ∨ ∃ N ∈ V, N ≠ S ∧ (S ∩ N).card = 3 ∧ A ∈ beh V S N := by
  classical
  let W := V.filter fun A => A = S ∨ ∃ N ∈ V, N ≠ S ∧ (S ∩ N).card = 3 ∧ A ∈ beh V S N
  have hW : W = V := by
    refine h.conn W (filter_subset _ _) ⟨S, mem_filter.mpr ⟨h.mem, Or.inl rfl⟩⟩ fun A hA A' hA' hc => ?_
    refine mem_filter.mpr ⟨hA', ?_⟩
    by_cases e : A' = S
    · exact Or.inl e
    right
    rcases (mem_filter.mp hA).2 with rfl | ⟨N, h1, h2, h3, h4⟩
    · exact ⟨A', hA', e, hc, mem_comp_self (mem_erase.mpr ⟨e, hA'⟩)⟩
    · exact ⟨N, h1, h2, h3, comp_closed h4 (mem_erase.mpr ⟨e, hA'⟩) hc⟩
  intro A hA; rw [← hW] at hA; exact (mem_filter.mp hA).2

lemma beh_lt (h : Br U V S) : (beh V S N).card < V.card := by
  classical
  have : beh V S N ⊆ V.erase S := comp_sub
  have := card_le_card this
  rw [card_erase_of_mem h.mem] at this
  have := card_pos.mpr ⟨S, h.mem⟩; omega

omit tr in
/-- the corners of a connected part, compared with the whole -/
lemma corners_grow (hB : Conn B) (h4 : ∀ S ∈ B, S.card = 4) : ∀ (n : ℕ) (A : Finset (Finset V5)), A ⊆ B → A.Nonempty → (B \ A).card = n →
    (B.biUnion id).card ≤ (A.biUnion id).card + n := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA _ h
    rw [subset_antisymm hA (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h))]; omega
  | succ n ih =>
    intro A hA hne h
    have ex : ∃ S ∈ A, ∃ S' ∈ B, S' ∉ A ∧ (S ∩ S').card = 3 := by
      by_contra k; push Not at k
      have := hB A hA hne fun S hS S' hS' hc => by by_contra q; exact k S hS S' hS' q hc
      rw [this, sdiff_self] at h; simp at h
    obtain ⟨S, hS, S', hS', hn, hc⟩ := ex
    have := ih (insert S' A) (insert_subset hS' hA) (insert_nonempty _ _) (by
      rw [sdiff_insert, card_erase_of_mem (mem_sdiff.mpr ⟨hS', hn⟩), h]; omega)
    have le : ((insert S' A).biUnion id).card ≤ (A.biUnion id).card + 1 := by
      rw [biUnion_insert]
      have e : id S' ∪ A.biUnion id = (S' \ (S ∩ S')) ∪ A.biUnion id := by
        ext x; simp only [id, mem_union, mem_sdiff, mem_inter, mem_biUnion]
        constructor
        · rintro (hx | hx)
          · by_cases hxS : x ∈ S
            · exact Or.inr ⟨S, hS, hxS⟩
            · exact Or.inl ⟨hx, fun q => hxS q.1⟩
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx.1
          · exact Or.inr hx
      rw [e]
      have a := card_union_le (S' \ (S ∩ S')) (A.biUnion id)
      have b : (S' \ (S ∩ S')).card = 1 := by rw [card_sdiff_of_subset inter_subset_right, h4 S' hS', hc]
      omega
    omega

end Shapes.P707
