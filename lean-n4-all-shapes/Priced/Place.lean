import Priced.Statement

/-!
# P881, Lemma 4: the place of a broken fact in the tree
-/
open Finset TwoPolygons

namespace Shapes.P707.Priced

variable {B : Finset (Finset V5)}

lemma cross_mono {U U' V V' : Finset (Finset V5)} (h : U ⊆ U') (h' : V ⊆ V') : cross U V ≤ cross U' V' := by
  classical
  unfold cross; exact card_le_card (filter_subset_filter _ (product_subset_product h h'))

/-- counting neighbours in `U ∪ V` -/
lemma e2_super (U V : Finset (Finset V5)) : e2 U + e2 V + 2 * cross (U \ V) (V \ U) = e2 (U ∪ V) + e2 (U ∩ V) := by
  classical
  have a := e2_union (disjoint_sdiff_inter U V)
  rw [sdiff_union_inter] at a
  have b := e2_union (disjoint_sdiff_inter V U)
  rw [sdiff_union_inter, inter_comm V U] at b
  have d1 : Disjoint (U \ V) V := sdiff_disjoint
  have c := e2_union d1
  rw [sdiff_union_self_eq_union] at c
  have e : cross (U \ V) V = cross (U \ V) (V \ U) + cross (U \ V) (U ∩ V) := by
    unfold cross
    rw [← card_union_of_disjoint]
    · congr 1; ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_union, mem_sdiff, mem_inter]; tauto
    · rw [disjoint_left]; rintro ⟨x, y⟩ h h'
      simp only [mem_filter, mem_product, mem_sdiff, mem_inter] at h h'; tauto
  omega

variable (hB : Tree B)
include hB

lemma e2_conn {U : Finset (Finset V5)} (hU : U ⊆ B) (cU : Conn U) (nU : U.Nonempty) : e2 U + 2 = 2 * U.card :=
  le_antisymm (hB.sub hU nU) (conn_e2 cU (fun S h => hB.c4 S (hU h)) nU)

/-- in a tree, two connected parts that meet have a connected intersection, and nothing else is glued between them -/
lemma inter_conn {U V : Finset (Finset V5)} (hU : U ⊆ B) (hV : V ⊆ B) (cU : Conn U) (cV : Conn V) (n : (U ∩ V).Nonempty) :
    Conn (U ∩ V) ∧ cross (U \ V) (V \ U) = 0 ∧ Conn (U ∪ V) := by
  classical
  have a := e2_conn hB hU cU (n.mono inter_subset_left)
  have b := e2_conn hB hV cV (n.mono inter_subset_right)
  have c := hB.sub (union_subset hU hV) (n.mono (inter_subset_left.trans subset_union_left))
  have iB : U ∩ V ⊆ B := inter_subset_left.trans hU
  have d := hB.sub iB n
  have s := e2_super U V
  have k := card_union_add_card_inter U V
  exact ⟨hB.conn_of iB (by omega), by omega, hB.conn_of (union_subset hU hV) (by omega)⟩

/-- two disjoint parts whose union is connected are glued somewhere -/
lemma cross_of_conn {U V : Finset (Finset V5)} (h : Conn (U ∪ V)) (d : Disjoint U V) (nU : U.Nonempty) (nV : V.Nonempty) : 1 ≤ cross U V := by
  classical
  by_contra h0
  have h0 : cross U V = 0 := by omega
  have e := h U subset_union_left nU fun A hA B' hB' k => by
    rcases mem_union.mp hB' with x | x
    · exact x
    · exfalso
      unfold cross at h0
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 (mem_product.mpr ⟨hA, x⟩ : (A, B') ∈ U ×ˢ V) k
  obtain ⟨x, hx⟩ := nV
  have : x ∈ U := by rw [e]; exact mem_union_right _ hx
  exact disjoint_left.mp d this hx

/-- **Helly for three** -/
lemma helly3 {U V W : Finset (Finset V5)} (hU : U ⊆ B) (hV : V ⊆ B) (hW : W ⊆ B) (cU : Conn U) (cV : Conn V) (cW : Conn W)
    (n1 : (U ∩ V).Nonempty) (n2 : (U ∩ W).Nonempty) (n3 : (V ∩ W).Nonempty) : ((U ∩ V) ∩ W).Nonempty := by
  classical
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  have no : ∀ x, x ∈ U → x ∈ V → x ∈ W → False := fun x a b c => by
    have : x ∈ (U ∩ V) ∩ W := mem_inter.mpr ⟨mem_inter.mpr ⟨a, b⟩, c⟩
    rw [h0] at this; exact notMem_empty _ this
  obtain ⟨_, z, cUV⟩ := inter_conn hB hU hV cU cV n1
  have e : (U ∪ V) ∩ W = (U ∩ W) ∪ (V ∩ W) := union_inter_distrib_right U V W
  have c := (inter_conn hB (union_subset hU hV) hW cUV cW (by rw [e]; exact n2.mono subset_union_left)).1
  rw [e] at c
  have k := cross_of_conn hB c (disjoint_left.mpr fun x a b => no x (mem_inter.mp a).1 (mem_inter.mp b).1 (mem_inter.mp a).2) n2 n3
  have : cross (U ∩ W) (V ∩ W) ≤ cross (U \ V) (V \ U) := cross_mono
    (fun x a => mem_sdiff.mpr ⟨(mem_inter.mp a).1, fun b => no x (mem_inter.mp a).1 b (mem_inter.mp a).2⟩)
    (fun x a => mem_sdiff.mpr ⟨(mem_inter.mp a).1, fun b => no x b (mem_inter.mp a).1 (mem_inter.mp a).2⟩)
  omega

/-- **Helly for subtrees**: connected parts that meet pairwise have a common tetrahedron with every connected part that meets all of them -/
lemma helly (F : Finset (Finset (Finset V5))) : (∀ A ∈ F, A ⊆ B ∧ Conn A) → (∀ A ∈ F, ∀ A' ∈ F, (A ∩ A').Nonempty) →
    ∀ U ⊆ B, Conn U → U.Nonempty → (∀ A ∈ F, (U ∩ A).Nonempty) → ∃ S ∈ U, ∀ A ∈ F, S ∈ A := by
  classical
  induction F using Finset.induction_on with
  | empty => intro _ _ U _ _ n _; obtain ⟨S, hS⟩ := n; exact ⟨S, hS, by simp⟩
  | insert A F _ ih =>
    intro h1 h2 U hU cU _ h3
    obtain ⟨a1, a2⟩ := h1 A (mem_insert_self _ _)
    have n := h3 A (mem_insert_self _ _)
    obtain ⟨S, hS, h⟩ := ih (fun A' h => h1 A' (mem_insert_of_mem h)) (fun A' h A'' h' => h2 A' (mem_insert_of_mem h) A'' (mem_insert_of_mem h'))
      (U ∩ A) (inter_subset_left.trans hU) (inter_conn hB hU a1 cU a2 n).1 n fun A' h => by
        have b := h1 A' (mem_insert_of_mem h)
        exact helly3 hB hU a1 b.1 cU a2 b.2 n (h3 A' (mem_insert_of_mem h)) (h2 A (mem_insert_self _ _) A' (mem_insert_of_mem h))
    refine ⟨S, (mem_inter.mp hS).1, fun A' h' => ?_⟩
    rcases mem_insert.mp h' with e | h'
    · rw [e]; exact (mem_inter.mp hS).2
    · exact h A' h'

/-- if two connected parts are disjoint, one tetrahedron lies in every connected part that meets both -/
lemma gate {P Q : Finset (Finset V5)} (hP : P ⊆ B) (hQ : Q ⊆ B) (cP : Conn P) (cQ : Conn Q) (nP : P.Nonempty) (nQ : Q.Nonempty)
    (d : Disjoint P Q) : ∃ S ∈ B, ∀ O ⊆ B, Conn O → (O ∩ P).Nonempty → (O ∩ Q).Nonempty → S ∈ O := by
  classical
  let F := B.powerset.filter fun O => Conn O ∧ (O ∩ P).Nonempty ∧ (O ∩ Q).Nonempty
  have mF : ∀ O, O ∈ F ↔ O ⊆ B ∧ Conn O ∧ (O ∩ P).Nonempty ∧ (O ∩ Q).Nonempty := fun O => by rw [mem_filter, mem_powerset]
  have dis := disjoint_left.mp d
  have pair : ∀ O ∈ F, ∀ O' ∈ F, (O ∩ O').Nonempty := by
    intro O h O' h'
    obtain ⟨a1, a2, a3, a4⟩ := (mF O).mp h
    obtain ⟨b1, b2, b3, b4⟩ := (mF O').mp h'
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have no : ∀ x, x ∈ O → x ∈ O' → False := fun x a b => by
      have : x ∈ O ∩ O' := mem_inter.mpr ⟨a, b⟩
      rw [h0] at this; exact notMem_empty _ this
    -- one gluing between `P ∩ O'` and `Q ∩ O`
    have one : ∀ {O O' : Finset (Finset V5)}, O ⊆ B → O' ⊆ B → Conn O → Conn O' → (O ∩ P).Nonempty → (O ∩ Q).Nonempty → (O' ∩ P).Nonempty →
        (O' ∩ Q).Nonempty → (∀ x, x ∈ O → x ∈ O' → False) → 1 ≤ cross (P ∩ O') (Q ∩ O) := by
      intro O O' a1 b1 a2 b2 a3 a4 b3 b4 no
      have u1 := (inter_conn hB a1 hP a2 cP a3).2.2
      have u2 := (inter_conn hB b1 hQ b2 cQ b4).2.2
      have e : (O ∪ P) ∩ (O' ∪ Q) = (P ∩ O') ∪ (Q ∩ O) := by
        ext x; simp only [mem_inter, mem_union]
        have := no x; have := @dis x; tauto
      have n : (P ∩ O').Nonempty := by rw [inter_comm]; exact b3
      have n' : (Q ∩ O).Nonempty := by rw [inter_comm]; exact a4
      have c := (inter_conn hB (union_subset a1 hP) (union_subset b1 hQ) u1 u2 (by rw [e]; exact n.mono subset_union_left)).1
      rw [e] at c
      exact cross_of_conn hB c (disjoint_left.mpr fun x h h' => dis (mem_inter.mp h).1 (mem_inter.mp h').1) n n'
    have k1 := one a1 b1 a2 b2 a3 a4 b3 b4 no
    have k2 := one b1 a1 b2 a2 b3 b4 a3 a4 fun x h h' => no x h' h
    have k := hB.cross_le hP hQ d cP cQ nP nQ
    have s : cross (P ∩ O') (Q ∩ O) + cross (P ∩ O) (Q ∩ O') ≤ cross P Q := by
      unfold cross
      rw [← card_union_of_disjoint]
      · refine card_le_card ?_
        rintro ⟨x, y⟩ h
        simp only [mem_filter, mem_product, mem_union, mem_inter] at h ⊢; tauto
      · rw [disjoint_left]; rintro ⟨x, y⟩ h h'
        simp only [mem_filter, mem_product, mem_inter] at h h'
        exact no x h'.1.1.2 h.1.1.2
    omega
  have hBF : B ∈ F := (mF B).mpr ⟨subset_rfl, hB.conn, by rw [inter_eq_right.mpr hP]; exact nP, by rw [inter_eq_right.mpr hQ]; exact nQ⟩
  obtain ⟨S, hS, h⟩ := helly hB F (fun A h => ⟨((mF A).mp h).1, ((mF A).mp h).2.1⟩) pair B subset_rfl hB.conn
    (nP.mono hP) fun A h => pair B hBF A h
  exact ⟨S, hS, fun O a b c e => h O ((mF O).mpr ⟨a, b, c, e⟩)⟩

/-- **Lemma 4 of P881.** -/
theorem lemma4 (hc : ∀ c ∈ B.biUnion id, Conn (B.filter fun S => c ∈ S)) {c : Finset V5} (hcB : c ⊆ B.biUnion id) (h3 : 3 ≤ c.card) :
    (∃ P, P.card ≤ 2 ∧ InAll B c P) ∧ (4 ≤ c.card → ∃ S, InAll B c {S}) := by
  classical
  let Sc : V5 → Finset (Finset V5) := fun x => B.filter fun S => x ∈ S
  have sB : ∀ x, Sc x ⊆ B := fun x => filter_subset _ _
  have ne : ∀ x ∈ c, (Sc x).Nonempty := fun x hx => by
    obtain ⟨S, h1, h2⟩ := mem_biUnion.mp (hcB hx); exact ⟨S, mem_filter.mpr ⟨h1, h2⟩⟩
  have meet : ∀ O ⊆ B, c ⊆ O.biUnion id → ∀ x ∈ c, (O ∩ Sc x).Nonempty := fun O hO h x hx => by
    obtain ⟨S, h1, h2⟩ := mem_biUnion.mp (h hx); exact ⟨S, mem_inter.mpr ⟨h1, mem_filter.mpr ⟨hO h1, h2⟩⟩⟩
  by_cases hd : ∃ x ∈ c, ∃ y ∈ c, Disjoint (Sc x) (Sc y)
  · obtain ⟨x, hx, y, hy, d⟩ := hd
    obtain ⟨S, h1, h2⟩ := gate hB (sB x) (sB y) (hc x (hcB hx)) (hc y (hcB hy)) (ne x hx) (ne y hy) d
    have k : InAll B c {S} := ⟨singleton_subset_iff.mpr h1, fun O a _ b e => ⟨S, mem_singleton_self _, h2 O a b (meet O a e x hx) (meet O a e y hy)⟩⟩
    exact ⟨⟨{S}, by simp, k⟩, fun _ => ⟨S, k⟩⟩
  · push Not at hd
    have all : ∀ O ⊆ B, O.Nonempty → Conn O → c ⊆ O.biUnion id → ∃ S ∈ O, c ⊆ S := by
      intro O a n b e
      obtain ⟨S, h1, h2⟩ := helly hB (c.image Sc) (fun A h => by obtain ⟨x, hx, rfl⟩ := mem_image.mp h; exact ⟨sB x, hc x (hcB hx)⟩)
        (fun A h A' h' => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp h; obtain ⟨y, hy, rfl⟩ := mem_image.mp h'
          exact not_disjoint_iff_nonempty_inter.mp (hd x hx y hy))
        O a b n (fun A h => by obtain ⟨x, hx, rfl⟩ := mem_image.mp h; exact meet O a e x hx)
      exact ⟨S, h1, fun x hx => (mem_filter.mp (h2 _ (mem_image_of_mem _ hx))).2⟩
    have k : InAll B c (B.filter fun S => c ⊆ S) := ⟨filter_subset _ _, fun O a n b e => by
      obtain ⟨S, h1, h2⟩ := all O a n b e; exact ⟨S, mem_filter.mpr ⟨a h1, h2⟩, h1⟩⟩
    refine ⟨⟨_, ?_, k⟩, fun h4 => ?_⟩
    · obtain ⟨τ, hτ, cτ⟩ := exists_subset_card_eq h3
      by_contra! h
      obtain ⟨S, S', S'', h1, h2, h3, n1, n2, n3⟩ := two_lt_card_iff.mp h
      have f := fun {S} (h : S ∈ B.filter fun S => c ⊆ S) => mem_filter.mp h
      rcases hB.two τ cτ S (f h1).1 S' (f h2).1 S'' (f h3).1 (hτ.trans (f h1).2) (hτ.trans (f h2).2) (hτ.trans (f h3).2) with e | e | e
      · exact n1 e
      · exact n2 e
      · exact n3 e
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < c.card by omega)
      obtain ⟨S0, h0, _⟩ := all B subset_rfl ((ne x hx).mono (sB x)) hB.conn hcB
      refine ⟨c, singleton_subset_iff.mpr ?_, fun O a n b e => ⟨c, mem_singleton_self _, ?_⟩⟩
      · obtain ⟨S, h1, h2⟩ := all B subset_rfl ⟨S0, h0⟩ hB.conn hcB
        rw [eq_of_subset_of_card_le h2 (by rw [hB.c4 S h1]; exact h4)]; exact h1
      · obtain ⟨S, h1, h2⟩ := all O a n b e
        rw [eq_of_subset_of_card_le h2 (by rw [hB.c4 S (a h1)]; exact h4)]; exact h1

omit hB in
lemma place_spec {c : Finset V5} (h : ∃ S, InAll B c {S}) : place B c ∈ B ∧ ∀ O ⊆ B, O.Nonempty → Conn O → c ⊆ O.biUnion id → place B c ∈ O := by
  unfold place; rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  refine ⟨singleton_subset_iff.mp h1, fun O a n b e => ?_⟩
  obtain ⟨S, s1, s2⟩ := h2 O a n b e
  rw [mem_singleton] at s1; rw [← s1]; exact s2

omit hB in
lemma places_spec {c : Finset V5} (h : ∃ P, P.card ≤ 2 ∧ InAll B c P) : (places B c).card ≤ 2 ∧ InAll B c (places B c) := by
  unfold places; rw [dite_eq_left h]; exact h.choose_spec

omit hB in
lemma places_card (c : Finset V5) : (places B c).card ≤ 2 := by
  by_cases h : ∃ P, P.card ≤ 2 ∧ InAll B c P
  · exact (places_spec h).1
  · unfold places; rw [dite_eq_right h]; simp

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.lemma4
