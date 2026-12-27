import BelowSixth.Statement

/-!
# P707, step 2, part 11: connected sets of tetrahedra with few gluings (a tree), only counting
`e2 U` = number of ordered pairs of neighbours in `U`.
-/
open Finset

namespace Shapes.P707

def Adj (S S' : Finset V5) : Prop := (S ∩ S').card = 3

lemma Adj.symm {S S' : Finset V5} (h : Adj S S') : Adj S' S := by unfold Adj at *; rwa [inter_comm]

open Classical in
noncomputable def e2 (U : Finset (Finset V5)) : ℕ := ((U ×ˢ U).filter fun p => Adj p.1 p.2).card

open Classical in
noncomputable def cross (U V : Finset (Finset V5)) : ℕ := ((U ×ˢ V).filter fun p => Adj p.1 p.2).card

lemma cross_comm (U V : Finset (Finset V5)) : cross U V = cross V U := by
  classical
  unfold cross
  refine card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) <;>
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    obtain ⟨h3, h4⟩ := mem_product.mp h1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h4, h3⟩, h2.symm⟩

lemma e2_union {U V : Finset (Finset V5)} (h : Disjoint U V) : e2 (U ∪ V) = e2 U + e2 V + 2 * cross U V := by
  classical
  have e : ((U ∪ V) ×ˢ (U ∪ V)) = (U ×ˢ U ∪ V ×ˢ V) ∪ (U ×ˢ V ∪ V ×ˢ U) := by
    ext ⟨a, b⟩; simp only [mem_product, mem_union]; tauto
  have d := disjoint_left.mp h
  have h1 : Disjoint (U ×ˢ U) (V ×ˢ V) := by
    rw [disjoint_left]; rintro ⟨a, b⟩ x y; exact d (mem_product.mp x).1 (mem_product.mp y).1
  have h2 : Disjoint (U ×ˢ V) (V ×ˢ U) := by
    rw [disjoint_left]; rintro ⟨a, b⟩ x y; exact d (mem_product.mp x).1 (mem_product.mp y).1
  have h3 : Disjoint (U ×ˢ U ∪ V ×ˢ V) (U ×ˢ V ∪ V ×ˢ U) := by
    rw [disjoint_left]; rintro ⟨a, b⟩ x y
    simp only [mem_union, mem_product] at x y
    rcases x with x | x <;> rcases y with y | y
    · exact d x.2 y.2
    · exact d x.1 y.1
    · exact d y.1 x.1
    · exact d y.2 x.2
  have c := cross_comm U V
  unfold e2 cross at *
  rw [e, filter_union, card_union_of_disjoint (disjoint_filter_filter h3), filter_union, filter_union,
    card_union_of_disjoint (disjoint_filter_filter h1), card_union_of_disjoint (disjoint_filter_filter h2)]
  omega

lemma e2_single {S : Finset V5} (h : S.card = 4) : e2 {S} = 0 := by
  classical
  unfold e2
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro ⟨a, b⟩ hp
  rw [mem_product, mem_singleton, mem_singleton] at hp
  obtain ⟨h1, h2⟩ := hp
  simp only at h1 h2
  rw [h1, h2]; unfold Adj; rw [inter_self, h]; norm_num

/-- a connected set grows from any part, with at least one new gluing for every tetrahedron -/
lemma grow {U : Finset (Finset V5)} (hU : Conn U) (h4 : ∀ S ∈ U, S.card = 4) : ∀ (n : ℕ) (V : Finset (Finset V5)), V ⊆ U →
    V.Nonempty → (U \ V).card = n → e2 V + 2 * n ≤ e2 U := by
  classical
  intro n
  induction n with
  | zero =>
    intro V hV _ h
    have : U = V := subset_antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)) hV
    rw [this]; omega
  | succ n ih =>
    intro V hV hne h
    obtain ⟨A, hA, B, hB, hAB, hBV⟩ : ∃ A ∈ V, ∃ B ∈ U, (A ∩ B).card = 3 ∧ B ∉ V := by
      by_contra! hh
      have := hU V hV hne hh
      rw [this, sdiff_self] at h; simp at h
    have d : Disjoint V {B} := disjoint_singleton_right.mpr hBV
    have c : 1 ≤ cross V {B} := by
      unfold cross
      exact card_pos.mpr ⟨(A, B), mem_filter.mpr ⟨mem_product.mpr ⟨hA, mem_singleton_self B⟩, hAB⟩⟩
    have e := e2_union d
    have := ih (V ∪ {B}) (union_subset hV (singleton_subset_iff.mpr hB)) (hne.mono subset_union_left) (by
      have : U \ (V ∪ {B}) = (U \ V).erase B := by ext S; simp only [mem_sdiff, mem_union, mem_singleton, mem_erase]; tauto
      rw [this, card_erase_of_mem (mem_sdiff.mpr ⟨hB, hBV⟩), h]; rfl)
    rw [e, e2_single (h4 B hB)] at this
    omega

lemma conn_e2 {U : Finset (Finset V5)} (hU : Conn U) (h4 : ∀ S ∈ U, S.card = 4) (hne : U.Nonempty) :
    2 * U.card ≤ e2 U + 2 := by
  classical
  obtain ⟨S, hS⟩ := hne
  have := grow hU h4 _ {S} (singleton_subset_iff.mpr hS) (singleton_nonempty S) rfl
  rw [e2_single (h4 S hS), card_sdiff_of_subset (singleton_subset_iff.mpr hS), card_singleton] at this
  omega

/-- a connected set of `m` tetrahedra has at most `m + 3` corners -/
lemma conn_corners {U : Finset (Finset V5)} (hU : Conn U) (h4 : ∀ S ∈ U, S.card = 4) (hne : U.Nonempty) :
    (U.biUnion id).card ≤ U.card + 3 := by
  classical
  let P := U.powerset.filter fun V => V.Nonempty ∧ (V.biUnion id).card ≤ V.card + 3
  obtain ⟨S, hS⟩ := hne
  have hP : P.Nonempty := ⟨{S}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hS), singleton_nonempty S, by
    rw [singleton_biUnion, id, h4 S hS, card_singleton]⟩⟩
  obtain ⟨V, hV, hmax⟩ := exists_max_image P card hP
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hV
  have h1 := mem_powerset.mp h1
  have : V = U := by
    refine hU V h1 h2 fun A hA B hB hAB => ?_
    by_contra hBV
    have m : insert B V ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hB h1), insert_nonempty _ _, ?_⟩
      rw [biUnion_insert, card_insert_of_notMem hBV, id]
      have : B ∪ V.biUnion id = (B \ A) ∪ V.biUnion id := by
        ext x; simp only [mem_union, mem_sdiff, mem_biUnion, id]
        constructor
        · rintro (h | h)
          · by_cases hx : x ∈ A
            · exact Or.inr ⟨A, hA, hx⟩
            · exact Or.inl ⟨h, hx⟩
          · exact Or.inr h
        · rintro (h | h)
          exacts [Or.inl h.1, Or.inr h]
      rw [this]
      have c : (B \ A).card = 1 := by
        have := card_sdiff_add_card_inter B A
        rw [inter_comm, hAB, h4 B hB] at this; omega
      have := card_union_le (B \ A) (V.biUnion id)
      omega
    have := hmax _ m
    rw [card_insert_of_notMem hBV] at this; omega
  rw [← this]; exact h3

/-- the tree: a connected set `B` of tetrahedra with the least possible number of gluings, on every triangle at most two -/
structure Tree (B : Finset (Finset V5)) : Prop where
  c4 : ∀ S ∈ B, S.card = 4
  conn : Conn B
  e : e2 B + 2 = 2 * B.card
  two : ∀ τ : Finset V5, τ.card = 3 → ∀ S ∈ B, ∀ S' ∈ B, ∀ S'' ∈ B, τ ⊆ S → τ ⊆ S' → τ ⊆ S'' → S = S' ∨ S = S'' ∨ S' = S''

section
variable {B : Finset (Finset V5)} (hB : Tree B)
include hB

lemma Tree.sub {U : Finset (Finset V5)} (hU : U ⊆ B) (hne : U.Nonempty) : e2 U + 2 ≤ 2 * U.card := by
  classical
  have := grow hB.conn hB.c4 _ U hU hne rfl
  have e := hB.e
  have c := card_sdiff_add_card_eq_card hU
  omega

lemma Tree.conn_of {U : Finset (Finset V5)} (hU : U ⊆ B) (he : e2 U + 2 = 2 * U.card) : Conn U := by
  classical
  intro V hV hne hcl
  by_contra hVU
  have hne' : (U \ V).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    exact hVU (subset_antisymm hV (sdiff_eq_empty_iff_subset.mp h))
  have d : Disjoint V (U \ V) := disjoint_sdiff
  have e := e2_union d
  rw [union_sdiff_of_subset hV] at e
  have c0 : cross V (U \ V) = 0 := by
    unfold cross; rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨A, A'⟩ hp hA
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    obtain ⟨h3, h4⟩ := mem_sdiff.mp h2
    exact h4 (hcl A h1 A' h3 hA)
  have a := hB.sub (hV.trans hU) hne
  have b := hB.sub (sdiff_subset.trans hU) hne'
  have c := card_sdiff_add_card_eq_card hV
  omega

lemma Tree.cross_le {U V : Finset (Finset V5)} (hU : U ⊆ B) (hV : V ⊆ B) (d : Disjoint U V) (cU : Conn U) (cV : Conn V)
    (nU : U.Nonempty) (nV : V.Nonempty) : cross U V ≤ 1 := by
  have e := e2_union d
  have a := hB.sub (union_subset hU hV) (nU.mono subset_union_left)
  have b := conn_e2 cU (fun S hS => hB.c4 S (hU hS)) nU
  have c := conn_e2 cV (fun S hS => hB.c4 S (hV hS)) nV
  rw [card_union_of_disjoint d] at a
  omega

open Classical in
/-- Let the tetrahedra at each of three corners be connected.  If `U` and `V` are disjoint, connected, and both have
tetrahedra at all three corners, then the triangle of the three corners is glued on a tetrahedron of `U`. -/
lemma Tree.glued_on {τ : Finset V5} (h3 : τ.card = 3) (hc : ∀ c ∈ τ, Conn (B.filter fun S => c ∈ S))
    {U V : Finset (Finset V5)} (hU : U ⊆ B) (hV : V ⊆ B) (d : Disjoint U V) (cU : Conn U) (cV : Conn V)
    (tU : ∀ c ∈ τ, ∃ S ∈ U, c ∈ S) (tV : ∀ c ∈ τ, ∃ S ∈ V, c ∈ S) : ∃ S ∈ U, τ ⊆ S ∧ ∃ S' ∈ B, S' ∉ U ∧ τ ⊆ S' := by
  -- a largest connected set around `V` that avoids `U`
  let P := B.powerset.filter fun W => V ⊆ W ∧ Disjoint U W ∧ Conn W
  have hP : P.Nonempty := ⟨V, mem_filter.mpr ⟨mem_powerset.mpr hV, subset_rfl, d, cV⟩⟩
  obtain ⟨W, hW, hmax⟩ := exists_max_image P card hP
  obtain ⟨w1, w2, w3, w4⟩ := mem_filter.mp hW
  have w1 := mem_powerset.mp w1
  obtain ⟨c0, hc0⟩ := card_pos.mp (show 0 < τ.card by omega)
  obtain ⟨S0, hS0, _⟩ := tU c0 hc0
  obtain ⟨T0, hT0, _⟩ := tV c0 hc0
  have nW : W.Nonempty := ⟨T0, w2 hT0⟩
  have leave : ∀ A ∈ W, ∀ A' ∈ B, Adj A A' → A' ∉ W → A' ∈ U := by
    intro A hA A' hA' hAA hn
    by_contra hU'
    have m : insert A' W ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hA' w1), w2.trans (subset_insert _ _), ?_, ?_⟩
      · rw [disjoint_insert_right]; exact ⟨hU', w3⟩
      · intro Z hZ hne hcl
        have key : ∀ Q ∈ Z, Q ∈ W → W ⊆ Z := by
          intro Q hQ hQW
          have := w4 (Z ∩ W) inter_subset_right ⟨Q, mem_inter.mpr ⟨hQ, hQW⟩⟩ fun R hR R' hR' h =>
            mem_inter.mpr ⟨hcl R (mem_inter.mp hR).1 R' (mem_insert_of_mem hR') h, hR'⟩
          rw [← this]; exact inter_subset_left
        have WZ : W ⊆ Z := by
          obtain ⟨Q, hQ⟩ := hne
          rcases mem_insert.mp (hZ hQ) with e | hQW
          · have := hcl Q hQ A (mem_insert_of_mem hA) (by rw [e]; exact hAA.symm)
            exact key A this hA
          · exact key Q hQ hQW
        refine subset_antisymm hZ (insert_subset (hcl A (WZ hA) A' (mem_insert_self _ _) hAA) WZ)
    have := hmax _ m
    rw [card_insert_of_notMem hn] at this; omega
  -- for every corner an edge from `W` to `U`
  have ex : ∀ c ∈ τ, ∃ A ∈ U, ∃ A' ∈ W, Adj A A' ∧ c ∈ A ∧ c ∈ A' := by
    intro c hcτ
    obtain ⟨S, hS, hcS⟩ := tU c hcτ
    obtain ⟨T, hT, hcT⟩ := tV c hcτ
    by_contra! hh
    have := hc c hcτ (W.filter fun S => c ∈ S) (filter_subset_filter _ w1) ⟨T, mem_filter.mpr ⟨w2 hT, hcT⟩⟩ (by
      intro R hR R' hR' hRR
      obtain ⟨r1, r2⟩ := mem_filter.mp hR
      obtain ⟨r3, r4⟩ := mem_filter.mp hR'
      refine mem_filter.mpr ⟨?_, r4⟩
      by_contra hn
      exact hh R' (leave R r1 R' r3 hRR hn) R r1 (Adj.symm hRR) r4 r2)
    have hSW : S ∈ W.filter fun S => c ∈ S := by rw [this]; exact mem_filter.mpr ⟨hU hS, hcS⟩
    exact disjoint_left.mp w3 hS (mem_filter.mp hSW).1
  have cl := hB.cross_le hU w1 w3 cU w4 ⟨S0, hS0⟩ nW
  obtain ⟨A, hA, A', hA', hAA, _, _⟩ := ex c0 hc0
  have uniq : ∀ c ∈ τ, c ∈ A ∧ c ∈ A' := by
    intro c hcτ
    obtain ⟨R, hR, R', hR', hRR, r1, r2⟩ := ex c hcτ
    have := card_le_one.mp cl (A, A') (mem_filter.mpr ⟨mem_product.mpr ⟨hA, hA'⟩, hAA⟩) (R, R')
      (mem_filter.mpr ⟨mem_product.mpr ⟨hR, hR'⟩, hRR⟩)
    rw [Prod.mk.injEq] at this
    rw [this.1, this.2]; exact ⟨r1, r2⟩
  exact ⟨A, hA, fun c h => (uniq c h).1, A', w1 hA', fun h => disjoint_left.mp w3 h hA', fun c h => (uniq c h).2⟩

open Classical in
/-- **At most two disjoint connected parts have tetrahedra at the same three corners.** -/
lemma Tree.not_three {τ : Finset V5} (h3 : τ.card = 3) (hc : ∀ c ∈ τ, Conn (B.filter fun S => c ∈ S))
    {U V W : Finset (Finset V5)} (hU : U ⊆ B) (hV : V ⊆ B) (hW : W ⊆ B) (d1 : Disjoint U V) (d2 : Disjoint U W)
    (d3 : Disjoint V W) (cU : Conn U) (cV : Conn V) (cW : Conn W)
    (tU : ∀ c ∈ τ, ∃ S ∈ U, c ∈ S) (tV : ∀ c ∈ τ, ∃ S ∈ V, c ∈ S) (tW : ∀ c ∈ τ, ∃ S ∈ W, c ∈ S) : False := by
  obtain ⟨S1, h1, k1, _⟩ := hB.glued_on h3 hc hU hV d1 cU cV tU tV
  obtain ⟨S2, h2, k2, _⟩ := hB.glued_on h3 hc hV hU d1.symm cV cU tV tU
  obtain ⟨S3, h4, k3, _⟩ := hB.glued_on h3 hc hW hU d2.symm cW cU tW tU
  rcases hB.two τ h3 S1 (hU h1) S2 (hV h2) S3 (hW h4) k1 k2 k3 with e | e | e
  · exact disjoint_left.mp d1 h1 (e ▸ h2)
  · exact disjoint_left.mp d2 h1 (e ▸ h4)
  · exact disjoint_left.mp d3 h2 (e ▸ h4)

end

end Shapes.P707
