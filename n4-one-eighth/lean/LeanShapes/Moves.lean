import LeanShapes.Beta

/-!
# The moves of the grid theorem (P648, sections 1 to 3)
A FLAG is an ordered tetrahedron `f = (x0, x1; b0, b1)`, written as a function `Fin 4 → α`.
Move `H` replaces `x0` by the corner opposite to it across the triangle `x1 b0 b1`, move `U` does the same with `b0`.
-/
open Finset

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α}

/-- reorder a set written out by its members -/
macro "reord" : tactic => `(tactic| (ext w; simp only [mem_insert, mem_singleton]; tauto))

lemma facet_ne {a b c d : α} (h : ({a, b, c, d} : Finset α) ∈ K.facets) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h4 := K.card4 _ h
  have key : ∀ x y z : α, ({a, b, c, d} : Finset α) ≠ {x, y, z} := fun x y z e => by
    rw [e] at h4; have := card_le_three (a := x) (b := y) (c := z); omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact key a c d (by reord)
  · exact key a b d (by reord)
  · exact key a b c (by reord)
  · exact key a b d (by reord)
  · exact key a b c (by reord)
  · exact key a b c (by reord)

lemma facet_of_sub {u : Finset α} (hu : u ∈ K.facets) {x y z : α} (hc : ({x, y, z} : Finset α).card = 3)
    (hs : ({x, y, z} : Finset α) ⊆ u) : ∃ c, c ∉ ({x, y, z} : Finset α) ∧ u = {c, x, y, z} := by
  have : (u \ {x, y, z}).card = 1 := by rw [card_sdiff_of_subset hs, K.card4 u hu, hc]
  obtain ⟨c, h⟩ := card_eq_one.mp this
  have hcu : c ∈ u \ {x, y, z} := by rw [h]; simp
  refine ⟨c, (mem_sdiff.mp hcu).2, ?_⟩
  rw [← sdiff_union_of_subset hs, h]; rfl

/-- Across every triangle of a tetrahedron there is exactly one other corner. -/
lemma exists_opp {a x y z : α} (h : ({a, x, y, z} : Finset α) ∈ K.facets) :
    ∃ c, c ≠ a ∧ ({c, x, y, z} : Finset α) ∈ K.facets ∧ ∀ c', c' ≠ a → ({c', x, y, z} : Finset α) ∈ K.facets → c' = c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := facet_ne h
  have hs : ({x, y, z} : Finset α).card = 3 := card_eq_three.mpr ⟨_, _, _, h4, h5, h6, rfl⟩
  have h2' := K.two _ h {x, y, z} (subset_insert _ _) hs
  obtain ⟨p, q, hpq, hfil⟩ := card_eq_two.mp h2'
  have hm : ∀ u, (u ∈ K.facets ∧ ({x, y, z} : Finset α) ⊆ u) ↔ u = p ∨ u = q := fun u => by
    rw [← mem_filter, hfil]; simp
  -- the other tetrahedron
  obtain ⟨u, hu, hne, hall⟩ : ∃ u, (u ∈ K.facets ∧ ({x, y, z} : Finset α) ⊆ u) ∧ u ≠ {a, x, y, z} ∧
      ∀ w, (w ∈ K.facets ∧ ({x, y, z} : Finset α) ⊆ w) → w ≠ {a, x, y, z} → w = u := by
    rcases (hm _).mp ⟨h, subset_insert _ _⟩ with e | e
    · exact ⟨q, (hm q).mpr (Or.inr rfl), fun k => hpq (e.symm.trans k.symm), fun w hw hwn =>
        ((hm w).mp hw).resolve_left fun k => hwn (k.trans e.symm)⟩
    · exact ⟨p, (hm p).mpr (Or.inl rfl), fun k => hpq (k.trans e), fun w hw hwn =>
        ((hm w).mp hw).resolve_right fun k => hwn (k.trans e.symm)⟩
  obtain ⟨c, hc, rfl⟩ := facet_of_sub hu.1 hs hu.2
  refine ⟨c, fun e => hne (by rw [e]), hu.1, fun c' hc' hf => ?_⟩
  have := hall _ ⟨hf, subset_insert _ _⟩ (fun e => by
    have h7 : c' ∈ ({a, x, y, z} : Finset α) := e ▸ mem_insert_self _ _
    obtain ⟨k1, k2, k3, _⟩ := facet_ne hf
    simp only [mem_insert, mem_singleton] at h7
    tauto)
  have h7 : c' ∈ ({c, x, y, z} : Finset α) := this ▸ mem_insert_self _ _
  obtain ⟨k1, k2, k3, _⟩ := facet_ne hf
  simp only [mem_insert, mem_singleton] at h7
  tauto

open Classical in
/-- the corner opposite to `a` across the triangle `x y z` -/
noncomputable def opp (K : Surface α) (a x y z : α) : α :=
  if h : ({a, x, y, z} : Finset α) ∈ K.facets then (exists_opp h).choose else a

section
variable {a x y z : α} (h : ({a, x, y, z} : Finset α) ∈ K.facets)
include h
lemma opp_ne : K.opp a x y z ≠ a := by rw [opp, dif_pos h]; exact (exists_opp h).choose_spec.1
lemma opp_facet : ({K.opp a x y z, x, y, z} : Finset α) ∈ K.facets := by
  rw [opp, dif_pos h]; exact (exists_opp h).choose_spec.2.1
lemma opp_unique {c : α} (hc : c ≠ a) (hf : ({c, x, y, z} : Finset α) ∈ K.facets) : c = K.opp a x y z := by
  rw [opp, dif_pos h]; exact (exists_opp h).choose_spec.2.2 c hc hf
lemma opp_opp : K.opp (K.opp a x y z) x y z = a := (opp_unique (opp_facet h) (opp_ne h).symm h).symm
end

/-- `f` is a flag: its four entries are the corners of a tetrahedron -/
def IsFlag (K : Surface α) (f : Fin 4 → α) : Prop := ({f 0, f 1, f 2, f 3} : Finset α) ∈ K.facets

/-- the four cross edges have degree 4 -/
def Good (K : Surface α) (f : Fin 4 → α) : Prop :=
  K.deg {f 0, f 2} = 4 ∧ K.deg {f 0, f 3} = 4 ∧ K.deg {f 1, f 2} = 4 ∧ K.deg {f 1, f 3} = 4

noncomputable def H (K : Surface α) (f : Fin 4 → α) : Fin 4 → α := ![f 1, K.opp (f 0) (f 1) (f 2) (f 3), f 2, f 3]
noncomputable def U (K : Surface α) (f : Fin 4 → α) : Fin 4 → α := ![f 0, f 1, f 3, K.opp (f 2) (f 0) (f 1) (f 3)]
noncomputable def H' (K : Surface α) (f : Fin 4 → α) : Fin 4 → α := ![K.opp (f 1) (f 0) (f 2) (f 3), f 0, f 2, f 3]
noncomputable def U' (K : Surface α) (f : Fin 4 → α) : Fin 4 → α := ![f 0, f 1, K.opp (f 3) (f 0) (f 1) (f 2), f 2]

@[simp] lemma H_0 (f : Fin 4 → α) : K.H f 0 = f 1 := rfl
@[simp] lemma H_1 (f : Fin 4 → α) : K.H f 1 = K.opp (f 0) (f 1) (f 2) (f 3) := rfl
@[simp] lemma H_2 (f : Fin 4 → α) : K.H f 2 = f 2 := rfl
@[simp] lemma H_3 (f : Fin 4 → α) : K.H f 3 = f 3 := rfl
@[simp] lemma U_0 (f : Fin 4 → α) : K.U f 0 = f 0 := rfl
@[simp] lemma U_1 (f : Fin 4 → α) : K.U f 1 = f 1 := rfl
@[simp] lemma U_2 (f : Fin 4 → α) : K.U f 2 = f 3 := rfl
@[simp] lemma U_3 (f : Fin 4 → α) : K.U f 3 = K.opp (f 2) (f 0) (f 1) (f 3) := rfl

lemma flag_ext {f g : Fin 4 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i <;> assumption

section
variable {f : Fin 4 → α} (h : K.IsFlag f)
include h

lemma flagU : ({f 2, f 0, f 1, f 3} : Finset α) ∈ K.facets := by
  have : ({f 2, f 0, f 1, f 3} : Finset α) = {f 0, f 1, f 2, f 3} := by reord
  rw [this]; exact h

lemma IsFlag.H : K.IsFlag (K.H f) := by
  have := opp_facet h
  unfold IsFlag; simp only [H_0, H_1, H_2, H_3]
  convert this using 1; reord

lemma IsFlag.U : K.IsFlag (K.U f) := by
  have := opp_facet (flagU h)
  unfold IsFlag; simp only [U_0, U_1, U_2, U_3]
  convert this using 1; reord

lemma H'_H : K.H' (K.H f) = f := flag_ext (opp_opp h) rfl rfl rfl
lemma U'_U : K.U' (K.U f) = f := flag_ext rfl rfl (opp_opp (flagU h)) rfl

end

lemma H_inj {f g : Fin 4 → α} (hf : K.IsFlag f) (hg : K.IsFlag g) (e : K.H f = K.H g) : f = g := by
  rw [← H'_H hf, e, H'_H hg]
lemma U_inj {f g : Fin 4 → α} (hf : K.IsFlag f) (hg : K.IsFlag g) (e : K.U f = K.U g) : f = g := by
  rw [← U'_U hf, e, U'_U hg]

/-- Three different tetrahedra on one triangle are impossible. -/
lemma no_three {x y z a b c : α} (ha : ({a, x, y, z} : Finset α) ∈ K.facets)
    (hb : ({b, x, y, z} : Finset α) ∈ K.facets) (hc : ({c, x, y, z} : Finset α) ∈ K.facets)
    (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  rw [opp_unique ha h1.symm hb, opp_unique ha h2.symm hc]

set_option maxHeartbeats 4000000 in
/-- **The square closes**: if the edge `x1 b1` lies in exactly four tetrahedra, the two moves commute. -/
lemma commute {f : Fin 4 → α} (h : K.IsFlag f) (h4 : K.deg {f 1, f 3} = 4) : K.U (K.H f) = K.H (K.U f) := by
  have hH := h.H
  have hU := h.U
  have hUH := hH.U
  have hHU := hU.H
  -- names
  have e1 := opp_ne h
  have e2 := opp_ne (flagU h)
  have e3 := opp_ne (flagU hH)
  have e4 := opp_ne hU
  simp only [H_0, H_1, H_2, H_3] at e3
  simp only [U_0, U_1, U_2, U_3] at e4
  unfold IsFlag at h hH hU hUH hHU
  simp only [H_0, H_1, H_2, H_3, U_0, U_1, U_2, U_3] at hH hU hUH hHU
  have goal' : K.opp (f 0) (f 1) (f 2) (f 3) = K.opp (f 0) (f 1) (f 3) (K.opp (f 2) (f 0) (f 1) (f 3)) ∧
      K.opp (f 2) (f 1) (K.opp (f 0) (f 1) (f 2) (f 3)) (f 3) = K.opp (f 2) (f 0) (f 1) (f 3) → 
      K.U (K.H f) = K.H (K.U f) := by
    rintro ⟨g1, g2⟩
    exact flag_ext rfl g1 rfl g2
  apply goal'
  generalize K.opp (f 0) (f 1) (f 3) (K.opp (f 2) (f 0) (f 1) (f 3)) = y' at *
  generalize K.opp (f 2) (f 1) (K.opp (f 0) (f 1) (f 2) (f 3)) (f 3) = y at *
  generalize K.opp (f 0) (f 1) (f 2) (f 3) = x2 at *
  generalize K.opp (f 2) (f 0) (f 1) (f 3) = b2 at *
  generalize f 0 = x0 at *
  generalize f 1 = x1 at *
  generalize f 2 = b0 at *
  generalize f 3 = b1 at *
  clear goal'
  -- the tetrahedra at the edge `x1 b1`, by their other two corners
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := facet_ne h
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := facet_ne hH
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := facet_ne hU
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := facet_ne hUH
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := facet_ne hHU
  have sub : ∀ {u v : α}, ({x1, b1} : Finset α) ⊆ {u, v, x1, b1} := by intro u v w; simp; tauto
  have T1 : ({x0, b0, x1, b1} : Finset α) ∈ K.facets.filter fun t => {x1, b1} ⊆ t :=
    mem_filter.mpr ⟨by convert h using 1; reord, sub⟩
  have T2 : ({x2, b0, x1, b1} : Finset α) ∈ K.facets.filter fun t => {x1, b1} ⊆ t :=
    mem_filter.mpr ⟨by convert hH using 1; reord, sub⟩
  have T3 : ({x0, b2, x1, b1} : Finset α) ∈ K.facets.filter fun t => {x1, b1} ⊆ t :=
    mem_filter.mpr ⟨by convert hU using 1; reord, sub⟩
  have T4 : ({x2, y, x1, b1} : Finset α) ∈ K.facets.filter fun t => {x1, b1} ⊆ t :=
    mem_filter.mpr ⟨by convert hUH using 1; reord, sub⟩
  have T5 : ({y', b2, x1, b1} : Finset α) ∈ K.facets.filter fun t => {x1, b1} ⊆ t :=
    mem_filter.mpr ⟨by convert hHU using 1; reord, sub⟩
  -- two tetrahedra `{u,v,x1,b1}`, `{u',v',x1,b1}` are equal only if `u` is `u'` or `v'`
  have dist : ∀ {u v u' v' : α}, u ≠ x1 → u ≠ b1 → ({u, v, x1, b1} : Finset α) = {u', v', x1, b1} → u = u' ∨ u = v' := by
    intro u v u' v' h1 h2 e
    have : u ∈ ({u', v', x1, b1} : Finset α) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    tauto
  have dist' : ∀ {u v u' v' : α}, v ≠ x1 → v ≠ b1 → ({u, v, x1, b1} : Finset α) = {u', v', x1, b1} → v = u' ∨ v = v' := by
    intro u v u' v' h1 h2 e
    have : v ∈ ({u', v', x1, b1} : Finset α) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    tauto
  have five : ∀ A B C D E : Finset α, A ∈ K.facets.filter (fun t => {x1, b1} ⊆ t) →
      B ∈ K.facets.filter (fun t => {x1, b1} ⊆ t) → C ∈ K.facets.filter (fun t => {x1, b1} ⊆ t) →
      D ∈ K.facets.filter (fun t => {x1, b1} ⊆ t) → E ∈ K.facets.filter (fun t => {x1, b1} ⊆ t) →
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → A ≠ E → B ≠ E → C ≠ E → D ≠ E → False := by
    intro A B C D E a b c d e n1 n2 n3 n4 n5 n6 n7 n8 n9 n10
    have hsub : ({A, B, C, D, E} : Finset (Finset α)) ⊆ K.facets.filter fun t => {x1, b1} ⊆ t := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [n1, n2, n3, n7]), card_insert_of_notMem (by simp [n4, n5, n8]),
      card_insert_of_notMem (by simp [n6, n9]), card_pair n10] at this
    change _ ≤ K.deg {x1, b1} at this
    omega
  have T12 : ({x0, b0, x1, b1} : Finset α) ≠ {x2, b0, x1, b1} := fun e => by
    rcases dist p1 p3 e with h | h; exacts [e1 h.symm, p2 h]
  have T13 : ({x0, b0, x1, b1} : Finset α) ≠ {x0, b2, x1, b1} := fun e => by
    rcases dist' p4.symm p6 e with h | h; exacts [p2 h.symm, e2 h.symm]
  have T23 : ({x2, b0, x1, b1} : Finset α) ≠ {x0, b2, x1, b1} := fun e => by
    rcases dist' p4.symm p6 e with h | h; exacts [p2 h.symm, e2 h.symm]
  -- `x2 = b2` is impossible: the link would contain a triangle and a fourth edge, hence a fifth
  have hne : x2 ≠ b2 := by
    rintro rfl
    obtain ⟨E, hE, hE1, hE2, hE3⟩ : ∃ E, E ∈ (K.facets.filter fun t => ({x1, b1} : Finset α) ⊆ t) ∧ E ≠ {x0, b0, x1, b1} ∧
        E ≠ {x2, b0, x1, b1} ∧ E ≠ {x0, x2, x1, b1} := by
      by_contra! hh
      have : (K.facets.filter fun t => {x1, b1} ⊆ t) ⊆ {{x0, b0, x1, b1}, {x2, b0, x1, b1}, {x0, x2, x1, b1}} := by
        intro w hw
        simp only [mem_insert, mem_singleton]
        by_cases c1 : w = {x0, b0, x1, b1}
        · exact Or.inl c1
        by_cases c2 : w = {x2, b0, x1, b1}
        · exact Or.inr (Or.inl c2)
        exact Or.inr (Or.inr (hh w hw c1 c2))
      have := (card_le_card this).trans card_le_three
      change K.deg {x1, b1} ≤ 3 at this
      omega
    obtain ⟨hEf, hEs⟩ := mem_filter.mp hE
    obtain ⟨a, b, u, v, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := exists_corners (K.card4 E hEf) hEs (card_pair p5)
    have hab : ({a, b, u, v} : Finset α) = {u, v, x1, b1} := by
      have h1 : ({a, b, u, v} : Finset α) = {a, b} ∪ {u, v} := by ext w; simp only [mem_union, mem_insert, mem_singleton]; tauto
      rw [h1, ← c7]; ext w; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [hab] at hE hEf hE1 hE2 hE3
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := facet_ne hEf
    -- `u` is a new corner
    have f1 : ∀ {p q : α}, ({p, q, x1, b1} : Finset α) ∈ K.facets.filter (fun t => {x1, b1} ⊆ t) →
        ({q, p, x1, b1} : Finset α) ∈ K.facets := fun {p q} hh => by
      convert (mem_filter.mp hh).1 using 1; reord
    have hv := f1 hE
    have u0 : u ≠ x0 := by
      rintro rfl
      have := no_three (f1 T1) (f1 T3) hv q4.symm (fun e => hE1 (by rw [e]))
      exact hE3 (by rw [this])
    have u1 : u ≠ b0 := by
      rintro rfl
      have := no_three (mem_filter.mp T1).1 (mem_filter.mp T2).1 hv e1.symm (fun e => hE1 (by rw [e]; reord))
      exact hE2 (by rw [this]; reord)
    have u2 : u ≠ x2 := by
      rintro rfl
      have := no_three (f1 T2) (mem_filter.mp T3).1 hv p2.symm (fun e => hE2 (by rw [e]))
      exact hE3 (by rw [this]; reord)
    have hv' := opp_facet hv
    have hvne := opp_ne hv
    set v' := K.opp v u x1 b1
    have T7 : ({u, v', x1, b1} : Finset α) ∈ K.facets.filter fun t => {x1, b1} ⊆ t :=
      mem_filter.mpr ⟨by convert hv' using 1; reord, sub⟩
    refine five _ _ _ _ _ T1 T2 T3 hE T7 T12 T13 hE1.symm T23 hE2.symm hE3.symm ?_ ?_ ?_ ?_
    · intro e; rcases dist d2 d3 e.symm with h | h; exacts [u0 h, u1 h]
    · intro e; rcases dist d2 d3 e.symm with h | h; exacts [u2 h, u1 h]
    · intro e; rcases dist d2 d3 e.symm with h | h; exacts [u0 h, u2 h]
    · intro e
      rcases dist' d4 d5 e with h | h
      exacts [d1 h.symm, hvne h.symm]
  have T45 : ({x2, y, x1, b1} : Finset α) = {y', b2, x1, b1} := by
    by_contra hne45
    refine five _ _ _ _ _ T1 T2 T3 T4 T5 T12 T13 ?_ T23 ?_ ?_ ?_ ?_ ?_ hne45
    · intro e; rcases dist q1.symm q5 e.symm with h | h; exacts [e1 h, q4 h]
    · intro e; rcases dist' s3.symm s6.symm e.symm with h | h; exacts [s5 h.symm, e3 h]
    · intro e; rcases dist q1.symm q5 e.symm with h | h; exacts [e1 h, hne h]
    · intro e; rcases dist' r5.symm r6.symm e.symm with h | h; exacts [r3 h.symm, e2 h]
    · intro e; rcases dist' r5.symm r6.symm e.symm with h | h; exacts [hne h.symm, e2 h]
    · intro e; rcases dist t1.symm t4 e.symm with h | h; exacts [e4 h, t5 h]
  constructor
  · exact (dist q1.symm q5 T45).resolve_right hne
  · have := (dist' r5.symm r6.symm T45.symm)
    exact (this.resolve_left hne.symm).symm

end Surface
end Shapes
