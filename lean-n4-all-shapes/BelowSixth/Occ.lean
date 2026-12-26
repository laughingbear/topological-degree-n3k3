import BelowSixth.Sign5
import BelowSixth.BallTree2

/-!
# P707, section 6 (P): an occurrence of a pattern in a real shape
`Obj`: a pattern as in the list of section 9 (all tetrahedra of the part, the listed triangles with kinds, surface
triangles, ring sides), in general also with known signs of sides (for the table of one tetrahedron).
`Occ`: the pattern occurs at the edge `pq` with the corners `φ 0, φ 1, ...`, read in the sense `ω`.
`occ_false`: an occurrence of a pattern with a certificate is a bad part.
Of the circular order only this is used: inside each tetrahedron the four corners are in order.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q : V5} {ω : ℝ} {φ : ℕ → V5}

structure Obj where
  n : ℕ
  tets : List (List ℕ)
  /-- triangles of the fans (`true`: fan at `(p,q)`), with the signs of the five faces (opposite `p`, `q`, corners) -/
  tris : List (Bool × List ℕ × Option (List Bool))
  /-- `true`: `p` + triangle is a surface tetrahedron, `false`: `q` + triangle -/
  surf : List (Bool × List ℕ)
  ring : List (ℕ × ℕ)
  /-- known signs (minus determinant) of `p q c c'` -/
  sides : List (ℕ × ℕ × Bool)

def sh (l : List ℕ) : List ℕ := l.map fun i => i + 2
def trip : List ℕ → List (List ℕ)
  | [a, b, c, d] => [[b, c, d], [a, c, d], [a, b, d], [a, b, c]]
  | _ => []

/-- the data for the sign model -/
def mkCtx (o : Obj) : Ctx where
  n := o.n
  facts := (o.ring.map fun e => ([0, 1, e.1 + 2, e.2 + 2], [])) ++ (o.tris.map fun t => (cond t.1 1 0 :: sh t.2.1, [cond t.1 0 1])) ++
    (o.surf.map fun t => (cond t.1 0 1 :: sh t.2, [])) ++ (o.tets.map fun t => (sh t, [0, 1]))
  free := (o.ring.filter fun e => o.tris.any fun t => isIn t.2.1 e.1 && isIn t.2.1 e.2).map fun e => [0, 1, e.1 + 2, e.2 + 2]
  kinds := o.tris.filterMap fun t => t.2.2.map fun l => (0 :: 1 :: sh t.2.1, l)
  sgs := (o.tets.flatMap fun t => (trip t).map fun x => (0 :: 1 :: sh x, true)) ++ o.sides.map fun e => ([0, 1, e.1 + 2, e.2.1 + 2], e.2.2)

/-- the list is written correctly -/
def okObj (o : Obj) : Bool :=
  (o.tets.all fun t => inc o.n t && Nat.beq t.length 4) && (o.tris.all fun t => inc o.n t.2.1 && Nat.beq t.2.1.length 3 && o.tets.any fun T => t.2.1.all (isIn T)) &&
  (o.surf.all fun t => inc o.n t.2 && Nat.beq t.2.length 3) && (o.ring.all fun e => Nat.blt e.1 e.2 && Nat.blt e.2 o.n) &&
  (o.sides.all fun e => Nat.blt e.1 e.2.1 && Nat.blt e.2.1 o.n) && (List.range o.n).all (fun i => o.tets.any fun t => isIn t i) &&
  Nat.blt 0 o.tets.length && Nat.ble o.tets.length 7

/-- names of the sign model: `0 = p`, `1 = q`, `i + 2 = φ i` -/
def nam (p q : V5) (φ : ℕ → V5) : ℕ → V5
  | 0 => p
  | 1 => q
  | i + 2 => φ i

structure Occ (ω : ℝ) (X : Finset V5) (C : V5 → V4) (p q : V5) (φ : ℕ → V5) (o : Obj) : Prop where
  mem : ∀ i < o.n, φ i ∈ X ∧ φ i ≠ p ∧ φ i ≠ q
  inj : ∀ i < o.n, ∀ j < o.n, φ i = φ j → i = j
  tets : ∀ t ∈ o.tets, im φ t ∈ ball X p q
  pos : ∀ t ∈ o.tets, ∀ a b c, [a, b, c] ∈ trip t → 0 < ω * d5 p q (φ a) (φ b) (φ c)
  tris : ∀ t ∈ o.tris, (t.1 = true → insert q (im φ t.2.1) ∈ fan X p q) ∧ (t.1 = false → insert p (im φ t.2.1) ∈ fan X q p)
  kinds : ∀ t ∈ o.tris, ∀ l, t.2.2 = some l → ∀ i < 5, Pos C (im (nam p q φ) (dropAt (0 :: 1 :: sh t.2.1) i)) (nam p q φ (nt (0 :: 1 :: sh t.2.1) i)) ↔ nb l i = true
  surf : ∀ t ∈ o.surf, IsFacet X (insert (cond t.1 p q) (im φ t.2))
  ring : ∀ e ∈ o.ring, IsFacet X {p, q, φ e.1, φ e.2}
  sides : ∀ e ∈ o.sides, Sgn (vl ω C (nam p q φ) [0, 1, e.1 + 2, e.2.1 + 2]) e.2.2

lemma im_sh (l : List ℕ) : im (nam p q φ) (sh l) = im φ l := by
  unfold im sh; rw [List.map_map]; rfl
lemma im_cons {P : ℕ → V5} (a : ℕ) (l : List ℕ) : im P (a :: l) = insert (P a) (im P l) := by
  unfold im; rw [List.map_cons, List.toFinset_cons]
lemma im_nil {P : ℕ → V5} : im P [] = ∅ := rfl

lemma sh_inc {n : ℕ} {l : List ℕ} (h : inc n l = true) : (sh l).Pairwise (· < ·) ∧ (∀ i ∈ sh l, i < n + 2) ∧ (∀ i ∈ sh l, 2 ≤ i) := by
  obtain ⟨h1, h2⟩ := inc_spec h
  unfold sh
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [List.pairwise_map]; exact h1.imp fun h => by omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; have := h2 j hj; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; omega

lemma beyond_empty (hX : Config X) {T : Finset V5} (h : IsFacet X T) (hT : T ⊆ X) (h4 : T.card = 4) : Beyond X T ∅ := by
  obtain ⟨f, f0, fp⟩ := hX.sub_facet h (subset_refl T)
  exact ⟨hT, h4, by simp, f, f0, by simp, fun x hx hxT _ => fp x hx hxT⟩

lemma cons_tet {N : ℕ} {a : ℕ} {l : List ℕ} (ha : a < 2) (hN : 2 ≤ N) (h1 : l.Pairwise (· < ·)) (h2 : ∀ i ∈ l, i < N) (h3 : ∀ i ∈ l, 2 ≤ i) (h4 : l.length = 3) :
    (a :: l).Pairwise (· < ·) ∧ Tet N (a :: l) := by
  have k : (a :: l).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨fun x hx => by have := h3 x hx; omega, h1⟩
  refine ⟨k, k.imp fun h => ne_of_lt h, fun i hi => ?_, by simp [h4]⟩
  rcases List.mem_cons.mp hi with rfl | hi
  · omega
  · exact h2 i hi

section
variable (hX : Config X) {o : Obj} (ho : okObj o = true) (O : Occ ω X C p q φ o) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
include hX ho O hp hq hpq

lemma occ_fr : Fr X (nam p q φ) (o.n + 2) := by
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩
  · match i with
    | 0 => exact hp
    | 1 => exact hq
    | i + 2 => exact (O.mem i (by omega)).1
  · match i, j with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 0, 1 => exact absurd e hpq
    | 1, 0 => exact absurd e hpq.symm
    | 0, j + 2 => exact absurd e.symm (O.mem j (by omega)).2.1
    | 1, j + 2 => exact absurd e.symm (O.mem j (by omega)).2.2
    | i + 2, 0 => exact absurd e (O.mem i (by omega)).2.1
    | i + 2, 1 => exact absurd e (O.mem i (by omega)).2.2
    | i + 2, j + 2 => rw [O.inj i (by omega) j (by omega) e]

/-- **an occurrence gives the data of the sign model** -/
theorem occ_real (hR : RightAll X C (nam p q φ) o.n (mkCtx o).free) : Real ω X C (nam p q φ) (mkCtx o) := by
  have F := occ_fr hX ho O hp hq hpq
  have hR' := hR
  simp only [okObj, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩ := ho
  have fac0 : ∀ {T : List ℕ}, T.Pairwise (· < ·) → Tet (o.n + 2) T → IsFacet X (im (nam p q φ) T) → FactOk X (nam p q φ) (o.n + 2) (T, []) := by
    intro T s t hf
    refine ⟨s, t, by simp, ?_⟩
    rw [im_nil]; exact beyond_empty hX hf (im_sub F t.lt) (by rw [im_card F t.lt t.nd, t.len])
  have hn : (mkCtx o).n = o.n := rfl
  refine ⟨F, fun f hf => ?_, fun k hk => ?_, hR', fun k hk => ?_⟩
  · simp only [mkCtx, List.mem_append, List.mem_map] at hf
    rcases hf with ((⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · obtain ⟨e1, e2⟩ := h4 e he
      refine fac0 (by simp; omega) ⟨by simp; omega, by simp; omega, rfl⟩ ?_
      have := O.ring e he
      simpa [im, nam] using this
    · obtain ⟨⟨t1, t2⟩, _⟩ := h2 t ht
      obtain ⟨s1, s2, s3⟩ := sh_inc t1
      have hl : (sh t.2.1).length = 3 := by unfold sh; rw [List.length_map]; exact Nat.eq_of_beq_eq_true t2
      obtain ⟨u1, u2⟩ := O.tris t ht
      cases e : t.1 with
      | true =>
        obtain ⟨c1, c2⟩ := cons_tet (N := o.n + 2) (a := 1) (by omega) (by omega) s1 s2 s3 hl
        refine ⟨c1, c2, by simp, ?_⟩
        have := mem_hole.mp (mem_fan.mp (u1 e)).1
        simpa [cond, im_cons, im_sh, im_nil, nam] using this
      | false =>
        obtain ⟨c1, c2⟩ := cons_tet (N := o.n + 2) (a := 0) (by omega) (by omega) s1 s2 s3 hl
        refine ⟨c1, c2, by simp, ?_⟩
        have := mem_hole.mp (mem_fan.mp (u2 e)).1
        simpa [cond, im_cons, im_sh, im_nil, nam] using this
    · obtain ⟨t1, t2⟩ := h3 t ht
      obtain ⟨s1, s2, s3⟩ := sh_inc t1
      have hl : (sh t.2).length = 3 := by unfold sh; rw [List.length_map]; exact Nat.eq_of_beq_eq_true t2
      have u := O.surf t ht
      cases e : t.1 with
      | true =>
        obtain ⟨c1, c2⟩ := cons_tet (N := o.n + 2) (a := 0) (by omega) (by omega) s1 s2 s3 hl
        refine fac0 c1 c2 ?_
        rw [e] at u; rw [im_cons, im_sh]; exact u
      | false =>
        obtain ⟨c1, c2⟩ := cons_tet (N := o.n + 2) (a := 1) (by omega) (by omega) s1 s2 s3 hl
        refine fac0 c1 c2 ?_
        rw [e] at u; rw [im_cons, im_sh]; exact u
    · obtain ⟨t1, t2⟩ := h1 t ht
      obtain ⟨s1, s2, s3⟩ := sh_inc t1
      refine ⟨s1, ⟨s1.imp fun h => ne_of_lt h, s2, by unfold sh; rw [List.length_map]; exact Nat.eq_of_beq_eq_true t2⟩, by simp, ?_⟩
      have := mem_ball.mp (O.tets t ht)
      simpa [im_cons, im_sh, im_nil, nam] using this
  · simp only [mkCtx, List.mem_append, List.mem_map, List.mem_flatMap] at hk
    rcases hk with ⟨t, ht, x, hx, rfl⟩ | ⟨e, he, rfl⟩
    · obtain ⟨t1, t2⟩ := h1 t ht
      obtain ⟨i1, i2⟩ := inc_spec t1
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, t = [a, b, c, d] := by
        match t, Nat.eq_of_beq_eq_true t2 with
        | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      have ia := i2 a (by simp); have ib := i2 b (by simp); have ic := i2 c (by simp); have id := i2 d (by simp)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at i1
      obtain ⟨⟨q1, q2, q3⟩, ⟨q4, q5⟩, q6, _⟩ := i1
      have ps := O.pos _ ht
      simp only [trip, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
      · refine ⟨by simp [sh]; omega, by simp [sh]; omega, Or.inr rfl, ?_⟩
        rw [sgn_true]
        exact ps _ _ _ (by simp [trip])
    · obtain ⟨e1, e2⟩ := h5 e he
      exact ⟨by simp; omega, by simp; omega, Or.inl rfl, O.sides e he⟩
  · simp only [mkCtx, List.mem_filterMap, Option.map_eq_some_iff] at hk
    obtain ⟨t, ht, l, hl, rfl⟩ := hk
    obtain ⟨⟨t1, t2⟩, _⟩ := h2 t ht
    obtain ⟨s1, s2, s3⟩ := sh_inc t1
    refine ⟨⟨?_, ?_, ?_⟩, O.kinds t ht l hl⟩
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun x hx => ?_, s1⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := s3 x hx; omega
      · have := s3 x hx; omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.succ_pos _
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.succ_lt_succ (Nat.succ_pos _)
      · exact s2 i hi
    · have := Nat.eq_of_beq_eq_true t2
      simp only [List.length_cons, sh, List.length_map, this]

open Classical in
/-- the tetrahedra of the occurrence -/
lemma occ_right (hc : Conn (o.tets.toFinset.image fun t => im φ t)) (hb : ¬ BadPart X C p q (o.tets.toFinset.image fun t => im φ t)) :
    RightAll X C (nam p q φ) o.n (mkCtx o).free := by
  have F := occ_fr hX ho O hp hq hpq
  simp only [okObj, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, _⟩, h6⟩, h7⟩, h8⟩ := ho
  set A := o.tets.toFinset.image fun t => im φ t with hA
  have mA : ∀ t ∈ o.tets, im φ t ∈ A := fun t ht => mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩
  have cor : ∀ i < o.n, φ i ∈ A.biUnion id := fun i hi => by
    obtain ⟨t, ht, e⟩ := List.any_eq_true.mp (h6 i (List.mem_range.mpr hi))
    exact mem_biUnion.mpr ⟨_, mA t ht, mem_im.mpr ⟨i, isIn_iff.mp e, rfl⟩⟩
  intro T ts t B hB hbe hend hfree
  by_contra hr
  apply hb
  obtain ⟨t0, ht0⟩ := List.exists_mem_of_length_pos h7
  refine ⟨fun S hS => ?_, ⟨_, mA t0 ht0⟩, hc, ?_, _, B, ⟨hbe, ?_, ?_, ?_⟩, hr⟩
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hS; exact O.tets t (List.mem_toFinset.mp ht)
  · exact (card_image_le.trans (List.toFinset_card_le _)).trans (Nat.ble_eq.mp h8)
  · have all : im (nam p q φ) (List.range (o.n + 2)) ⊆ insert p (insert q (A.biUnion id)) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_im.mp hx
      match i with
      | 0 => exact mem_insert_self _ _
      | 1 => exact mem_insert_of_mem (mem_insert_self _ _)
      | i + 2 => exact mem_insert_of_mem (mem_insert_of_mem (cor i (by have := List.mem_range.mp hi; omega)))
    refine union_subset (fun x hx => all ?_) (hB.trans all)
    obtain ⟨i, hi, rfl⟩ := mem_im.mp hx
    exact mem_im.mpr ⟨i, List.mem_range.mpr (t.lt i hi), rfl⟩
  · rcases hend with h | h | h | h
    · exact Or.inl (mem_union_left _ (mem_im.mpr ⟨0, h, rfl⟩))
    · exact Or.inr (mem_union_left _ (mem_im.mpr ⟨1, h, rfl⟩))
    · exact Or.inl (mem_union_right _ h)
    · exact Or.inr (mem_union_right _ h)
  · intro hB0 hpT hqT
    have h0 : 0 ∈ T := (im_mem F t.lt (by omega)).mp hpT
    have h1' : 1 ∈ T := (im_mem F t.lt (by omega)).mp hqT
    have := hfree hB0 h0 h1'
    simp only [mkCtx, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true, isIn_iff] at this
    obtain ⟨e, ⟨he, tr, htr, i1, i2⟩, rfl⟩ := this
    have hsub : ((im (nam p q φ) [0, 1, e.1 + 2, e.2 + 2]).erase p).erase q ⊆ im φ tr.2.1 := by
      intro x hx
      obtain ⟨x1, x2⟩ := mem_erase.mp hx
      obtain ⟨x3, x4⟩ := mem_erase.mp x2
      obtain ⟨i, hi, rfl⟩ := mem_im.mp x4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact absurd rfl x3
      · exact absurd rfl x1
      · exact mem_im.mpr ⟨_, i1, rfl⟩
      · exact mem_im.mpr ⟨_, i2, rfl⟩
    obtain ⟨⟨r1, r2⟩, r3⟩ := h2 tr htr
    obtain ⟨T, hT, r4⟩ := List.any_eq_true.mp r3
    have r4 := List.all_eq_true.mp r4
    obtain ⟨j1, j2⟩ := inc_spec r1
    have c3 : (im φ tr.2.1).card = 3 := by
      unfold im
      rw [List.toFinset_card_of_nodup, List.length_map]
      · exact Nat.eq_of_beq_eq_true r2
      · exact (List.nodup_map_iff_inj_on (j1.imp fun h => ne_of_lt h)).mpr fun x hx y hy e => O.inj x (j2 x hx) y (j2 y hy) e
    have sT : im φ tr.2.1 ⊆ im φ T := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_im.mp hx
      exact mem_im.mpr ⟨i, isIn_iff.mp (r4 i hi), rfl⟩
    obtain ⟨a, a1, a2, a3⟩ := ex_cap c3 ((mem_ball_iff hX).mp (O.tets T hT)).2.1 sT
    refine ⟨_, mA T hT, a, a2, ?_, ?_⟩
    · rw [← a3, erase_insert a1]; exact hsub
    · rw [← a3, erase_insert a1]
      obtain ⟨u1, u2⟩ := O.tris tr htr
      cases e : tr.1 with
      | true => exact Or.inl (u1 e)
      | false => exact Or.inr (u2 e)

/-- **An occurrence of a pattern with a certificate is a bad part**, or one of the extra clauses is false. -/
theorem occ_false (hw : ω * ω = 1) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {k : Cert} {ex : List (List Lit)} {xs : List (List ℕ × ℕ)}
    (hk : certOk (mkCtx o) k ex xs = true) (hc : Conn (o.tets.toFinset.image fun t => im φ t))
    (hb : ¬ BadPart X C p q (o.tets.toFinset.image fun t => im φ t)) : ∃ e ∈ ex, ¬ CHolds (asg ω X C (nam p q φ) o.n) e := by
  by_contra h
  push Not at h
  exact refute hw hX h5 hall gn (occ_real hX ho O hp hq hpq (occ_right hX ho O hp hq hpq hc hb)) hk h

end
end Shapes.P707
#print axioms Shapes.P707.occ_false
