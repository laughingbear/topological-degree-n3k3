import BelowSixth.Sign1

/-!
# P707, section 6: the clauses of (V), (G1), (G2) hold for real shapes
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {P : ℕ → V5} {N : ℕ} {E : ℕ → Prop} {ω : ℝ}

lemma nt_mem {x : List ℕ} {i : ℕ} (h : i < x.length) : nt x i ∈ x := by
  induction x generalizing i with
  | nil => simp at h
  | cons a x ih => cases i with
    | zero => exact List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem _ (ih (by simpa using h))

lemma nt_lt {x : List ℕ} (h : x.Pairwise (· < ·)) {i j : ℕ} (hj : j < x.length) (hij : i < j) : nt x i < nt x j := by
  induction x generalizing i j with
  | nil => simp at hj
  | cons a x ih => cases j with
    | zero => omega
    | succ j =>
      have hj' : j < x.length := by simpa using hj
      cases i with
      | zero => exact List.rel_of_pairwise_cons h (nt_mem hj')
      | succ i => exact ih h.of_cons hj' (by omega)

lemma nt_inj {x : List ℕ} (h : x.Pairwise (· < ·)) {i j : ℕ} (hi : i < x.length) (hj : j < x.length) (e : nt x i = nt x j) : i = j := by
  rcases lt_trichotomy i j with k | k | k
  · have := nt_lt h hj k; omega
  · exact k
  · have := nt_lt h hi k; omega

lemma vl_map (x l : List ℕ) : vl ω C P (l.map (nt x)) = vl ω C (fun i => P (nt x i)) l := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

lemma map_inc {x l : List ℕ} (h : x.Pairwise (· < ·)) (hl : l.Pairwise (· < ·)) (hx : ∀ i ∈ l, i < x.length) :
    (l.map (nt x)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a b _ hb hab; exact nt_lt h (hx b hb) hab

lemma Fr.sub (F : Fr X P N) {x : List ℕ} (h : x.Pairwise (· < ·)) (hN : ∀ i ∈ x, i < N) :
    Fr X (fun i => P (nt x i)) x.length :=
  ⟨fun i hi => F.mem _ (hN _ (nt_mem hi)), fun i hi j hj e => nt_inj h hi hj (F.inj _ (hN _ (nt_mem hi)) _ (hN _ (nt_mem hj)) e)⟩

/-- the three-term relation with common entries `A` (two for the vectors, three for the points) -/
lemma rel3 (hX : Config X) (F : Fr X P N) {A : List ℕ} {a b c d : ℕ} (hA : A.length = 2 ∨ A.length = 3)
    (nd : (A ++ [a, b, c, d]).Nodup) (hN : ∀ x ∈ A ++ [a, b, c, d], x < N) :
    vl ω C P (A ++ [a, b]) * vl ω C P (A ++ [c, d]) - vl ω C P (A ++ [a, c]) * vl ω C P (A ++ [b, d])
      + vl ω C P (A ++ [a, d]) * vl ω C P (A ++ [b, c]) = 0 := by
  rcases hA with h | h
  · obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp h
    have := rel_V (C (P u)) (C (P v)) (C (P a)) (C (P b)) (C (P c)) (C (P d))
    show - (ω * D _ _ _ _) * - (ω * D _ _ _ _) - - (ω * D _ _ _ _) * - (ω * D _ _ _ _) + - (ω * D _ _ _ _) * - (ω * D _ _ _ _) = 0
    linear_combination ω ^ 2 * this
  · obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.mp h
    have nd5 : ([u, v, w, a, b].map P).Nodup := nd_of F (nd.sublist (by simp)) (fun x hx => hN x (by simp at hx ⊢; tauto))
    have := rel_G1 hX (F.mem _ (hN _ (by simp))) (F.mem _ (hN _ (by simp))) (F.mem _ (hN _ (by simp)))
      (F.mem _ (hN _ (by simp))) (F.mem _ (hN _ (by simp))) nd5 (P c) (P d)
    show ω * d5 _ _ _ _ _ * (ω * d5 _ _ _ _ _) - ω * d5 _ _ _ _ _ * (ω * d5 _ _ _ _ _) + ω * d5 _ _ _ _ _ * (ω * d5 _ _ _ _ _) = 0
    linear_combination ω ^ 2 * this

lemma sgn_prod {r s : ℝ} {a b : Bool} (h : Sgn r a) (k : Sgn s b) : Sgn (r * s) (a == b) := by
  unfold Sgn at *; rw [sg_beq]; nlinarith [mul_pos h k]

/-- a row of the table is written correctly -/
def rowOk (n : ℕ) (t : List ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide ((t.1 ++ [t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]).Nodup) &&
  (t.1 ++ [t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]).all (fun x => decide (x < n)) && decide (t.1.length + 4 = n) &&
  (mkRow t).all fun r => inc n r.1 && decide (r.1.length + 2 = n)

theorem tri_sound (hω : ω ≠ 0) (hX : Config X) (g : Gen4 X C) (F : Fr X P N) (hE : Geo ω C P N E) {x : List ℕ} (hx : inc N x = true)
    (hn : x.length = 6 ∨ x.length = 7) {t : List ℕ × ℕ × ℕ × ℕ × ℕ} (ht : rowOk x.length t = true) (s z1 z2 z3 : Bool) :
    CHolds E (tri x (mkRow t) s z1 z2 z3) := by
  obtain ⟨A, a, b, c, d⟩ := t
  obtain ⟨i1, i2⟩ := inc_spec hx
  have G := F.sub i1 i2
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
  have key : ∀ u v, srtS (A ++ [u, v]) ∈ mkRow (A, a, b, c, d) → ∀ z, ¬ Holds E (msk ((srtS (A ++ [u, v])).1.map (nt x)), (srtS (A ++ [u, v])).2 != z) →
      Sgn (vl ω C (fun i => P (nt x i)) (A ++ [u, v])) z := by
    intro u v hm z hh
    obtain ⟨j1, j2⟩ := h4 _ hm
    obtain ⟨j3, j4⟩ := inc_spec j1
    have e := hE _ (map_inc i1 j3 j4) (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; exact i2 _ (nt_mem (j4 i hi))) (by rw [List.length_map]; omega)
    rw [vl_map] at e
    have ne := vl_ne (C := C) hω hX g G (j3.imp (fun h => ne_of_lt h)) j4 (by omega)
    rw [holds_or e ne] at hh
    have := (sgn_or ne _).resolve_left hh
    have sp := srt_spec (ω := ω) (C := C) (P := fun i => P (nt x i)) (A ++ [u, v]) []
    simp only [List.nil_append] at sp
    rw [sp, sgn_mul]
    revert this; cases (srtS (A ++ [u, v])).2 <;> cases z <;> exact id
  by_contra hc
  have nh : ∀ l ∈ tri x (mkRow (A, a, b, c, d)) s z1 z2 z3, ¬ Holds E l := fun l hl h => hc ⟨l, hl, h⟩
  have R := rel3 (ω := ω) (C := C) hX G (A := A) (a := a) (b := b) (c := c) (d := d) (by omega) h1 h2
  have k1 := key a b (by simp [mkRow]) z1 (nh _ (by simp [tri, mkRow]))
  have k2 := key c d (by simp [mkRow]) (z1 == s) (nh _ (by simp [tri, mkRow]))
  have k3 := key a c (by simp [mkRow]) z2 (nh _ (by simp [tri, mkRow]))
  have k4 := key b d (by simp [mkRow]) (z2 != s) (nh _ (by simp [tri, mkRow]))
  have k5 := key a d (by simp [mkRow]) z3 (nh _ (by simp [tri, mkRow]))
  have k6 := key b c (by simp [mkRow]) (z3 == s) (nh _ (by simp [tri, mkRow]))
  have p1 := sgn_prod k1 k2
  have p2 := sgn_prod k3 k4
  have p3 := sgn_prod k5 k6
  rw [show (z1 == (z1 == s)) = s by cases z1 <;> cases s <;> rfl] at p1
  rw [show (z2 == (z2 != s)) = !s by cases z2 <;> cases s <;> rfl] at p2
  rw [show (z3 == (z3 == s)) = s by cases z3 <;> cases s <;> rfl] at p3
  unfold Sgn at p1 p2 p3
  rw [sg_not] at p2
  have := congrArg (sg s * ·) R
  simp only [mul_zero] at this
  nlinarith

/-! ## Three against three -/

/-- the list without position `i` -/
def dropAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: l, i => Nat.rec l (fun j _ => a :: dropAt l j) i

lemma dropAt_sub (l : List ℕ) (i : ℕ) : (dropAt l i).Sublist l := by
  induction l generalizing i with
  | nil => exact List.Sublist.refl _
  | cons a l ih => cases i with
    | zero => exact List.sublist_cons_self a l
    | succ j => exact (ih j).cons₂ a

lemma dropAt_len {l : List ℕ} {i : ℕ} (h : i < l.length) : (dropAt l i).length + 1 = l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih => cases i with
    | zero => rfl
    | succ j => show (dropAt l j).length + 1 + 1 = l.length + 1; rw [ih (by simpa using h)]

/-- even number -/
def ev (i : ℕ) : Bool := Nat.beq (Nat.mod i 2) 0

/-- the clause "one of the four coefficients with numbers in `f` has the sign `z`" -/
def spl (x f : List ℕ) (z : Bool) : List Lit := f.map fun i => (msk (dropAt x i), ev i == z)

theorem spl_sound (hω : ω ≠ 0) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (g : Gen4 X C) (F : Fr X P N) (hE : Geo ω C P N E) {x f : List ℕ}
    (hx : inc N x = true) (hn : x.length = 6) (hf : inc 6 f = true) (hl : f.length = 4) (z : Bool) :
    CHolds E (spl x f z) := by
  classical
  obtain ⟨i1, i2⟩ := inc_spec hx
  obtain ⟨f1, f2⟩ := inc_spec hf
  obtain ⟨a, b, c, d, e, y, rfl⟩ : ∃ a b c d e y, x = [a, b, c, d, e, y] := by
    match x, hn with
    | [a, b, c, d, e, y], _ => exact ⟨a, b, c, d, e, y, rfl⟩
  have nd := i1.imp (fun {a b} (h : a < b) => ne_of_lt h)
  have mm : ∀ i ∈ [a, b, c, d, e, y], P i ∈ X := fun i hi => F.mem i (i2 i hi)
  have R := rel_six hX (mm a (by simp)) (mm b (by simp)) (mm c (by simp)) (mm d (by simp)) (mm e (by simp))
    (nd_of F (l := [a, b, c, d, e]) (List.Nodup.sublist (by simp) nd) (fun i hi => i2 i (by simp at hi ⊢; tauto))) (P y)
  let s : Fin 6 → V5 := ![P a, P b, P c, P d, P e, P y]
  let m : Fin 6 → ℝ := fun i => sg (ev i) * vl ω C P (dropAt [a, b, c, d, e, y] i)
  have hs : Function.Injective s := by
    have := List.nodup_iff_injective_get.mp (nd_of F nd i2)
    intro i j hij
    refine this (a₁ := i) (a₂ := j) ?_
    fin_cases i <;> fin_cases j <;> exact hij
  have hsX : univ.image s ⊆ X := by
    intro v hv; obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    fin_cases i <;> exact mm _ (by simp)
  have R' : ∑ i, m i • s i = 0 := by
    rw [← smul_zero ω, ← R]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, m, s]
    simp [ev, sg, dropAt, vl, smul_add, smul_sub, mul_smul]
    abel
  have m0 : ∀ i : Fin 6, m i ≠ 0 := by
    intro i
    have hd := dropAt_len (l := [a, b, c, d, e, y]) (i := i) (by simpa using i.2)
    exact mul_ne_zero (by cases ev i <;> simp [sg]) (vl_ne hω hX g F (nd.sublist (dropAt_sub _ _))
      (fun w hw => i2 w ((dropAt_sub _ _).subset hw)) (by simp only [List.length_cons, List.length_nil] at hd; omega))
  let μ : V5 → ℝ := fun v => m (Function.invFun s v)
  have μs : ∀ i, μ (s i) = m i := fun i => by simp only [μ]; rw [Function.leftInverse_invFun hs i]
  have three : ∀ b : Bool, 3 ≤ (univ.filter fun i : Fin 6 => 0 < sg b * m i).card := by
    intro b
    have := three_pos hX h5 hall hsX (μ := fun v => sg b * μ v) (by
      rw [sum_image fun i _ j _ h => hs h]
      simp only [μs, mul_smul, ← smul_sum, R', smul_zero]) ⟨s 0, mem_image_of_mem _ (mem_univ _), by
        simp only [μs]; exact mul_ne_zero (by cases b <;> simp [sg]) (m0 0)⟩
    refine this.trans (le_of_eq ?_)
    rw [filter_image, card_image_of_injective _ hs]
    simp only [μs]
  by_contra hc
  have nh : ∀ i, ∀ hi : i ∈ f, 0 < sg (!z) * m ⟨i, f2 i hi⟩ := by
    intro i hi
    have h6 := f2 i hi
    have h : ¬ Holds E (msk (dropAt [a, b, c, d, e, y] i), ev i == z) := fun h => hc ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, h⟩
    have srt : (dropAt [a, b, c, d, e, y] i).Pairwise (· < ·) ∧ (∀ w ∈ dropAt [a, b, c, d, e, y] i, w < N) ∧
        (dropAt [a, b, c, d, e, y] i).length = 5 := by
      have hd := dropAt_len (l := [a, b, c, d, e, y]) (i := i) (by simpa using h6)
      exact ⟨i1.sublist (dropAt_sub _ _), fun w hw => i2 w ((dropAt_sub _ _).subset hw), by
        simp only [List.length_cons, List.length_nil] at hd; omega⟩
    have ne := vl_ne (C := C) hω hX g F (srt.1.imp fun h => ne_of_lt h) srt.2.1 (Or.inr srt.2.2)
    rw [holds_or (hE _ srt.1 srt.2.1 (Or.inr srt.2.2)) ne] at h
    have k := (sgn_or ne _).resolve_left h
    unfold Sgn at k
    show 0 < sg (!z) * (sg (ev i) * vl ω C P (dropAt [a, b, c, d, e, y] i))
    rw [sg_not, sg_beq] at k; rw [sg_not]; linarith
  have t := three z
  have fc : (f.toFinset.card) = 4 := by rw [List.toFinset_card_of_nodup (f1.imp fun h => ne_of_lt h), hl]
  have le : f.toFinset.card ≤ (univ.filter fun i : Fin 6 => 0 < sg (!z) * m i).card := by
    refine card_le_card_of_injOn (fun i => if h : i < 6 then ⟨i, h⟩ else 0) ?_ ?_
    · intro i hi
      have hi := List.mem_toFinset.mp hi
      simp only [f2 i hi, dite_true, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]; exact nh i hi
    · intro i hi j hj h
      have hi := f2 i (List.mem_toFinset.mp hi); have hj := f2 j (List.mem_toFinset.mp hj)
      simp only [hi, hj, dite_true, Fin.mk.injEq] at h; exact h
  have dj : Disjoint (univ.filter fun i : Fin 6 => 0 < sg (!z) * m i) (univ.filter fun i : Fin 6 => 0 < sg z * m i) := by
    rw [disjoint_filter]; intro i _ h k; rw [sg_not] at h; linarith
  have := card_le_univ ((univ.filter fun i : Fin 6 => 0 < sg (!z) * m i) ∪ univ.filter fun i : Fin 6 => 0 < sg z * m i)
  rw [card_union_of_disjoint dj, Fintype.card_fin] at this
  omega

end Shapes.P707
#print axioms Shapes.P707.tri_sound
#print axioms Shapes.P707.spl_sound
