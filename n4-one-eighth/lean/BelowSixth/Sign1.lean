import BelowSixth.Rel
import Mathlib.Data.Nat.BitIndices

/-!
# P707, section 6: the sign model, part 1
Named corners are `P 0 = p`, `P 1 = q`, `P 2, ...` = ring corners.  A sign is a variable whose number is the bit mask of
its corners: five corners = sign `g` of the points, four corners = MINUS the sign of the determinant of the vectors.
Here: the clauses that come from (V), (G1), (G2).
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {P : ℕ → V5} {N : ℕ} {ω : ℝ}

/-- `P 0, ..., P (N-1)` are different corners -/
structure Fr (X : Finset V5) (P : ℕ → V5) (N : ℕ) : Prop where
  mem : ∀ i < N, P i ∈ X
  inj : ∀ i < N, ∀ j < N, P i = P j → i = j

/-- value of a list of corners: five points, or minus the determinant of four vectors; `ω = ± 1` is the sense of rotation
in which the pattern is read -/
noncomputable def vl (ω : ℝ) (C : V5 → V4) (P : ℕ → V5) : List ℕ → ℝ
  | [a, b, c, d, e] => ω * d5 (P a) (P b) (P c) (P d) (P e)
  | [a, b, c, d] => - (ω * D (C (P a)) (C (P b)) (C (P c)) (C (P d)))
  | _ => 0

/-- strictly increasing, below `N` -/
def inc (N : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => Nat.blt a N
  | a :: b :: l => Nat.blt a b && inc N (b :: l)

lemma inc_spec {l : List ℕ} (h : inc N l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < N := by
  induction l with
  | nil => simp
  | cons a l ih => cases l with
    | nil => simp only [inc, Nat.blt_eq] at h; simp [h]
    | cons b l =>
      simp only [inc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, i1⟩, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h.1
        · exact h.1.trans (List.rel_of_pairwise_cons i1 hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h.1.trans (i2 b List.mem_cons_self)
        · exact i2 x hx

/-- bit mask of a list -/
def msk : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.add (Nat.pow 2 a) (msk l)

lemma msk_bits {l : List ℕ} (h : l.Pairwise (· < ·)) : Nat.bitIndices (msk l) = l := by
  have : msk l = (l.map fun i => 2 ^ i).sum := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  rw [this]; exact Nat.bitIndices_sum_map_two_pow (List.sortedLT_iff_pairwise.mpr h)

/-! ## Sorting with sign -/

/-- insert `a` in front of the first larger entry; the Boolean says whether the number of steps is even -/
def insS (a : ℕ) : List ℕ → List ℕ × Bool
  | [] => ([a], true)
  | b :: l => Bool.rec (a :: b :: l, true) (b :: (insS a l).1, !(insS a l).2) (Nat.blt b a)

def srtS : List ℕ → List ℕ × Bool
  | [] => ([], true)
  | a :: l => ((insS a (srtS l).1).1, (insS a (srtS l).1).2 == (srtS l).2)

noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]
lemma sg_beq (a b : Bool) : sg (a == b) = sg a * sg b := by cases a <;> cases b <;> simp [sg]

lemma vl_swap (pre post : List ℕ) (a b : ℕ) : vl ω C P (pre ++ a :: b :: post) = - vl ω C P (pre ++ b :: a :: post) := by
  match pre, post with
  | [], [] => simp [vl]
  | [], [_] => simp [vl]
  | [], [x, y] => show - (ω * D _ _ _ _) = - - (ω * D _ _ _ _); rw [D_swap12]; ring
  | [], [x, y, z] => show ω * d5 _ _ _ _ _ = - (ω * d5 _ _ _ _ _); rw [d5_sw1]; ring
  | [], _ :: _ :: _ :: _ :: _ => simp [vl]
  | [_], [] => simp [vl]
  | [_], [x] => show - (ω * D _ _ _ _) = - - (ω * D _ _ _ _); rw [D_swap23]; ring
  | [_], [x, y] => show ω * d5 _ _ _ _ _ = - (ω * d5 _ _ _ _ _); rw [d5_sw2]; ring
  | [_], _ :: _ :: _ :: _ => simp [vl]
  | [_, _], [] => show - (ω * D _ _ _ _) = - - (ω * D _ _ _ _); rw [D_swap34]; ring
  | [_, _], [_] => show ω * d5 _ _ _ _ _ = - (ω * d5 _ _ _ _ _); rw [d5_sw3]; ring
  | [_, _], _ :: _ :: _ => simp [vl]
  | [_, _, _], [] => show ω * d5 _ _ _ _ _ = - (ω * d5 _ _ _ _ _); rw [d5_sw4]; ring
  | [_, _, _], _ :: _ => simp [vl]
  | _ :: _ :: _ :: _ :: l, _ => cases l <;> simp [vl]

lemma ins_spec (a : ℕ) (l pre : List ℕ) : vl ω C P (pre ++ a :: l) = sg (insS a l).2 * vl ω C P (pre ++ (insS a l).1) := by
  induction l generalizing pre with
  | nil => simp [insS, sg]
  | cons b l ih =>
    unfold insS
    cases h : Nat.blt b a with
    | false => simp [sg]
    | true =>
      show _ = sg (!(insS a l).2) * vl ω C P (pre ++ b :: (insS a l).1)
      have := ih (pre ++ [b])
      simp only [List.append_assoc, List.singleton_append] at this
      rw [vl_swap, this, sg_not]; ring

lemma srt_spec (l pre : List ℕ) : vl ω C P (pre ++ l) = sg (srtS l).2 * vl ω C P (pre ++ (srtS l).1) := by
  induction l generalizing pre with
  | nil => simp [srtS, sg]
  | cons a l ih =>
    have := ih (pre ++ [a])
    simp only [List.append_assoc, List.singleton_append] at this
    rw [this, ins_spec]
    show _ = sg ((insS a (srtS l).1).2 == (srtS l).2) * vl ω C P (pre ++ (insS a (srtS l).1).1)
    rw [sg_beq]; ring

/-! ## Literals and clauses -/

abbrev Lit := ℕ × Bool

/-- the literal holds in the assignment `E` -/
def Holds (E : ℕ → Prop) (l : Lit) : Prop := E l.1 ↔ l.2 = true
/-- the clause holds -/
def CHolds (E : ℕ → Prop) (c : List Lit) : Prop := ∃ l ∈ c, Holds E l

/-- number from which on the codes mean "nobody else beyond" -/
abbrev BB : ℕ := 8192

/-- `E` gives the real signs of all lists of four or five named corners -/
def Geo (ω : ℝ) (C : V5 → V4) (P : ℕ → V5) (N : ℕ) (E : ℕ → Prop) : Prop :=
  ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ x ∈ l, x < N) → (l.length = 4 ∨ l.length = 5) → (E (msk l) ↔ 0 < vl ω C P l)

lemma nd_of {l : List ℕ} (F : Fr X P N) (h : l.Nodup) (hN : ∀ x ∈ l, x < N) : (l.map P).Nodup :=
  (List.nodup_map_iff_inj_on h).mpr fun x hx y hy e => F.inj x (hN x hx) y (hN y hy) e

lemma vl_ne (hω : ω ≠ 0) (hX : Config X) (g : Gen4 X C) (F : Fr X P N) {l : List ℕ} (h : l.Nodup) (hN : ∀ x ∈ l, x < N)
    (hl : l.length = 4 ∨ l.length = 5) : vl ω C P l ≠ 0 := by
  have nd := nd_of F h hN
  have mm : ∀ x ∈ l, P x ∈ X := fun x hx => F.mem x (hN x hx)
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩ <;> simp at hl
  · simp only [vl, neg_ne_zero]
    refine mul_ne_zero hω ?_
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true] at nd
    exact g _ (mm a (by simp)) _ (mm b (by simp)) _ (mm c (by simp)) _ (mm d (by simp)) nd.1.1 nd.1.2.1 nd.1.2.2.1
      nd.2.1.1 nd.2.1.2.1 nd.2.2.1.1
  · exact mul_ne_zero hω <| d5_ne hX (mm a (by simp)) (mm b (by simp)) (mm c (by simp)) (mm d (by simp)) (mm e (by simp)) nd

/-- sign of a value as a Boolean statement -/
def Sgn (r : ℝ) (b : Bool) : Prop := 0 < sg b * r

lemma sgn_or {r : ℝ} (h : r ≠ 0) (b : Bool) : Sgn r b ∨ Sgn r (!b) := by
  unfold Sgn; rw [sg_not]
  have : sg b * r ≠ 0 := mul_ne_zero (by cases b <;> simp [sg]) h
  rcases lt_or_gt_of_ne this with k | k
  · right; linarith
  · exact Or.inl k

lemma sgn_true {r : ℝ} : Sgn r true ↔ 0 < r := by simp [Sgn, sg]
lemma sgn_false {r : ℝ} : Sgn r false ↔ r < 0 := by simp [Sgn, sg]
lemma sgn_mul {r : ℝ} {a b : Bool} : Sgn (sg a * r) b ↔ Sgn r (a == b) := by
  unfold Sgn; rw [sg_beq]; ring_nf
lemma sgn_excl {r : ℝ} {b : Bool} (h : Sgn r b) (k : Sgn r (!b)) : False := by
  unfold Sgn at *; rw [sg_not] at k; linarith

lemma holds_or {E : ℕ → Prop} {c : ℕ} {r : ℝ} (hE : E c ↔ 0 < r) (hr : r ≠ 0) (b : Bool) : Holds E (c, b) ↔ Sgn r b := by
  unfold Holds
  cases b with
  | true => simp [hE, sgn_true]
  | false =>
    rw [sgn_false]; simp only [Bool.false_eq_true, iff_false, hE, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hr, le_of_lt⟩

/-- signed literal "`vl l` has the sign `b`", `l` in any order -/
def litS (l : List ℕ) (b : Bool) : Lit := (msk (srtS l).1, (srtS l).2 == b)

/-! ## Three-term relations -/

/-- position `i` of a list -/
def nt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, i => Nat.rec a (fun j _ => nt l j) i

/-- the clause "not all three products have the sign `s`": `r` = six lists of positions with signs -/
def tri (x : List ℕ) (r : List (List ℕ × Bool)) (s z1 z2 z3 : Bool) : List Lit :=
  match r with
  | [a, b, c, d, e, f] => [(msk (a.1.map (nt x)), a.2 != z1), (msk (b.1.map (nt x)), b.2 != (z1 == s)),
      (msk (c.1.map (nt x)), c.2 != z2), (msk (d.1.map (nt x)), d.2 != (z2 != s)),
      (msk (e.1.map (nt x)), e.2 != z3), (msk (f.1.map (nt x)), f.2 != (z3 == s))]
  | _ => []

/-- six lists for the common entries `A` and the four entries `a b c d` -/
def mkRow (t : List ℕ × ℕ × ℕ × ℕ × ℕ) : List (List ℕ × Bool) :=
  let f := fun u v => srtS (t.1 ++ [u, v])
  [f t.2.1 t.2.2.1, f t.2.2.2.1 t.2.2.2.2, f t.2.1 t.2.2.2.1, f t.2.2.1 t.2.2.2.2, f t.2.1 t.2.2.2.2, f t.2.2.1 t.2.2.2.1]

/-- all ways to choose the four entries out of `n` positions, in the order of the lists of common entries -/
def quads (n : ℕ) : List (List ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((List.range n).sublistsLen (n - 4)).filterMap fun A =>
    match (List.range n).filter fun x => !A.contains x with
    | [a, b, c, d] => some (A, a, b, c, d)
    | _ => none

end Shapes.P707
