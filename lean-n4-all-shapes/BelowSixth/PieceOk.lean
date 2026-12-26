import BelowSixth.Pieces
import BelowSixth.Match4
/-!
# The pieces of the 134 patterns: all checks together
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shapes.P707

def neR (r : Rep) : Bool := Nat.blt 0 r.cmp.length
theorem RTt_ori : RTt.all (fun r => oriOk RT r && Nat.blt r.k 134 && r.ch.all fun x => neR (RT x.2.2)) = true := by decide +kernel
theorem ERt_ne : ERt.all (fun l => l.all fun j => neR (RT j)) = true := by decide +kernel

theorem ER_ne {e j : ℕ} (h : j ∈ ER e) : neR (RT j) = true :=
  List.all_eq_true.mp (Tr.get_spec (d := []) (f := fun l => l.all fun j => neR (RT j)) ERt_ne rfl (Nat.succ e)) j h

lemma Tr.get_or {α : Type} {d : α} {f : α → Bool} {t : Tr α} (h : t.all f = true) (i : ℕ) : f (t.get d i) = true ∨ t.get d i = d := by
  induction t generalizing i with
  | nil => exact Or.inr rfl
  | node a l r ihl ihr =>
    simp only [Tr.all, Bool.and_eq_true] at h
    unfold Tr.get
    cases Nat.ble i 1 with
    | true => exact Or.inl h.1
    | false => cases Nat.beq (Nat.mod i 2) 0 with
      | true => exact ihl h.2.1 _
      | false => exact ihr h.2.2 _

theorem RT_s {j : ℕ} (h : neR (RT j) = true) : RepS PO RT (RT j) ∧ (∀ x ∈ (RT j).ch, neR (RT x.2.2) = true) ∧ (RT j).k < 134 := by
  have nz : RTt.get rep0 j ≠ rep0 := fun e => by unfold RT at h; rw [e] at h; exact absurd h (by decide)
  have h1 := (Tr.get_or (d := rep0) RTt_ok j).resolve_right nz
  have h2 := (Tr.get_or (d := rep0) RTt_ori j).resolve_right nz
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h2
  exact ⟨repS_of h1 h2.1.1, h2.2, h2.1.2⟩

theorem RT_or (j : ℕ) : neR (RT j) = true ∨ RT j = rep0 := by
  rcases Tr.get_or (d := rep0) RTt_ok j with h | h
  · left
    simp only [repOk, Bool.and_eq_true] at h
    have := eqL_iff h.1.1.1.1.2
    change neR (RTt.get rep0 j) = true
    unfold neR; rw [this]; rfl
  · exact Or.inr h

theorem whole0 : whole (PO 0) rep0 = false := by decide +kernel

theorem PO_ok {k : ℕ} (h : 0 < (PO k).tets.length) : patOk (PO k) = true :=
  (Tr.get_or (d := obj0) POt_ok (Nat.succ k)).resolve_right fun e => by unfold PO at h; rw [e] at h; exact absurd h (by decide)

/-- everything about a piece that is used at a tetrahedron -/
theorem RT_all {j : ℕ} (h : neR (RT j) = true) : RepS PO RT (RT j) ∧ (∀ x ∈ (RT j).ch, RepS PO RT (RT x.2.2)) ∧
    (T1 (PO (RT j).k) (RT j).t).Pairwise (· < ·) ∧ patOk (PO (RT j).k) = true ∧ (RT j).k < 134 := by
  obtain ⟨h1, h2, h3⟩ := RT_s h
  have po := PO_ok (lt_of_le_of_lt (Nat.zero_le _) h1.tl)
  refine ⟨h1, fun x hx => (RT_s (h2 x hx)).1, ?_, po, h3⟩
  simp only [patOk, okObj, Bool.and_eq_true, List.all_eq_true] at po
  exact (inc_spec (po.1.1.1.1.1.1.1.1.1 _ (nd_mem [] h1.tl)).1).1

end Shapes.P707
#print axioms Shapes.P707.RT_all
