import Mathlib

/-!
# The case table for one tetrahedron of the hole, and the sums over the triangles at one corner
For a tetrahedron with four triangles `i = 0,1,2,3` (triangle `i` is opposite corner `i`), `N i` means "triangle `i` is
negative", `I i` means "triangle `i` is inner".  At corner `i` the three triangles `j ≠ i` meet; `oth M i` is the number of
those with the property `M`.
-/
open Finset Function

namespace Shapes

open Classical in
/-- number of the three triangles at corner `i` with the property `M` -/
noncomputable def oth (M : Fin 4 → Prop) (i : Fin 4) : ℕ := (univ.filter fun j => j ≠ i ∧ M j).card

lemma oth_perm (M : Fin 4 → Prop) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : oth (fun j => M (σ j)) i = oth M (σ i) := by
  classical
  unfold oth
  refine card_bij (fun j _ => σ j) ?_ (fun a _ b _ h => σ.injective h) ?_
  · intro j hj
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _, σ.injective.ne h1, h2⟩
  · intro j hj
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hj
    exact ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, fun h => h1 (by rw [← h]; simp), by simpa using h2⟩, by simp⟩

/-! ### The tables, checked by the kernel over all cases -/

def cB (N : Fin 4 → Bool) : ℤ := (if ∀ i, ¬ (N i = true) then 1 else 0) - (if ∀ i, N i = true then 1 else 0)
def oB (M : Fin 4 → Bool) (i : Fin 4) : ℕ := (univ.filter fun j => j ≠ i ∧ M j = true).card

set_option maxRecDepth 100000 in
lemma tabS : ∀ N : Fin 4 → Bool, 3 * cB N ≤ 3 - ∑ i, (if N i = true then 1 else 0) := by decide +kernel
set_option maxRecDepth 100000 in
lemma tabO : ∀ N : Fin 4 → Bool, 4 * cB N ≤ 4 - ∑ i, (if N i = true then 1 else 0) - ∑ i, (if Odd (oB N i) then 1 else 0) := by
  decide +kernel
set_option maxRecDepth 100000 in
lemma tabFa : ∀ N : Fin 4 → Bool, 6 * cB N ≤ 6 - 2 * ∑ i, (if N i = true then 1 else 0) - ∑ i, (if oB N i = 1 then 1 else 0) := by
  decide +kernel
set_option maxRecDepth 100000 in
lemma tabT : ∀ N I : Fin 4 → Bool, 2 * cB N ≤ ∑ i, (if I i = true ∧ ¬ N i = true then 1 else 0)
    + ∑ i, (if oB I i = 0 then 1 else 0) := by decide +kernel
set_option maxRecDepth 100000 in
lemma tabZ : ∀ N I : Fin 4 → Bool, 4 * cB N ≤ 4 - ∑ i, (if I i = true ∧ N i = true then 1 else 0)
    - ∑ i, (if Odd (oB (fun j => I j && N j) i) then 1 else 0) := by decide +kernel
set_option maxRecDepth 100000 in
lemma tabFb : ∀ N I : Fin 4 → Bool, 6 * cB N ≤ 6 - 2 * ∑ i, (if I i = true ∧ N i = true then 1 else 0)
    - ∑ i, (if oB (fun j => I j && N j) i = 1 then 1 else 0) := by decide +kernel

/-! ### The same tables for statements -/

open Classical in
noncomputable def cP (N : Fin 4 → Prop) : ℤ := (if ∀ i, ¬ N i then 1 else 0) - (if ∀ i, N i then 1 else 0)

lemma exists_bool (N : Fin 4 → Prop) : ∃ b : Fin 4 → Bool, N = fun j => b j = true := by
  classical exact ⟨fun j => decide (N j), by funext j; simp⟩

lemma cP_bool (b : Fin 4 → Bool) : cP (fun j => b j = true) = cB b := by unfold cP cB; congr!
lemma oth_bool (b : Fin 4 → Bool) (i : Fin 4) : oth (fun j => b j = true) i = oB b i := by unfold oth oB; congr!
open Classical in
lemma tableS (N : Fin 4 → Prop) : 3 * cP N ≤ 3 - ∑ i, (if N i then 1 else 0) := by
  obtain ⟨b, rfl⟩ := exists_bool N; rw [cP_bool]; convert tabS b
open Classical in
lemma tableO (N : Fin 4 → Prop) : 4 * cP N ≤ 4 - ∑ i, (if N i then 1 else 0) - ∑ i, (if Odd (oth N i) then 1 else 0) := by
  obtain ⟨b, rfl⟩ := exists_bool N; simp only [cP_bool, oth_bool]; convert tabO b
open Classical in
lemma tableFa (N : Fin 4 → Prop) : 6 * cP N ≤ 6 - 2 * ∑ i, (if N i then 1 else 0) - ∑ i, (if oth N i = 1 then 1 else 0) := by
  obtain ⟨b, rfl⟩ := exists_bool N; simp only [cP_bool, oth_bool]; convert tabFa b
open Classical in
lemma tableT (N I : Fin 4 → Prop) : 2 * cP N ≤ ∑ i, (if I i ∧ ¬ N i then 1 else 0) + ∑ i, (if oth I i = 0 then 1 else 0) := by
  obtain ⟨b, rfl⟩ := exists_bool N; obtain ⟨a, rfl⟩ := exists_bool I
  simp only [cP_bool, oth_bool]; convert tabT b a
open Classical in
/-- `M i`: the triangle `i` is negative and inner -/
lemma tableZ (N M : Fin 4 → Prop) (h : ∀ i, M i → N i) : 4 * cP N ≤ 4 - ∑ i, (if M i then 1 else 0)
    - ∑ i, (if Odd (oth M i) then 1 else 0) := by
  obtain ⟨b, rfl⟩ := exists_bool N; obtain ⟨a, rfl⟩ := exists_bool M
  have e : (fun j => a j && b j) = a := by
    funext j; have k : a j = true → b j = true := h j
    cases p : a j with
    | false => rfl
    | true => rw [k p]; rfl
  have t := tabZ b a
  have e' : ∀ i, (a i = true ∧ b i = true) ↔ a i = true := fun i => ⟨fun h => h.1, fun k => ⟨k, h i k⟩⟩
  simp only [e, e'] at t
  simp only [cP_bool, oth_bool]; convert t
open Classical in
lemma tableFb (N M : Fin 4 → Prop) (h : ∀ i, M i → N i) : 6 * cP N ≤ 6 - 2 * ∑ i, (if M i then 1 else 0)
    - ∑ i, (if oth M i = 1 then 1 else 0) := by
  obtain ⟨b, rfl⟩ := exists_bool N; obtain ⟨a, rfl⟩ := exists_bool M
  have e : (fun j => a j && b j) = a := by
    funext j; have k : a j = true → b j = true := h j
    cases p : a j with
    | false => rfl
    | true => rw [k p]; rfl
  have t := tabFb b a
  have e' : ∀ i, (a i = true ∧ b i = true) ↔ a i = true := fun i => ⟨fun h => h.1, fun k => ⟨k, h i k⟩⟩
  simp only [e, e'] at t
  simp only [cP_bool, oth_bool]; convert t

lemma oth_zero_eq (M : Fin 4 → Prop) [DecidablePred M] :
    oth M 0 = (if M 1 then 1 else 0) + (if M 2 then 1 else 0) + (if M 3 then 1 else 0) := by
  classical
  unfold oth
  rw [card_filter, Fin.sum_univ_four]
  simp

lemma oth_le (M : Fin 4 → Prop) : oth M 0 ≤ 3 := by
  classical
  rw [oth_zero_eq]; split_ifs <;> omega

end Shapes
