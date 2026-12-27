import Bend.UPFin

/-!
# P1128 / P1121 / P1104: the statements in one place, written out
-/
open Finset
open Shapes.CP Shapes.UP Shapes.Bend
namespace Shapes.UPMain

/-- the members of the regular 4 x 4 table `a 0..3`, `b 0..3` all belong to `F`, and the times increase in the order `00 01 10 11 02 03 12 13 20 21 30 31 22 23 32 33` -/
def ZTable {A B : Type} (F : A → B → Prop) (τ : A → B → ℝ) (a : Fin 4 → A) (b : Fin 4 → B) : Prop := (∀ i j, F (a i) (b j)) ∧
  τ (a 0) (b 0) < τ (a 0) (b 1) ∧ τ (a 0) (b 1) < τ (a 1) (b 0) ∧ τ (a 1) (b 0) < τ (a 1) (b 1) ∧ τ (a 1) (b 1) < τ (a 0) (b 2) ∧
  τ (a 0) (b 2) < τ (a 0) (b 3) ∧ τ (a 0) (b 3) < τ (a 1) (b 2) ∧ τ (a 1) (b 2) < τ (a 1) (b 3) ∧ τ (a 1) (b 3) < τ (a 2) (b 0) ∧
  τ (a 2) (b 0) < τ (a 2) (b 1) ∧ τ (a 2) (b 1) < τ (a 3) (b 0) ∧ τ (a 3) (b 0) < τ (a 3) (b 1) ∧ τ (a 3) (b 1) < τ (a 2) (b 2) ∧
  τ (a 2) (b 2) < τ (a 2) (b 3) ∧ τ (a 2) (b 3) < τ (a 3) (b 2) ∧ τ (a 3) (b 2) < τ (a 3) (b 3)

lemma zt {A B : Type} {F : A → B → Prop} {τ : A → B → ℝ} (h : HasZ F τ true) : ∃ a b, ZTable F τ a b := by
  obtain ⟨a, b, m, o⟩ := h
  refine ⟨![a false false, a false true, a true false, a true true], ![b false false, b false true, b true false, b true true], fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> exact m _ _ _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact o _ _ _ _ _ _ _ _ (by decide)

lemma zf {A B : Type} {F : A → B → Prop} {τ : A → B → ℝ} (h : HasZ F τ false) : ∃ b a, ZTable (fun b a => F a b) (fun b a => τ a b) b a := by
  obtain ⟨a, b, m, o⟩ := h
  refine ⟨![b false false, b false true, b true false, b true true], ![a false false, a false true, a true false, a true true], fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> exact m _ _ _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact o _ _ _ _ _ _ _ _ (by decide)

/-- **Theorem A of P1128** (orders only): a dense order family with the cut property contains the regular Z table, for `(A, B)` or for `(B, A)` -/
theorem theorem_A (δ : ℝ) (hδ : 0 < δ) (M : ℝ → ℕ) : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B : Type) [Fintype A] [Fintype B] (F : A → B → Prop) (τ : A → B → ℝ),
    Fintype.card A ≤ n → Fintype.card B ≤ n → CutP F τ n M → δ * (n : ℝ) ^ 2 ≤ nn F →
    (∃ a b, ZTable F τ a b) ∨ ∃ b a, ZTable (fun b a => F a b) (fun b a => τ a b) b a := by
  obtain ⟨n0, h⟩ := theoremA δ hδ M
  exact ⟨n0, fun n hn A B _ _ F τ h1 h2 h3 h4 => (h n hn A B F τ h1 h2 h3 h4).imp zt zf⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **the Z table is impossible (P1121)**, in the plane picture: a family (UP) has no four `a` and four `b` whose 16 pairs are members in the order of the Z table;
two members may have the same hub -/
theorem no_ZTable (S : FamU ι) (a b : Fin 4 → ι) (h : Fin 4 → Fin 4 → ι) (hF : ∀ i j, (a i, h i j, b j) ∈ S.F)
    (o : S.τ (a 0, h 0 0, b 0) < S.τ (a 0, h 0 1, b 1) ∧ S.τ (a 0, h 0 1, b 1) < S.τ (a 1, h 1 0, b 0) ∧ S.τ (a 1, h 1 0, b 0) < S.τ (a 1, h 1 1, b 1) ∧
      S.τ (a 1, h 1 1, b 1) < S.τ (a 0, h 0 2, b 2) ∧ S.τ (a 0, h 0 2, b 2) < S.τ (a 0, h 0 3, b 3) ∧ S.τ (a 0, h 0 3, b 3) < S.τ (a 1, h 1 2, b 2) ∧
      S.τ (a 1, h 1 2, b 2) < S.τ (a 1, h 1 3, b 3) ∧ S.τ (a 1, h 1 3, b 3) < S.τ (a 2, h 2 0, b 0) ∧ S.τ (a 2, h 2 0, b 0) < S.τ (a 2, h 2 1, b 1) ∧
      S.τ (a 2, h 2 1, b 1) < S.τ (a 3, h 3 0, b 0) ∧ S.τ (a 3, h 3 0, b 0) < S.τ (a 3, h 3 1, b 1) ∧ S.τ (a 3, h 3 1, b 1) < S.τ (a 2, h 2 2, b 2) ∧
      S.τ (a 2, h 2 2, b 2) < S.τ (a 2, h 2 3, b 3) ∧ S.τ (a 2, h 2 3, b 3) < S.τ (a 3, h 3 2, b 2) ∧ S.τ (a 3, h 3 2, b 2) < S.τ (a 3, h 3 3, b 3)) : False := by
  let nu : Bool → Bool → Fin 4 := fun x y => cond x (cond y 3 2) (cond y 1 0)
  have M : ∀ x y w v, _ := fun x y w v => S.mem _ (hF (nu x y) (nu w v))
  have sA : ∀ a ∈ S.A, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_left _ (mem_union_left _ h)
  have sX : ∀ a ∈ S.X, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_left _ (mem_union_right _ h)
  have sB : ∀ a ∈ S.B, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_right _ h
  refine noZ (z := S.z) (s := S.s) (d := S.d) (S := S.A ∪ S.X ∪ S.B) (a := fun x y => a (nu x y)) (b := fun x y => b (nu x y)) (h := fun x y w v => h (nu x y) (nu w v))
    (T := fun x y w v => S.τ (a (nu x y), h (nu x y) (nu w v), b (nu w v))) (fun x y w v => (M x y w v).2.2.2) (fun x y => sA _ (M x y x y).1) (fun x y => sB _ (M x y x y).2.2.1)
    (fun x y w v => sX _ (M x y w v).2.1)
    (fun x y w v => (S.T.nba (M x y w v).2.2.1 (M x y w v).1).symm) (fun x y x' y' w v => S.T.nax (M x y w v).1 (M x' y' w v).2.1)
    (fun w v x' y' w' v' => (S.T.nxb (M x' y' w' v').2.1 (M w v w v).2.2.1).symm)
    (fun x y w v x' y' w' v' => S.T.pos _ (M x y w v).1 _ (M x' y' w' v').2.1 _ (M x y w v).2.2.1) ?_ ?_
  · obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ := o
    intro x y w v x' y' w' v' q
    cases x <;> cases y <;> cases w <;> cases v <;> cases x' <;> cases y' <;> cases w' <;> cases v' <;>
      first | exact absurd q (by decide) | (simp only [nu, cond_true, cond_false]; linarith)
  · intro x y w v x' y' w' v' e e'
    exact congrArg S.τ (S.sab _ (hF _ _) _ (hF _ _) e e')

/-- **(LOW\*)**, **(2C)** and **`c* = 1/8`**: no assumption is left -/
theorem final : LOWstar ∧ TwoC ∧ cstar = 1 / 8 := ⟨lowstar, twoC, cstar_eq⟩
end Shapes.UPMain
#print axioms Shapes.UPMain.theorem_A
#print axioms Shapes.UPMain.no_ZTable
#print axioms Shapes.UPMain.final
