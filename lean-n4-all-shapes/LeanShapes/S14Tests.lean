import LeanShapes.S14Check

/-!
# The statements are not empty: three concrete shapes with maps of degree 2, 3, -3 (written by the reviewer, S14)
The coordinates and all expected numbers come from a separate Python program (py/shapes.py); here the Lean kernel confirms them
from the definitions.  Then: Theorem 1 with `2 |deg|` in place of `|deg|` is refuted for each of the six bounds, and so are
versions with a wrong sign.
-/
open Finset TwoPolygons Function

namespace Shapes.Check
set_option maxRecDepth 1000000

/-! ## Shape A: {'V': 7, 'F': 13, 'E': 20, 'M': 1, 'E3': 6, 'E4': 10, 'E6': 0, 'Odd': 10, 'hall': True}, degree 2 -/
def PA : Fin 7 → Fin 5 → ℤ := ![![1, 2, -2, 0, 2], ![1, -1, 2, -2, 2], ![1, -1, 1, 1, 1], ![1, -2, 1, 2, -2], ![1, -2, -2, -1, 0], ![1, 2, 1, 0, -1], ![1, -1, -2, 1, -2]]
def TA : Finset (Q4 7) := {(0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 4, 5), (0, 2, 3, 5), (0, 2, 3, 6), (0, 2, 4, 6), (0, 3, 5, 6), (0, 4, 5, 6), (1, 2, 3, 4), (1, 2, 3, 5), (1, 3, 4, 5), (2, 3, 4, 6), (3, 4, 5, 6)}
def MA : Fin 7 → Fin 4 → ℤ := ![![3, -2, -4, -1], ![3, -3, 4, 4], ![-2, 4, -4, 4], ![2, 3, 1, 2], ![3, 4, -2, 0], ![-2, 0, 2, -3], ![-4, -3, 2, 3]]
def zA : Fin 4 → ℤ := ![-1, -4, 3, 4]

theorem exA : ∃ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4), (surf X hX h5).verts = X ∧
    General X C z ∧ X.card = 7 ∧ missing X = 1 ∧ E3 X = 6 ∧ E4 X = 10 ∧ oddEdges X = 10 ∧
    shapeDegree X hX h5 C z = 2 :=
  all_facts PA MA zA (T := TA) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Shape B: {'V': 7, 'F': 14, 'E': 21, 'M': 0, 'E3': 7, 'E4': 7, 'E6': 0, 'Odd': 14, 'hall': True}, degree 3 -/
def PB : Fin 7 → Fin 5 → ℤ := ![![1, -2, 0, -1, 0], ![1, 0, -1, -2, 1], ![1, -2, 2, 2, 0], ![1, 2, -1, 1, 1], ![1, -2, 2, 2, 1], ![1, -1, 1, 2, 1], ![1, -2, 0, 1, -2]]
def TB : Finset (Q4 7) := {(0, 1, 2, 4), (0, 1, 2, 6), (0, 1, 3, 5), (0, 1, 3, 6), (0, 1, 4, 5), (0, 2, 4, 6), (0, 3, 5, 6), (0, 4, 5, 6), (1, 2, 3, 4), (1, 2, 3, 6), (1, 3, 4, 5), (2, 3, 4, 5), (2, 3, 5, 6), (2, 4, 5, 6)}
def MB : Fin 7 → Fin 4 → ℤ := ![![-1, 3, 1, 3], ![-4, -2, 0, -3], ![1, -2, 4, -4], ![3, 1, 1, 0], ![-1, 3, 4, -4], ![-3, -3, -4, 3], ![4, -2, -4, 2]]
def zB : Fin 4 → ℤ := ![-2, -2, 3, 3]

theorem exB : ∃ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4), (surf X hX h5).verts = X ∧
    General X C z ∧ X.card = 7 ∧ missing X = 0 ∧ E3 X = 7 ∧ E4 X = 7 ∧ oddEdges X = 14 ∧
    shapeDegree X hX h5 C z = 3 :=
  all_facts PB MB zB (T := TB) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Shape D: {'V': 8, 'F': 20, 'E': 28, 'M': 0, 'E3': 9, 'E4': 7, 'E6': 5, 'Odd': 16, 'hall': True}, degree -3 -/
def PD : Fin 8 → Fin 5 → ℤ := ![![1, -3, 1, -3, 0], ![1, 1, 1, 1, 1], ![1, 3, 2, 0, 2], ![1, 1, 2, -2, 2], ![1, -2, 3, 0, 1], ![1, -2, 1, 0, 3], ![1, -3, 1, -2, -2], ![1, -2, 3, 3, 3]]
def TD : Finset (Q4 8) := {(0, 1, 2, 3), (0, 1, 2, 6), (0, 1, 3, 5), (0, 1, 5, 6), (0, 2, 3, 6), (0, 3, 4, 5), (0, 3, 4, 6), (0, 4, 5, 7), (0, 4, 6, 7), (0, 5, 6, 7), (1, 2, 3, 5), (1, 2, 4, 6), (1, 2, 4, 7), (1, 2, 5, 7), (1, 4, 6, 7), (1, 5, 6, 7), (2, 3, 4, 6), (2, 3, 4, 7), (2, 3, 5, 7), (3, 4, 5, 7)}
def MD : Fin 8 → Fin 4 → ℤ := ![![3, -4, 2, 2], ![2, 3, -4, 4], ![-2, 0, 1, -2], ![0, -4, -4, 4], ![-1, 3, 1, 1], ![-4, 4, -3, -3], ![2, 4, -2, -4], ![2, 1, 3, -3]]
def zD : Fin 4 → ℤ := ![-2, -2, 0, -1]

theorem exD : ∃ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4), (surf X hX h5).verts = X ∧
    General X C z ∧ X.card = 8 ∧ missing X = 0 ∧ E3 X = 9 ∧ E4 X = 7 ∧ oddEdges X = 16 ∧
    shapeDegree X hX h5 C z = -3 :=
  all_facts PD MD zD (T := TD) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## What Theorem 1 says about the three shapes, and false statements that are refuted -/

/-- a statement about all shapes and all general maps -/
def ForAll (S : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (_hall : (surf X hX h5).verts = X) (C : V5 → V4) (z : V4), General X C z →
    S X.card (missing X) (E3 X) (E4 X) (oddEdges X) (shapeDegree X hX h5 C z)

/-- Theorem 1, written once more with plain whole-number variables -/
theorem thm1 : ForAll fun V M e3 e4 od d =>
    12 * |d| ≤ 2 * V ^ 2 - 7 * V - M ∧ 64 * |d| ≤ 9 * V ^ 2 - 39 * V + 18 * M + 10 * e3 ∧
    64 * |d| ≤ 9 * V ^ 2 - 39 * V + 18 * M + 5 * od ∧ 32 * |d| ≤ 5 * V ^ 2 - 19 * V - 4 * M + od ∧
    144 * |d| ≤ 24 * V ^ 2 - 84 * V - 12 * M - 5 * e4 ∧ 192 * |d| ≤ 32 * V ^ 2 - 112 * V + 14 * M - 10 * e4 :=
  fun X hX h5 hall _ _ hC => theorem_1 hX h5 hall hC

lemma useA {S} (h : ForAll S) : S 7 1 6 10 10 2 := by
  obtain ⟨X, hX, h5, C, z, h1, h2, a, b, c, d, e, f⟩ := exA
  have := h X hX h5 h1 C z h2; rw [a, b, c, d, e, f] at this; exact_mod_cast this
lemma useB {S} (h : ForAll S) : S 7 0 7 7 14 3 := by
  obtain ⟨X, hX, h5, C, z, h1, h2, a, b, c, d, e, f⟩ := exB
  have := h X hX h5 h1 C z h2; rw [a, b, c, d, e, f] at this; exact_mod_cast this
lemma useD {S} (h : ForAll S) : S 8 0 9 7 16 (-3) := by
  obtain ⟨X, hX, h5, C, z, h1, h2, a, b, c, d, e, f⟩ := exD
  have := h X hX h5 h1 C z h2; rw [a, b, c, d, e, f] at this; exact_mod_cast this

/-- the six bounds at the three shapes -/
example := useA thm1
example := useB thm1
example := useD thm1

/-! Each bound with `2 |d|` in place of `|d|` is false. -/
theorem no_1 : ¬ ForAll fun V M _ _ _ d => 12 * (2 * |d|) ≤ 2 * V ^ 2 - 7 * V - M := fun h => absurd (useB h) (by decide)
theorem no_2 : ¬ ForAll fun V M e3 _ _ d => 64 * (2 * |d|) ≤ 9 * V ^ 2 - 39 * V + 18 * M + 10 * e3 := fun h => absurd (useD h) (by decide)
theorem no_3 : ¬ ForAll fun V M _ _ od d => 64 * (2 * |d|) ≤ 9 * V ^ 2 - 39 * V + 18 * M + 5 * od := fun h => absurd (useD h) (by decide)
theorem no_4 : ¬ ForAll fun V M _ _ od d => 32 * (2 * |d|) ≤ 5 * V ^ 2 - 19 * V - 4 * M + od := fun h => absurd (useD h) (by decide)
theorem no_5 : ¬ ForAll fun V M _ e4 _ d => 144 * (2 * |d|) ≤ 24 * V ^ 2 - 84 * V - 12 * M - 5 * e4 := fun h => absurd (useD h) (by decide)
theorem no_6 : ¬ ForAll fun V M _ e4 _ d => 192 * (2 * |d|) ≤ 32 * V ^ 2 - 112 * V + 14 * M - 10 * e4 := fun h => absurd (useD h) (by decide)
/-! Wrong signs of the terms with `E3` and `Odd` are noticed. -/
theorem no_2' : ¬ ForAll fun V M e3 _ _ d => 64 * |d| ≤ 9 * V ^ 2 - 39 * V + 18 * M - 10 * e3 := fun h => absurd (useD h) (by decide)
theorem no_3' : ¬ ForAll fun V M _ _ od d => 64 * |d| ≤ 9 * V ^ 2 - 39 * V + 18 * M - 5 * od := fun h => absurd (useD h) (by decide)
/-! Without an upper bound that depends on `V` at all: the degree is not always at most 2 (so the degree is not "always 0"). -/
theorem no_7 : ¬ ForAll fun _ _ _ _ _ d => |d| ≤ 2 := fun h => absurd (useD h) (by decide)

/-! ## The new definitions, unfolded: what they say word by word -/
example (X e : Finset V5) : e ∈ shapeEdges X ↔ e.card = 2 ∧ ∃ t, IsFacet X t ∧ e ⊆ t := by
  rw [mem_shapeEdges]; exact ⟨fun ⟨t, a, b, c⟩ => ⟨c, t, a, b⟩, fun ⟨c, t, a, b⟩ => ⟨t, a, b, c⟩⟩
example (X e : Finset V5) : edgeDeg X e = Set.ncard {t | IsFacet X t ∧ e ⊆ t} := by
  classical
  unfold edgeDeg
  rw [← Set.ncard_coe_finset]
  congr 1; ext t
  simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩
example (X : Finset V5) : missing X = Set.ncard {e | e ⊆ X ∧ e.card = 2 ∧ ¬ ∃ t, IsFacet X t ∧ e ⊆ t} := by
  classical
  unfold missing
  rw [← Set.ncard_coe_finset]
  congr 1; ext e
  rw [mem_coe, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun ⟨t, x, y⟩ => c ⟨t, x, y, b⟩⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun ⟨t, x, y, _⟩ => c ⟨t, x, y⟩⟩⟩

#print axioms exA
#print axioms exB
#print axioms exD
#print axioms thm1
#print axioms no_1
end Shapes.Check
