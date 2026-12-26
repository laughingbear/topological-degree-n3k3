import sys,re,ast
sys.path.insert(0,'/home/claude/new-ways/second/S14/py')
from shapes import *
out=['''import LeanShapes.S14Check

/-!
# The statements are not empty: three concrete shapes with maps of degree 2, 3, -3 (written by the reviewer, S14)
The coordinates and all expected numbers come from a separate Python program (py/shapes.py); here the Lean kernel confirms them
from the definitions.  Then: Theorem 1 with `2 |deg|` in place of `|deg|` is refuted for each of the six bounds, and so are
versions with a wrong sign.
-/
open Finset TwoPolygons Function

namespace Shapes.Check
set_option maxRecDepth 1000000
''']
want={'A2':'A','B':'B','D':'D'}
for l in open('/home/claude/new-ways/second/S14/py/pick.txt'):
    k=l.split()[0]
    if k not in want: continue
    N=ast.literal_eval(re.search(r'\{.*?\}',l).group(0)); P=ast.literal_eval(re.search(r'P= (.*) F=',l).group(1)); F=ast.literal_eval(re.search(r'F= (.*) map=',l).group(1)); C,z,d=ast.literal_eval(re.search(r'map= (.*)$',l).group(1))
    n=len(P); v=lambda a:'!['+', '.join(map(str,a))+']'; m=lambda A:'!['+', '.join(v(a) for a in A)+']'; w=want[k]
    out.append(f'''/-! ## Shape {w}: {N}, degree {d} -/
def P{w} : Fin {n} → Fin 5 → ℤ := {m(P)}
def T{w} : Finset (Q4 {n}) := {{{', '.join('('+', '.join(map(str,t))+')' for t,_ in F)}}}
def M{w} : Fin {n} → Fin 4 → ℤ := {m(C)}
def z{w} : Fin 4 → ℤ := {v(z)}

theorem ex{w} : ∃ (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (z : V4), (surf X hX h5).verts = X ∧
    General X C z ∧ X.card = {n} ∧ missing X = {N['M']} ∧ E3 X = {N['E3']} ∧ E4 X = {N['E4']} ∧ oddEdges X = {N['Odd']} ∧
    shapeDegree X hX h5 C z = {d} :=
  all_facts P{w} M{w} z{w} (T := T{w}) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
''')
out.append('''/-! ## What Theorem 1 says about the three shapes, and false statements that are refuted -/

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
  rw [← Set.ncard_coe_finset ((X.powersetCard 4).filter fun t => IsFacet X t ∧ e ⊆ t)] at *
  sorry_free
example (X : Finset V5) : missing X = Set.ncard {e | e ⊆ X ∧ e.card = 2 ∧ ¬ ∃ t, IsFacet X t ∧ e ⊆ t} := by
  sorry_free

#print axioms exA
#print axioms exB
#print axioms exD
#print axioms thm1
#print axioms no_1
end Shapes.Check''')
s='\n'.join(out)
s=s.replace('''  classical
  rw [← Set.ncard_coe_finset ((X.powersetCard 4).filter fun t => IsFacet X t ∧ e ⊆ t)] at *
  sorry_free''','''  classical
  unfold edgeDeg
  rw [← Set.ncard_coe_finset]
  congr 1; ext t
  simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩''')
s=s.replace('''  sorry_free''','''  classical
  unfold missing
  rw [← Set.ncard_coe_finset]
  congr 1; ext e
  rw [mem_coe, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun ⟨t, x, y⟩ => c ⟨t, x, y, b⟩⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun ⟨t, x, y, _⟩ => c ⟨t, x, y⟩⟩⟩''')
open('/home/claude/new-ways/second/S14/lean/route-1/LeanShapes/S14Tests.lean','w').write(s+'\n')
