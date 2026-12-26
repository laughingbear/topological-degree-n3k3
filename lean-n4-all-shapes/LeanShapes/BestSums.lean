import Mathlib

/-!
# "These are the best sums" (Proposition 1.9 of Addendum 55)
For given numbers `V, M ≥ 0, E3, E4, Odd` a real number `d` satisfies the six inequalities of Proposition 1.8 with SOME `I` and `q`,
`0 ≤ I ≤ 3M`, `q ≥ 0`, exactly if it satisfies the six bounds (1) to (6).  So no other way to add the six inequalities can
give more.  (Pure calculation; nothing about shapes is used.)
The proof is shorter than in the text: take `I = 3M` and the largest `q` that (S) allows.
-/
namespace Shapes

/-- the six inequalities (S), (T), (Z), (O), (Fa), (Fb) with `E = V(V-1)/2 - M`, `F = E - V` -/
structure SixRows (V M E3 E4 Od d I q : ℝ) : Prop where
  S : 12 * d ≤ 4 * (V * (V - 1) / 2 - M - V) + I - V - 5 * q / 2
  T : 4 * d ≤ (V * (V - 1) / 2 - M) - 2 * V + I + E3 + q / 2
  Z : 4 * d ≤ (V * (V - 1) / 2 - M) - 2 * V + I + Od / 2 + q / 2
  O : 4 * d ≤ (V * (V - 1) / 2 - M) - 2 * V + Od / 2 + 5 * q / 2
  Fa : 12 * d ≤ 4 * (V * (V - 1) / 2 - M - V) + I - V - E4 + 7 * q / 2
  Fb : 12 * d ≤ 4 * (V * (V - 1) / 2 - M - V) + 2 * I - V - E4 + 3 * q / 2

/-- the six bounds of Theorem 1, for the number `d` -/
structure SixBounds (V M E3 E4 Od d : ℝ) : Prop where
  b1 : 12 * d ≤ 2 * V ^ 2 - 7 * V - M
  b2 : 64 * d ≤ 9 * V ^ 2 - 39 * V + 18 * M + 10 * E3
  b3 : 64 * d ≤ 9 * V ^ 2 - 39 * V + 18 * M + 5 * Od
  b4 : 32 * d ≤ 5 * V ^ 2 - 19 * V - 4 * M + Od
  b5 : 144 * d ≤ 24 * V ^ 2 - 84 * V - 12 * M - 5 * E4
  b6 : 192 * d ≤ 32 * V ^ 2 - 112 * V + 14 * M - 10 * E4

theorem best_sums {V M E3 E4 Od d : ℝ} (hM : 0 ≤ M) :
    (∃ I q, 0 ≤ I ∧ I ≤ 3 * M ∧ 0 ≤ q ∧ SixRows V M E3 E4 Od d I q) ↔ SixBounds V M E3 E4 Od d := by
  constructor
  · rintro ⟨I, q, h1, h2, h3, s, t, z, o, a, b⟩
    constructor <;> linarith
  · rintro ⟨b1, b2, b3, b4, b5, b6⟩
    refine ⟨3 * M, (2 / 5) * (4 * (V * (V - 1) / 2 - M - V) + 3 * M - V - 12 * d), by linarith, le_rfl, by linarith, ?_⟩
    constructor <;> linarith

end Shapes
