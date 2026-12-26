import StraightSph.Coord

/-!
# P822, sections 3 to 5: stripes, the complex, its border, and that it is a straight sphere (Lemmas 2, 3, 4, 5)
-/
open Finset TwoPolygons

namespace Straight

/-- A STRIPE RULE: a number for every cell `(j,k)`, `j, k < n`, with the properties of Lemma 2 of the page. -/
structure Rule (S : Par) where
  st : ℕ → ℕ → ℤ
  /-- border between a cell and the next one on the right: same stripe, or far for both -/
  h1 : ∀ j k, j < S.n → k + 1 < S.n → st j k = st j (k + 1) ∨ ((j : ℤ) - k ≤ st j k ∧ st j (k + 1) ≤ (j : ℤ) - k - 1)
  /-- the same for a cell and the next one above -/
  h2 : ∀ j k, j + 1 < S.n → k < S.n → st j k = st (j + 1) k ∨ ((j : ℤ) - k ≤ st (j + 1) k ∧ st j k + 1 ≤ (j : ℤ) - k)
  /-- left and bottom side are far -/
  h3 : ∀ j, j < S.n → st j 0 ≤ j
  h4 : ∀ k, k < S.n → - (k : ℤ) ≤ st 0 k + 1
  /-- the near triangles of the right side form fans that begin at the diagonal of the stripe -/
  h5 : ∀ j, j < S.n → st j (S.n - 1) + 2 ≤ (j : ℤ) - (S.n - 1) → 1 ≤ j ∧ st (j - 1) (S.n - 1) = st j (S.n - 1)
  /-- top side: near only with equal numbers -/
  h6 : ∀ k, k < S.n → st (S.n - 1) k ≤ (S.n : ℤ) - 1 - k
  h7 : ∀ j k, j < S.n → k < S.n → 0 ≤ (S.n : ℤ) + st j k

abbrev T3 := V4 × V4 × V4

namespace Rule
variable {S : Par} (R : Rule S)

/-- near triangle on the right side -/
def nr (j : ℕ) : Prop := R.st j (S.n - 1) < (j : ℤ) - (S.n - 1)
/-- near triangle on the top side -/
def nt (k : ℕ) : Prop := ¬ R.st (S.n - 1) k < (S.n : ℤ) - 1 - k
/-- the near triangle `j` of the right side has the next / the one before in the same fan -/
def nx (j : ℕ) : Prop := j + 1 < S.n ∧ R.nr (j + 1) ∧ R.st j (S.n - 1) = R.st (j + 1) (S.n - 1)
def pv (j : ℕ) : Prop := 1 ≤ j ∧ R.nr (j - 1) ∧ R.st (j - 1) (S.n - 1) = R.st j (S.n - 1)

/-- the four sides of a cell are taken if they are on the border of the stripe and far -/
def cL (j k : ℕ) : Prop := k = 0 ∨ R.st j (k - 1) ≠ R.st j k
def cR (j k : ℕ) : Prop := (k + 1 < S.n ∧ R.st j k ≠ R.st j (k + 1)) ∨ (k + 1 = S.n ∧ ¬ R.nr j)
def cD (j k : ℕ) : Prop := j = 0 ∨ R.st (j - 1) k ≠ R.st j k
def cU (j k : ℕ) : Prop := (j + 1 < S.n ∧ R.st j k ≠ R.st (j + 1) k) ∨ (j + 1 = S.n ∧ ¬ R.nt k)

open Classical in
/-- `T`: every far border triangle of a stripe joined to the corner `A` of the stripe -/
noncomputable def cell (j k : ℕ) : Multiset T4 :=
  (if R.cL j k then {(S.A (R.st j k), S.B (j + 1), S.B j, S.C k)} else 0) + (if R.cR j k then {(S.A (R.st j k), S.B j, S.B (j + 1), S.C (k + 1))} else 0) +
  (if R.cD j k then {(S.A (R.st j k), S.C k, S.B j, S.C (k + 1))} else 0) + (if R.cU j k then {(S.A (R.st j k), S.B (j + 1), S.C k, S.C (k + 1))} else 0)
noncomputable def T : Multiset T4 := ∑ j ∈ range S.n, ∑ k ∈ range S.n, R.cell j k

open Classical in
/-- the border `G` of `T`, right side -/
noncomputable def gR (j : ℕ) : Multiset T3 :=
  if R.nr j then {(S.A (R.st j (S.n - 1)), S.B j, S.B (j + 1))} + (if R.nx j then 0 else {(S.A (R.st j (S.n - 1)), S.B (j + 1), S.C S.n)}) +
    (if R.pv j then 0 else {(S.A (R.st j (S.n - 1)), S.C S.n, S.B j)})
  else {(S.B j, S.B (j + 1), S.C S.n)}
open Classical in
/-- top side -/
noncomputable def gT (k : ℕ) : Multiset T3 :=
  if R.nt k then {(S.A (R.st (S.n - 1) k), S.C k, S.C (k + 1))} + {(S.A (R.st (S.n - 1) k), S.C (k + 1), S.B S.n)} + {(S.A (R.st (S.n - 1) k), S.B S.n, S.C k)}
  else {(S.B S.n, S.C k, S.C (k + 1))}
noncomputable def G : Multiset T3 :=
  ∑ j ∈ range S.n, {(S.B (j + 1), S.B j, S.C 0)} + ∑ k ∈ range S.n, {(S.C k, S.B 0, S.C (k + 1))} + ∑ j ∈ range S.n, R.gR j + ∑ k ∈ range S.n, R.gT k

/-- a border triangle joined to the closing corner -/
noncomputable def cap (S : Par) (g : T3) : T4 := (S.o, g.2.1, g.1, g.2.2)

/-- **the complex** -/
noncomputable def K : Multiset T4 := R.T + R.G.map (cap S)

end Rule

/-! ## Cancelling along a row -/

/-- values on the borders inside a stripe cancel -/
lemma row_sum (n : ℕ) (hn : 1 ≤ n) (s : ℕ → ℤ) (F : Prop) (x : ℕ → ℤ → ℤ) (cL cR : ℕ → Prop) (hL : ∀ k, cL k ↔ (k = 0 ∨ s (k - 1) ≠ s k))
    (hR : ∀ k, cR k ↔ ((k + 1 < n ∧ s k ≠ s (k + 1)) ∨ (k + 1 = n ∧ F))) [∀ k, Decidable (cL k)] [∀ k, Decidable (cR k)] [Decidable F] :
    ∑ k ∈ range n, ((if cR k then x (k + 1) (s k) else 0) - (if cL k then x k (s k) else 0)) =
      ∑ k ∈ range n, (x (k + 1) (s k) - x k (s k)) - (if F then 0 else x n (s (n - 1))) := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [sum_sub_distrib, sum_sub_distrib]
  have e1 : ∑ k ∈ range (N + 1), (if cR k then x (k + 1) (s k) else 0) =
      ∑ k ∈ range (N + 1), x (k + 1) (s k) - (∑ k ∈ range N, if s k = s (k + 1) then x (k + 1) (s (k + 1)) else 0) - (if F then 0 else x (N + 1) (s N)) := by
    rw [sum_range_succ, sum_range_succ]
    have : ∀ k ∈ range N, (if cR k then x (k + 1) (s k) else 0) =
        x (k + 1) (s k) - (if s k = s (k + 1) then x (k + 1) (s (k + 1)) else 0) := by
      intro k hk
      have hk := mem_range.mp hk
      by_cases e : s k = s (k + 1)
      · rw [ite_eq_right (by rw [hR]; rintro (h | h); exacts [h.2 e, by omega]), ite_eq_left e, e]; ring
      · rw [ite_eq_left ((hR k).mpr (Or.inl ⟨by omega, e⟩)), ite_eq_right e]; ring
    rw [sum_congr rfl this, sum_sub_distrib]
    by_cases hF : F
    · rw [ite_eq_left ((hR N).mpr (Or.inr ⟨rfl, hF⟩)), ite_eq_left hF]; ring
    · rw [ite_eq_right (by rw [hR]; rintro (h | h); exacts [by omega, hF h.2]), ite_eq_right hF]; ring
  have e2 : ∑ k ∈ range (N + 1), (if cL k then x k (s k) else 0) =
      ∑ k ∈ range (N + 1), x k (s k) - ∑ k ∈ range N, if s k = s (k + 1) then x (k + 1) (s (k + 1)) else 0 := by
    rw [sum_range_succ', sum_range_succ' (fun k => x k (s k))]
    have : ∀ k ∈ range N, (if cL (k + 1) then x (k + 1) (s (k + 1)) else 0) =
        x (k + 1) (s (k + 1)) - (if s k = s (k + 1) then x (k + 1) (s (k + 1)) else 0) := by
      intro k _
      by_cases e : s k = s (k + 1)
      · rw [ite_eq_right (by rw [hL, Nat.add_sub_cancel]; rintro (h | h); exacts [by omega, h e]), ite_eq_left e]; ring
      · rw [ite_eq_left ((hL (k + 1)).mpr (Or.inr (by rwa [Nat.add_sub_cancel]))), ite_eq_right e]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ite_eq_left ((hL 0).mpr (Or.inl rfl))]; ring
  rw [e1, e2, Nat.add_sub_cancel]; ring

/-- the same inside the fans of near triangles -/
lemma fan_sum (n : ℕ) (s : ℕ → ℤ) (N : ℕ → Prop) (w : ℕ → ℤ → ℤ) [∀ j, Decidable (N j)] [∀ j, Decidable (j + 1 < n ∧ N (j + 1) ∧ s j = s (j + 1))]
    [∀ j, Decidable (1 ≤ j ∧ N (j - 1) ∧ s (j - 1) = s j)] :
    ∑ j ∈ range n, (if N j then w (j + 1) (s j) - w j (s j) else 0) =
      ∑ j ∈ range n, (if N j then (if j + 1 < n ∧ N (j + 1) ∧ s j = s (j + 1) then 0 else w (j + 1) (s j)) - (if 1 ≤ j ∧ N (j - 1) ∧ s (j - 1) = s j then 0 else w j (s j)) else 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let c : ℕ → ℤ := fun j => if N j ∧ N (j + 1) ∧ s j = s (j + 1) then w (j + 1) (s (j + 1)) else 0
  have e : ∀ j ∈ range (m + 1), (if N j then (if j + 1 < m + 1 ∧ N (j + 1) ∧ s j = s (j + 1) then 0 else w (j + 1) (s j)) - (if 1 ≤ j ∧ N (j - 1) ∧ s (j - 1) = s j then 0 else w j (s j)) else 0) =
      (if N j then w (j + 1) (s j) - w j (s j) else 0) - ((if j < m then c j else 0) - (if 1 ≤ j then c (j - 1) else 0)) := by
    intro j hj
    have hj := mem_range.mp hj
    have a : (if j < m then c j else 0) = if N j then (if j + 1 < m + 1 ∧ N (j + 1) ∧ s j = s (j + 1) then w (j + 1) (s j) else 0) else 0 := by
      simp only [c]
      by_cases h1 : N j <;> by_cases h2 : j < m <;> by_cases h3 : N (j + 1) ∧ s j = s (j + 1)
      · rw [ite_eq_left h2, ite_eq_left ⟨h1, h3⟩, ite_eq_left h1, ite_eq_left ⟨by omega, h3⟩, h3.2]
      · rw [ite_eq_left h2, ite_eq_right fun q => h3 q.2, ite_eq_left h1, ite_eq_right fun q => h3 q.2]
      · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_right fun q => h2 (by omega)]
      · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_right fun q => h2 (by omega)]
      · rw [ite_eq_left h2, ite_eq_right fun q => h1 q.1, ite_eq_right h1]
      · rw [ite_eq_left h2, ite_eq_right fun q => h1 q.1, ite_eq_right h1]
      · rw [ite_eq_right h2, ite_eq_right h1]
      · rw [ite_eq_right h2, ite_eq_right h1]
    have b : (if 1 ≤ j then c (j - 1) else 0) = if N j then (if 1 ≤ j ∧ N (j - 1) ∧ s (j - 1) = s j then w j (s j) else 0) else 0 := by
      by_cases h2 : 1 ≤ j
      · simp only [c, show j - 1 + 1 = j by omega]
        by_cases h1 : N j <;> by_cases h3 : N (j - 1) ∧ s (j - 1) = s j
        · rw [ite_eq_left h2, ite_eq_left ⟨h3.1, h1, h3.2⟩, ite_eq_left h1, ite_eq_left ⟨h2, h3⟩]
        · rw [ite_eq_left h2, ite_eq_right fun q => h3 ⟨q.1, q.2.2⟩, ite_eq_left h1, ite_eq_right fun q => h3 q.2]
        · rw [ite_eq_left h2, ite_eq_right fun q => h1 q.2.1, ite_eq_right h1]
        · rw [ite_eq_left h2, ite_eq_right fun q => h1 q.2.1, ite_eq_right h1]
      · rw [ite_eq_right h2]
        by_cases h1 : N j
        · rw [ite_eq_left h1, ite_eq_right fun q => h2 q.1]
        · rw [ite_eq_right h1]
    rw [a, b]
    split_ifs <;> ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib]
  have z : ∑ j ∈ range (m + 1), (if j < m then c j else 0) = ∑ j ∈ range (m + 1), (if 1 ≤ j then c (j - 1) else 0) := by
    rw [sum_range_succ, sum_range_succ']
    rw [ite_eq_right (lt_irrefl _), ite_eq_right (by omega)]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_range.mp hj), ite_eq_left (by omega), Nat.add_sub_cancel]
  rw [z]; ring

lemma fan_sum' (n : ℕ) (s : ℕ → ℤ) (N nx pv : ℕ → Prop) (w : ℕ → ℤ → ℤ) (h1 : ∀ j, nx j ↔ (j + 1 < n ∧ N (j + 1) ∧ s j = s (j + 1))) (h2 : ∀ j, pv j ↔ (1 ≤ j ∧ N (j - 1) ∧ s (j - 1) = s j))
    [∀ j, Decidable (N j)] [∀ j, Decidable (nx j)] [∀ j, Decidable (pv j)] :
    ∑ j ∈ range n, (if N j then w (j + 1) (s j) - w j (s j) else 0) =
      ∑ j ∈ range n, (if N j then (if nx j then 0 else w (j + 1) (s j)) - (if pv j then 0 else w j (s j)) else 0) := by
  classical
  rw [fan_sum n s N w]
  refine sum_congr rfl fun j _ => ?_
  simp only [h1, h2]

/-! ## The border of `T` is `G` -/
namespace Rule
variable {S : Par} (R : Rule S)

/-- tests on triangles -/
def ap (φ : V4 → V4 → V4 → ℤ) (g : T3) : ℤ := φ g.1 g.2.1 g.2.2

lemma sum_ite_single {α : Type*} (f : α → ℤ) (c : Prop) [Decidable c] (a : α) : ((if c then ({a} : Multiset α) else 0).map f).sum = if c then f a else 0 := by
  split_ifs <;> simp

lemma map_sum' {α : Type*} (f : α → ℤ) (s : Finset ℕ) (m : ℕ → Multiset α) : ((∑ i ∈ s, m i).map f).sum = ∑ i ∈ s, ((m i).map f).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]

/-- **The border of `T`** (section 4 of the page) -/
theorem border {φ : V4 → V4 → V4 → ℤ} (hφ : Alt φ) : (R.T.map (bd φ)).sum = (R.G.map (ap φ)).sum := by
  classical
  have n1 : 1 ≤ S.n := by have := S.hn; omega
  let h : ℤ → V4 → V4 → V4 → ℤ := fun i x y w => bd φ (S.A i, x, y, w)
  -- `h = φ - ∂ψ`
  let ψ : ℤ → V4 → V4 → ℤ := fun i x y => φ (S.A i) x y
  have hh : ∀ i x y w, h i x y w = φ x y w - (ψ i y w - ψ i x w + ψ i x y) := fun i x y w => by simp only [h, ψ, bd]; ring
  have cellsum : ∀ j k, ((R.cell j k).map (bd φ)).sum =
      ((if R.cR j k then h (R.st j k) (S.B j) (S.B (j + 1)) (S.C (k + 1)) else 0) - (if R.cL j k then h (R.st j k) (S.B j) (S.B (j + 1)) (S.C k) else 0)) +
      ((if R.cU j k then h (R.st j k) (S.B (j + 1)) (S.C k) (S.C (k + 1)) else 0) - (if R.cD j k then h (R.st j k) (S.B j) (S.C k) (S.C (k + 1)) else 0)) := by
    intro j k
    unfold cell
    simp only [Multiset.map_add, Multiset.sum_add, sum_ite_single]
    have a1 : bd φ (S.A (R.st j k), S.B (j + 1), S.B j, S.C k) = - h (R.st j k) (S.B j) (S.B (j + 1)) (S.C k) := by
      simp only [h, bd]; rw [hφ.s12 (S.B j) (S.B (j + 1)), hφ.s23 _ (S.B j) (S.B (j + 1))]; ring
    have a2 : bd φ (S.A (R.st j k), S.C k, S.B j, S.C (k + 1)) = - h (R.st j k) (S.B j) (S.C k) (S.C (k + 1)) := by
      simp only [h, bd]; rw [hφ.s12 (S.B j) (S.C k), hφ.s23 _ (S.B j) (S.C k)]; ring
    rw [a1, a2]
    split_ifs <;> simp only [h, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;> ring
  unfold T
  rw [map_sum', sum_congr rfl fun j _ => map_sum' _ _ _]
  simp only [cellsum, sum_add_distrib]
  -- rows
  have rows : ∀ j, ∑ k ∈ range S.n, ((if R.cR j k then h (R.st j k) (S.B j) (S.B (j + 1)) (S.C (k + 1)) else 0) - (if R.cL j k then h (R.st j k) (S.B j) (S.B (j + 1)) (S.C k) else 0)) =
      ∑ k ∈ range S.n, (h (R.st j k) (S.B j) (S.B (j + 1)) (S.C (k + 1)) - h (R.st j k) (S.B j) (S.B (j + 1)) (S.C k)) -
        (if ¬ R.nr j then 0 else h (R.st j (S.n - 1)) (S.B j) (S.B (j + 1)) (S.C S.n)) := fun j =>
    row_sum S.n n1 (fun k => R.st j k) (¬ R.nr j) (fun k i => h i (S.B j) (S.B (j + 1)) (S.C k)) (fun k => R.cL j k) (fun k => R.cR j k) (fun _ => Iff.rfl) fun _ => Iff.rfl
  have cols : ∀ k, ∑ j ∈ range S.n, ((if R.cU j k then h (R.st j k) (S.B (j + 1)) (S.C k) (S.C (k + 1)) else 0) - (if R.cD j k then h (R.st j k) (S.B j) (S.C k) (S.C (k + 1)) else 0)) =
      ∑ j ∈ range S.n, (h (R.st j k) (S.B (j + 1)) (S.C k) (S.C (k + 1)) - h (R.st j k) (S.B j) (S.C k) (S.C (k + 1))) -
        (if ¬ R.nt k then 0 else h (R.st (S.n - 1) k) (S.B S.n) (S.C k) (S.C (k + 1))) := fun k =>
    row_sum S.n n1 (fun j => R.st j k) (¬ R.nt k) (fun j i => h i (S.B j) (S.C k) (S.C (k + 1))) (fun j => R.cD j k) (fun j => R.cU j k) (fun _ => Iff.rfl) fun _ => Iff.rfl
  rw [sum_congr rfl fun j _ => rows j, sum_comm (f := fun j k => (if R.cU j k then _ else 0) - _), sum_congr rfl fun k _ => cols k, sum_sub_distrib, sum_sub_distrib,
    sum_comm (f := fun k j => h (R.st j k) (S.B (j + 1)) (S.C k) (S.C (k + 1)) - h (R.st j k) (S.B j) (S.C k) (S.C (k + 1)))]
  -- in every cell the `ψ` terms cancel
  have tel : ∑ j ∈ range S.n, ∑ k ∈ range S.n, (h (R.st j k) (S.B j) (S.B (j + 1)) (S.C (k + 1)) - h (R.st j k) (S.B j) (S.B (j + 1)) (S.C k)) +
      ∑ j ∈ range S.n, ∑ k ∈ range S.n, (h (R.st j k) (S.B (j + 1)) (S.C k) (S.C (k + 1)) - h (R.st j k) (S.B j) (S.C k) (S.C (k + 1))) =
      ∑ j ∈ range S.n, (φ (S.B j) (S.B (j + 1)) (S.C S.n) - φ (S.B j) (S.B (j + 1)) (S.C 0)) + ∑ k ∈ range S.n, (φ (S.B S.n) (S.C k) (S.C (k + 1)) - φ (S.B 0) (S.C k) (S.C (k + 1))) := by
    have e1 : ∀ j, φ (S.B j) (S.B (j + 1)) (S.C S.n) - φ (S.B j) (S.B (j + 1)) (S.C 0) = ∑ k ∈ range S.n, (φ (S.B j) (S.B (j + 1)) (S.C (k + 1)) - φ (S.B j) (S.B (j + 1)) (S.C k)) :=
      fun j => (sum_range_sub (fun k => φ (S.B j) (S.B (j + 1)) (S.C k)) S.n).symm
    have e2 : ∀ k, φ (S.B S.n) (S.C k) (S.C (k + 1)) - φ (S.B 0) (S.C k) (S.C (k + 1)) = ∑ j ∈ range S.n, (φ (S.B (j + 1)) (S.C k) (S.C (k + 1)) - φ (S.B j) (S.C k) (S.C (k + 1))) :=
      fun k => (sum_range_sub (fun j => φ (S.B j) (S.C k) (S.C (k + 1))) S.n).symm
    rw [sum_congr rfl fun j _ => e1 j, sum_congr rfl fun k _ => e2 k, sum_comm (f := fun k j => φ (S.B (j + 1)) (S.C k) (S.C (k + 1)) - φ (S.B j) (S.C k) (S.C (k + 1))),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [hh]; ring
  -- the right side
  have right : ∑ j ∈ range S.n, ((R.gR j).map (ap φ)).sum = ∑ j ∈ range S.n, φ (S.B j) (S.B (j + 1)) (S.C S.n) -
      ∑ j ∈ range S.n, (if ¬ R.nr j then 0 else h (R.st j (S.n - 1)) (S.B j) (S.B (j + 1)) (S.C S.n)) := by
    have f := fan_sum' S.n (fun j => R.st j (S.n - 1)) R.nr R.nx R.pv (fun j i => ψ i (S.B j) (S.C S.n)) (fun _ => Iff.rfl) fun _ => Iff.rfl
    have g : ∀ j ∈ range S.n, ((R.gR j).map (ap φ)).sum = φ (S.B j) (S.B (j + 1)) (S.C S.n) - (if ¬ R.nr j then 0 else h (R.st j (S.n - 1)) (S.B j) (S.B (j + 1)) (S.C S.n)) -
        (if R.nr j then ψ (R.st j (S.n - 1)) (S.B (j + 1)) (S.C S.n) - ψ (R.st j (S.n - 1)) (S.B j) (S.C S.n) else 0) +
        (if R.nr j then (if R.nx j then 0 else ψ (R.st j (S.n - 1)) (S.B (j + 1)) (S.C S.n)) - (if R.pv j then 0 else ψ (R.st j (S.n - 1)) (S.B j) (S.C S.n)) else 0) := by
      intro j _
      unfold gR
      by_cases hj : R.nr j
      · simp only [hj, ite_true, not_true_eq_false, ite_false, hh]
        have e : φ (S.A (R.st j (S.n - 1))) (S.C S.n) (S.B j) = - ψ (R.st j (S.n - 1)) (S.B j) (S.C S.n) := hφ.s23 _ _ _
        by_cases a : R.nx j <;> by_cases b : R.pv j <;> simp only [a, b, ite_true, ite_false, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero, ap, e] <;>
          simp only [ψ] <;> ring
      · simp [hj, ap]
    rw [sum_congr rfl g, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, f]; ring
  have top : ∑ k ∈ range S.n, ((R.gT k).map (ap φ)).sum = ∑ k ∈ range S.n, φ (S.B S.n) (S.C k) (S.C (k + 1)) -
      ∑ k ∈ range S.n, (if ¬ R.nt k then 0 else h (R.st (S.n - 1) k) (S.B S.n) (S.C k) (S.C (k + 1))) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold gT
    by_cases hk : R.nt k
    · have e : φ (S.A (R.st (S.n - 1) k)) (S.C (k + 1)) (S.B S.n) = - ψ (R.st (S.n - 1) k) (S.B S.n) (S.C (k + 1)) := hφ.s23 _ _ _
      simp only [hk, ite_true, not_true_eq_false, ite_false, hh, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton, ap, e]
      simp only [ψ]; ring
    · simp [hk, ap]
  unfold G
  simp only [Multiset.map_add, Multiset.sum_add]
  rw [map_sum', map_sum', map_sum', map_sum', right, top]
  have l : ∑ j ∈ range S.n, ((({(S.B (j + 1), S.B j, S.C 0)} : Multiset T3)).map (ap φ)).sum = - ∑ j ∈ range S.n, φ (S.B j) (S.B (j + 1)) (S.C 0) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by simp [ap, hφ.s12 (S.B j)]
  have b : ∑ k ∈ range S.n, ((({(S.C k, S.B 0, S.C (k + 1))} : Multiset T3)).map (ap φ)).sum = - ∑ k ∈ range S.n, φ (S.B 0) (S.C k) (S.C (k + 1)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by simp [ap, hφ.s12 (S.B 0)]
  rw [l, b]
  rw [sum_sub_distrib, sum_sub_distrib] at tel
  linear_combination tel

/-- **the complex has no border** -/
theorem closed : Closed R.K := by
  intro φ hφ
  let χ : V4 → V4 → V4 → ℤ := fun x y w => φ S.o y w - φ S.o x w + φ S.o x y
  have hχ : Alt χ := ⟨fun a b c => by simp only [χ]; rw [hφ.s23 S.o a b]; ring, fun a b c => by simp only [χ]; rw [hφ.s23 S.o b c]; ring⟩
  have z : (R.G.map (ap χ)).sum = 0 := by
    rw [← R.border hχ]
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hy
    simp only [bd, χ]; ring
  unfold K
  rw [Multiset.map_add, Multiset.sum_add, R.border hφ, Multiset.map_map]
  have e : (R.G.map (bd φ ∘ cap S)).sum = (R.G.map fun g => ap χ g - ap φ g).sum := by
    congr 1
    refine Multiset.map_congr rfl fun g _ => ?_
    simp only [Function.comp, bd, cap, ap, χ]
    rw [hφ.s12 g.1 g.2.1, hφ.s23 S.o g.1 g.2.1]; ring
  rw [e, Multiset.sum_map_sub, z]; ring

end Rule
end Straight
