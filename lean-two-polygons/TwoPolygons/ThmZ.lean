import TwoPolygons.Zig
/-! # Theorem Z, ladder form -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace TwoPolygons
open Finset
variable {I : Type} [Fintype I] {M : ℕ} {u q ν : ℕ → V4} {z : V4} {p p' : I → V4}

noncomputable def cr (ν p p' : V4) : ℤ := if sd ν p = sd ν p' then 0 else 1
noncomputable def po (ν x y p p' : V4) (b : Bool) : ℤ := if sd ν p = sd ν p' then 0 else if (nb x y p p' ^^ b) then 0 else 1

lemma cr_nonneg (ν p p' : V4) : 0 ≤ cr ν p p' := by unfold cr; split <;> norm_num

lemma wt_eq (p p' : V4) (k : ℕ) : wt M u ν p p' k = cr (ν k) p p' + po (ν k) (u (k - 1)) (u (sc M k)) p p' (decide (k % 2 = 1)) := by
  unfold wt cr po; split
  · simp
  · split <;> norm_num

/-- the four-fold sum over the two signs -/
def four (F : Bool → Bool → ℤ) : ℤ := F false false + F false true + F true false + F true true

lemma four_nd1 (F : V4 → ℤ) (m : ℕ) : four (fun s t => F (nd q s t m)) = 2 * (F (sm false (q m)) + F (sm true (q m))) := by
  unfold four nd; split <;> ring

lemma four_nd2 (F : V4 → V4 → ℤ) (m : ℕ) : four (fun s t => F (nd q s t m) (nd q s t (m + 1))) =
    F (sm false (q m)) (sm false (q (m + 1))) + F (sm false (q m)) (sm true (q (m + 1)))
    + F (sm true (q m)) (sm false (q (m + 1))) + F (sm true (q m)) (sm true (q (m + 1))) := by
  unfold four nd
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h' : ¬ ((m + 1) % 2 = 0) := by omega
    simp [h, h']
  · have h' : (m + 1) % 2 = 0 := by omega
    have h'' : ¬ (m % 2 = 0) := by omega
    simp [h', h'']; ring

lemma four_A (L : Ladder M u q ν z p p') {k : ℕ} (hk : k < M + 3) :
    four (fun s t => (-1 : ℤ) ^ k * Gt p p' (u (k - 1)) (u (sc M k)) (nd q s t (k - 2)))
      ≤ 2 * ∑ i, po (ν k) (u (k - 1)) (u (sc M k)) (p i) (p' i) (decide (k % 2 = 1)) := by
  rw [four_nd1 (fun x => (-1 : ℤ) ^ k * Gt p p' (u (k - 1)) (u (sc M k)) x), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold Gt
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have G := (L.hA k hk i).f234
  have b := boundA G
  have c := side_iff G.h1 G.h2 (L.o1 k hk) (L.o2 k hk) (L.qk k hk) (L.hp k hk i) (L.hp' k hk i)
  simp only [c] at b
  unfold po
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have e : (-1 : ℤ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr h)
    have := b.1
    rw [e, one_mul]
    simpa [h] using this
  · have e : (-1 : ℤ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr h)
    have := b.2
    rw [e, neg_one_mul]
    refine this.trans (le_of_eq ?_)
    cases nb (u (k - 1)) (u (sc M k)) (p i) (p' i) <;> simp [h]

lemma four_B {x y w v : V4} (h : ∀ i, Gen5 x y w (p i) (p' i)) (hx : dot v x = 0) (hy : dot v y = 0) (hw : dot v w = 0)
    (hp : ∀ i, dot v (p i) ≠ 0) (hp' : ∀ i, dot v (p' i) ≠ 0) :
    |Gt p p' (sm false x) y (sm false w) + Gt p p' (sm false x) y (sm true w) + Gt p p' (sm true x) y (sm false w)
      + Gt p p' (sm true x) y (sm true w)| ≤ ∑ i, cr v (p i) (p' i) := by
  unfold Gt
  simp only [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have b := boundB (h i)
  simp only [side_iff (h i).h1 (h i).h2 hx hy hw (hp i) (hp' i)] at b
  exact b

/-- **Theorem Z** (ladder form), multiplied by 2 -/
theorem Ladder.bound (L : Ladder M u q ν z p p') (hc : Closed p p') :
    2 * ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * Gt p p' z (u (k - 1)) (u (sc M k))
      ≤ ∑ k ∈ range (M + 3), ∑ i, wt M u ν (p i) (p' i) k := by
  set W := ∑ k ∈ range (M + 3), (-1 : ℤ) ^ k * Gt p p' z (u (k - 1)) (u (sc M k)) with hW
  have F := L.fill hc
  let A : Bool → Bool → ℕ → ℤ := fun s t k => (-1 : ℤ) ^ k * Gt p p' (u (k - 1)) (u (sc M k)) (nd q s t (k - 2))
  let B : Bool → Bool → ℕ → ℤ := fun s t m => Gt p p' (nd q s t m) (u (m + 3)) (nd q s t (m + 1))
  let B' : Bool → Bool → ℕ → ℤ := fun s t m => Gt p p' (nd q s t m) (u (m + 2)) (nd q s t (m + 1))
  have e4 : 4 * W = ∑ k ∈ range (M + 3), four (fun s t => A s t k)
      + ∑ m ∈ range M, (-1 : ℤ) ^ m * (four (fun s t => B s t m) - four (fun s t => B' s t m)) := by
    have h1 : ∑ k ∈ range (M + 3), four (fun s t => A s t k) = four (fun s t => ∑ k ∈ range (M + 3), A s t k) := by
      unfold four; simp only [Finset.sum_add_distrib]
    have h2 : ∑ m ∈ range M, (-1 : ℤ) ^ m * (four (fun s t => B s t m) - four (fun s t => B' s t m))
        = four (fun s t => ∑ m ∈ range M, (-1 : ℤ) ^ m * (B s t m - B' s t m)) := by
      unfold four; simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h1, h2]
    have := F false false; have := F false true; have := F true false; have := F true true
    unfold four; simp only [A, B, B']; linarith
  have bA : ∑ k ∈ range (M + 3), four (fun s t => A s t k)
      ≤ ∑ k ∈ range (M + 3), 2 * ∑ i, po (ν k) (u (k - 1)) (u (sc M k)) (p i) (p' i) (decide (k % 2 = 1)) :=
    Finset.sum_le_sum fun k hk => four_A L (Finset.mem_range.mp hk)
  let C : ℕ → ℤ := fun k => ∑ i, cr (ν k) (p i) (p' i)
  have C0 : ∀ k, 0 ≤ C k := fun k => Finset.sum_nonneg fun i _ => cr_nonneg _ _ _
  have bB : ∑ m ∈ range M, (-1 : ℤ) ^ m * (four (fun s t => B s t m) - four (fun s t => B' s t m))
      ≤ ∑ m ∈ range M, (C (m + 2) + C (m + 1)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm := Finset.mem_range.mp hm
    have s1 : sc M (m + 2) = m + 3 := by unfold sc; omega
    have s2 : sc M (m + 1) = m + 2 := by unfold sc; omega
    have x1 : |four (fun s t => B s t m)| ≤ C (m + 2) := by
      simp only [B]
      rw [four_nd2 (fun x y => Gt p p' x (u (m + 3)) y)]
      exact four_B (fun i => (L.hB m hm i).f234) (L.q2 m (by omega)) (by have := L.o2 (m + 2) (by omega); rwa [s1] at this)
        (L.q1 (m + 1) (by omega)) (L.hp _ (by omega)) (L.hp' _ (by omega))
    have x2 : |four (fun s t => B' s t m)| ≤ C (m + 1) := by
      simp only [B']
      rw [four_nd2 (fun x y => Gt p p' x (u (m + 2)) y)]
      exact four_B (fun i => (L.hB' m hm i).f234) (L.q1 m (by omega)) (by have := L.o2 (m + 1) (by omega); rwa [s2] at this)
        (L.q0 (m + 1) (by omega)) (L.hp _ (by omega)) (L.hp' _ (by omega))
    have a1 := abs_le.mp x1
    have a2 := abs_le.mp x2
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have bC : ∑ m ∈ range M, (C (m + 2) + C (m + 1)) ≤ 2 * ∑ k ∈ range (M + 3), C k := by
    rw [Finset.sum_add_distrib]
    have c1 : ∑ m ∈ range M, C (m + 1) ≤ ∑ k ∈ range (M + 3), C k := by
      calc ∑ m ∈ range M, C (m + 1) ≤ ∑ m ∈ range (M + 1), C m := by
            rw [Finset.sum_range_succ' C M]; linarith [C0 0]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => C0 k
    have c2 : ∑ m ∈ range M, C (m + 2) ≤ ∑ k ∈ range (M + 3), C k := by
      calc ∑ m ∈ range M, C (m + 2) ≤ ∑ m ∈ range (M + 2), C m := by
            rw [Finset.sum_range_succ' C (M + 1), Finset.sum_range_succ' (fun k => C (k + 1)) M]; linarith [C0 0, C0 1]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => C0 k
    linarith
  have e5 : ∑ k ∈ range (M + 3), ∑ i, wt M u ν (p i) (p' i) k = ∑ k ∈ range (M + 3), C k
      + ∑ k ∈ range (M + 3), ∑ i, po (ν k) (u (k - 1)) (u (sc M k)) (p i) (p' i) (decide (k % 2 = 1)) := by
    simp only [wt_eq, Finset.sum_add_distrib, C]
  rw [← Finset.mul_sum] at bA
  rw [e5]; linarith

end TwoPolygons
