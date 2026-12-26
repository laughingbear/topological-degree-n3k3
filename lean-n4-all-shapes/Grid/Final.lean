import Grid.Points
import Grid.HJ

/-!
# The grid theorem
-/
open Finset
open TwoPolygons hiding sg
set_option maxRecDepth 100000
namespace Shapes.Grid

/-! ## Numbers with digits in base 5 -/

/-- digits between -2 and 2 in base 5 are determined by the number -/
lemma digits : ∀ {n : ℕ} (c : Fin n → ℤ), (∀ i, |c i| ≤ 2) → ∑ i, c i * 5 ^ (i : ℕ) = 0 → ∀ i, c i = 0
  | 0, _, _, _ => fun i => i.elim0
  | n + 1, c, h, e => by
    rw [Fin.sum_univ_succ] at e
    have e1 : ∑ i : Fin n, c i.succ * 5 ^ ((i.succ : Fin (n + 1)) : ℕ) = 5 * ∑ i : Fin n, c i.succ * 5 ^ (i : ℕ) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [e1] at e
    simp only [Fin.val_zero, pow_zero, mul_one] at e
    have h0 := abs_le.mp (h 0)
    have c0 : c 0 = 0 := by omega
    have := digits (fun i => c i.succ) (fun i => h _) (by omega)
    exact Fin.cases c0 this

section words
variable {ι : Type} [Fintype ι]

abbrev Let := Bool × Bool

/-- place value of a position -/
noncomputable def pv (x : ι) : ℕ := 5 ^ (Fintype.equivFin ι x : ℕ)

lemma pv_digits (c : ι → ℤ) (h : ∀ i, |c i| ≤ 2) (e : ∑ i, c i * (pv i : ℤ) = 0) (i : ι) : c i = 0 := by
  have := digits (fun j => c ((Fintype.equivFin ι).symm j)) (fun j => h _) (by
    rw [← e, ← (Fintype.equivFin ι).symm.sum_comp]
    exact sum_congr rfl fun j _ => by simp [pv]) (Fintype.equivFin ι i)
  simpa using this

/-- row, column and step of a word with one symbol -/
noncomputable def rowV (V : ι → Option Let) : ℕ := ∑ x, pv x * (V x).elim 0 fun s => s.1.toNat
noncomputable def colV (V : ι → Option Let) : ℕ := ∑ x, pv x * (V x).elim 0 fun s => s.2.toNat
noncomputable def stepV (V : ι → Option Let) : ℕ := ∑ x, pv x * (V x).elim 1 fun _ => 0

noncomputable def J0 (W : ι → Let ⊕ Bool) : ℕ := ∑ x, pv x * Sum.elim (fun s => s.1.toNat) (fun _ => 0) (W x)
noncomputable def K0 (W : ι → Let ⊕ Bool) : ℕ := ∑ x, pv x * Sum.elim (fun s => s.2.toNat) (fun _ => 0) (W x)
noncomputable def dd (W : ι → Let ⊕ Bool) (b : Bool) : ℕ := ∑ x, pv x * Sum.elim (fun _ => 0) (fun b' => if b' = b then 1 else 0) (W x)

lemma w1 (W : ι → Let ⊕ Bool) (s : Let) : rowV (sub W (two none (some s))) = J0 W + s.1.toNat * dd W true ∧
    colV (sub W (two none (some s))) = K0 W + s.2.toNat * dd W true ∧ stepV (sub W (two none (some s))) = dd W false := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowV, colV, stepV, J0, K0, dd, mul_sum, ← sum_add_distrib] <;> refine sum_congr rfl fun x _ => ?_ <;> simp only [sub] <;>
    rcases W x with u | (_ | _) <;> simp [two] <;> ring

lemma w2 (W : ι → Let ⊕ Bool) (s : Let) : rowV (sub W (two (some s) none)) = J0 W + s.1.toNat * dd W false ∧
    colV (sub W (two (some s) none)) = K0 W + s.2.toNat * dd W false ∧ stepV (sub W (two (some s) none)) = dd W true := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [rowV, colV, stepV, J0, K0, dd, mul_sum, ← sum_add_distrib] <;> refine sum_congr rfl fun x _ => ?_ <;> simp only [sub] <;>
    rcases W x with u | (_ | _) <;> simp [two] <;> ring

lemma small (W : ι → Let ⊕ Bool) : J0 W + dd W false + dd W true ≤ ∑ x : ι, pv x ∧ K0 W + dd W false + dd W true ≤ ∑ x : ι, pv x := by
  constructor <;> simp only [J0, K0, dd, ← sum_add_distrib] <;> refine sum_le_sum fun x _ => ?_ <;> rcases W x with ⟨(_ | _), (_ | _)⟩ | (_ | _) <;> simp

/-- the two steps are positive, and none is once or twice the other -/
lemma steps (W : ι → Let ⊕ Bool) (h : ∀ b, ∃ x, W x = Sum.inr b) {f g : ℤ} (hf : |f| ≤ 2) (hg : |g| ≤ 2) (e : f * dd W false + g * dd W true = 0) : f = 0 ∧ g = 0 := by
  have := pv_digits (fun x => Sum.elim (fun _ => 0) (fun b => cond b g f) (W x)) (fun x => by rcases W x with u | (_ | _) <;> simp [hf, hg]) (by
    refine Eq.trans ?_ e
    simp only [dd]; push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases W x with u | (_ | _) <;> simp)
  obtain ⟨x, hx⟩ := h false
  obtain ⟨y, hy⟩ := h true
  have a := this x
  have b := this y
  rw [hx] at a; rw [hy] at b
  exact ⟨a, b⟩

/-- the seven points of a window -/
def winP (m r s d : ℕ) : List ℕ := [r + m - s - d, r + m - s, r + m - s + d, 2 * m + r, 2 * m + r + d, 3 * m + s, 3 * m + s + d]

end words

/-- the 17 points of a word with two symbols -/
def rho (m J K d e : ℕ) : List ℕ := [2 * m + J, 2 * m + J + d, 2 * m + J + e, 2 * m + J + d + e, 3 * m + K, 3 * m + K + d, 3 * m + K + e, 3 * m + K + d + e,
  J + m - K - d - e, J + m - K - e, J + m - K + d - e, J + m - K - d, J + m - K, J + m - K + d, J + m - K - d + e, J + m - K + e, J + m - K + d + e]

theorem grid_theorem : GridTheorem := by
  classical
  obtain ⟨ι, _, hH⟩ := lemmaH Let ((Fin 4 → Fin 7) → Bool)
  set m : ℕ := 2 + ∑ x : ι, pv x with hm
  refine ⟨3 * m, fun a b c F => ?_⟩
  obtain ⟨Q, G4, hQ⟩ := general F (by omega)
  obtain ⟨W, hW, col, hc⟩ := hH fun V q => decide (0 < D (Q (ph (winP m (rowV V) (colV V) (stepV V)) (q 0))) (Q (ph (winP m (rowV V) (colV V) (stepV V)) (q 1)))
    (Q (ph (winP m (rowV V) (colV V) (stepV V)) (q 2))) (Q (ph (winP m (rowV V) (colV V) (stepV V)) (q 3))))
  obtain ⟨s1, s2⟩ := small W
  have st := fun f g hf hg => steps W hW (f := f) (g := g) hf hg
  set J := J0 W with hJ
  set K := K0 W with hK
  set d := dd W false with hd
  set e := dd W true with he
  have d0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · have := (st 1 0 (by norm_num) (by norm_num) (by rw [h]; simp)).1; norm_num at this
    · exact h
  have e0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · have := (st 0 1 (by norm_num) (by norm_num) (by rw [h]; simp)).2; norm_num at this
    · exact h
  have n1 : d ≠ e := fun h => by have := (st 1 (-1) (by norm_num) (by norm_num) (by rw [h]; ring)).1; norm_num at this
  have n2 : d ≠ 2 * e := fun h => by have := (st 1 (-2) (by norm_num) (by norm_num) (by rw [h]; push_cast; ring)).1; norm_num at this
  have n3 : e ≠ 2 * d := fun h => by have := (st (-2) 1 (by norm_num) (by norm_num) (by rw [h]; push_cast; ring)).1; norm_num at this
  have sJ : J + d + e + 2 ≤ m := by omega
  have sK : K + d + e + 2 ≤ m := by omega
  clear_value J K d e m
  have nd : (rho m J K d e).Nodup := by
    simp only [rho, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine core17 (Q := Q) (N := 4 * m) (ρ := rho m J K d e) nd rfl ?_ G4 ?_ ?_
  · intro x hx
    simp only [rho, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · -- the 16 members are members of the grid
    have key : ∀ t ∈ mem17, ∃ x : Fin m × Fin m, t.map (ph (rho m J K d e)) = mem m x.1 x.2 := by
      intro t ht
      simp only [mem17, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨(⟨J, by omega⟩, ⟨K, by omega⟩), ?_⟩
        show [J + m - K, 2 * m + J, 3 * m + K] = [J + m - (K), 2 * m + (J), 3 * m + (K)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J, by omega⟩, ⟨K + e, by omega⟩), ?_⟩
        show [J + m - K - e, 2 * m + J, 3 * m + K + e] = [J + m - (K + e), 2 * m + (J), 3 * m + (K + e)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J, by omega⟩, ⟨K + d, by omega⟩), ?_⟩
        show [J + m - K - d, 2 * m + J, 3 * m + K + d] = [J + m - (K + d), 2 * m + (J), 3 * m + (K + d)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J, by omega⟩, ⟨K + d + e, by omega⟩), ?_⟩
        show [J + m - K - d - e, 2 * m + J, 3 * m + K + d + e] = [J + m - (K + d + e), 2 * m + (J), 3 * m + (K + d + e)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + e, by omega⟩, ⟨K, by omega⟩), ?_⟩
        show [J + m - K + e, 2 * m + J + e, 3 * m + K] = [J + e + m - (K), 2 * m + (J + e), 3 * m + (K)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + e, by omega⟩, ⟨K + e, by omega⟩), ?_⟩
        show [J + m - K, 2 * m + J + e, 3 * m + K + e] = [J + e + m - (K + e), 2 * m + (J + e), 3 * m + (K + e)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + e, by omega⟩, ⟨K + d, by omega⟩), ?_⟩
        show [J + m - K - d + e, 2 * m + J + e, 3 * m + K + d] = [J + e + m - (K + d), 2 * m + (J + e), 3 * m + (K + d)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + e, by omega⟩, ⟨K + d + e, by omega⟩), ?_⟩
        show [J + m - K - d, 2 * m + J + e, 3 * m + K + d + e] = [J + e + m - (K + d + e), 2 * m + (J + e), 3 * m + (K + d + e)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + d, by omega⟩, ⟨K, by omega⟩), ?_⟩
        show [J + m - K + d, 2 * m + J + d, 3 * m + K] = [J + d + m - (K), 2 * m + (J + d), 3 * m + (K)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + d, by omega⟩, ⟨K + e, by omega⟩), ?_⟩
        show [J + m - K + d - e, 2 * m + J + d, 3 * m + K + e] = [J + d + m - (K + e), 2 * m + (J + d), 3 * m + (K + e)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + d, by omega⟩, ⟨K + d, by omega⟩), ?_⟩
        show [J + m - K, 2 * m + J + d, 3 * m + K + d] = [J + d + m - (K + d), 2 * m + (J + d), 3 * m + (K + d)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + d, by omega⟩, ⟨K + d + e, by omega⟩), ?_⟩
        show [J + m - K - e, 2 * m + J + d, 3 * m + K + d + e] = [J + d + m - (K + d + e), 2 * m + (J + d), 3 * m + (K + d + e)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + d + e, by omega⟩, ⟨K, by omega⟩), ?_⟩
        show [J + m - K + d + e, 2 * m + J + d + e, 3 * m + K] = [J + d + e + m - (K), 2 * m + (J + d + e), 3 * m + (K)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + d + e, by omega⟩, ⟨K + e, by omega⟩), ?_⟩
        show [J + m - K + d, 2 * m + J + d + e, 3 * m + K + e] = [J + d + e + m - (K + e), 2 * m + (J + d + e), 3 * m + (K + e)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + d + e, by omega⟩, ⟨K + d, by omega⟩), ?_⟩
        show [J + m - K + e, 2 * m + J + d + e, 3 * m + K + d] = [J + d + e + m - (K + d), 2 * m + (J + d + e), 3 * m + (K + d)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
      · refine ⟨(⟨J + d + e, by omega⟩, ⟨K + d + e, by omega⟩), ?_⟩
        show [J + m - K, 2 * m + J + d + e, 3 * m + K + d + e] = [J + d + e + m - (K + d + e), 2 * m + (J + d + e), 3 * m + (K + d + e)]
        refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))
    intro m1 h1 m2 h2 m3 h3
    obtain ⟨x, hx⟩ := key m1 h1
    obtain ⟨y, hy⟩ := key m2 h2
    obtain ⟨z, hz⟩ := key m3 h3
    rw [hx, hy, hz]; exact hQ x y z
  · -- the eight windows have one colour
    have key : ∀ u ∈ win17, ∀ q : Fin 4 → Fin 7, decide (0 < D (Q (ph (u.map (ph (rho m J K d e))) (q 0))) (Q (ph (u.map (ph (rho m J K d e))) (q 1)))
        (Q (ph (u.map (ph (rho m J K d e))) (q 2))) (Q (ph (u.map (ph (rho m J K d e))) (q 3)))) = col q := by
      intro u hu q
      simp only [win17, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨t1, t2, t3⟩ := w1 W (false, false)
        have h := congrFun (hc (false, false)).1 q
        rw [t1, t2, t3] at h
        have E : winP m (J0 W + (false, false).1.toNat * dd W true) (K0 W + (false, false).2.toNat * dd W true) (dd W false) =
            [J + m - K - d, J + m - K, J + m - K + d, 2 * m + J, 2 * m + J + d, 3 * m + K, 3 * m + K + d] := by
          simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, ← hJ, ← hK, ← hd, ← he, winP]
        rw [E] at h
        exact h
      · obtain ⟨t1, t2, t3⟩ := w1 W (false, true)
        have h := congrFun (hc (false, true)).1 q
        rw [t1, t2, t3] at h
        have E : winP m (J0 W + (false, true).1.toNat * dd W true) (K0 W + (false, true).2.toNat * dd W true) (dd W false) =
            [J + m - K - d - e, J + m - K - e, J + m - K + d - e, 2 * m + J, 2 * m + J + d, 3 * m + K + e, 3 * m + K + d + e] := by
          simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, ← hJ, ← hK, ← hd, ← he, winP]
          refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))))))
        rw [E] at h
        exact h
      · obtain ⟨t1, t2, t3⟩ := w1 W (true, false)
        have h := congrFun (hc (true, false)).1 q
        rw [t1, t2, t3] at h
        have E : winP m (J0 W + (true, false).1.toNat * dd W true) (K0 W + (true, false).2.toNat * dd W true) (dd W false) =
            [J + m - K - d + e, J + m - K + e, J + m - K + d + e, 2 * m + J + e, 2 * m + J + d + e, 3 * m + K, 3 * m + K + d] := by
          simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, ← hJ, ← hK, ← hd, ← he, winP]
          refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))))))
        rw [E] at h
        exact h
      · obtain ⟨t1, t2, t3⟩ := w1 W (true, true)
        have h := congrFun (hc (true, true)).1 q
        rw [t1, t2, t3] at h
        have E : winP m (J0 W + (true, true).1.toNat * dd W true) (K0 W + (true, true).2.toNat * dd W true) (dd W false) =
            [J + m - K - d, J + m - K, J + m - K + d, 2 * m + J + e, 2 * m + J + d + e, 3 * m + K + e, 3 * m + K + d + e] := by
          simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, ← hJ, ← hK, ← hd, ← he, winP]
          refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))))))
        rw [E] at h
        exact h
      · obtain ⟨t1, t2, t3⟩ := w2 W (false, false)
        have h := congrFun (hc (false, false)).2 q
        rw [t1, t2, t3] at h
        have E : winP m (J0 W + (false, false).1.toNat * dd W false) (K0 W + (false, false).2.toNat * dd W false) (dd W true) =
            [J + m - K - e, J + m - K, J + m - K + e, 2 * m + J, 2 * m + J + e, 3 * m + K, 3 * m + K + e] := by
          simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, ← hJ, ← hK, ← hd, ← he, winP]
        rw [E] at h
        exact h
      · obtain ⟨t1, t2, t3⟩ := w2 W (false, true)
        have h := congrFun (hc (false, true)).2 q
        rw [t1, t2, t3] at h
        have E : winP m (J0 W + (false, true).1.toNat * dd W false) (K0 W + (false, true).2.toNat * dd W false) (dd W true) =
            [J + m - K - d - e, J + m - K - d, J + m - K - d + e, 2 * m + J, 2 * m + J + e, 3 * m + K + d, 3 * m + K + d + e] := by
          simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, ← hJ, ← hK, ← hd, ← he, winP]
          refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))))))
        rw [E] at h
        exact h
      · obtain ⟨t1, t2, t3⟩ := w2 W (true, false)
        have h := congrFun (hc (true, false)).2 q
        rw [t1, t2, t3] at h
        have E : winP m (J0 W + (true, false).1.toNat * dd W false) (K0 W + (true, false).2.toNat * dd W false) (dd W true) =
            [J + m - K + d - e, J + m - K + d, J + m - K + d + e, 2 * m + J + d, 2 * m + J + d + e, 3 * m + K, 3 * m + K + e] := by
          simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, ← hJ, ← hK, ← hd, ← he, winP]
          refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))))))
        rw [E] at h
        exact h
      · obtain ⟨t1, t2, t3⟩ := w2 W (true, true)
        have h := congrFun (hc (true, true)).2 q
        rw [t1, t2, t3] at h
        have E : winP m (J0 W + (true, true).1.toNat * dd W false) (K0 W + (true, true).2.toNat * dd W false) (dd W true) =
            [J + m - K - e, J + m - K, J + m - K + e, 2 * m + J + d, 2 * m + J + d + e, 3 * m + K + d, 3 * m + K + d + e] := by
          simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, ← hJ, ← hK, ← hd, ← he, winP]
          refine congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) (congrArg₂ _ (by omega) rfl))))))
        rw [E] at h
        exact h
    have pp : ∀ u ∈ win17, ∀ i < 7, ph ((u : List ℕ).map (ph (rho m J K d e))) i = ph (rho m J K d e) (ph u i) := fun u hu i hi =>
      ph_map _ (by rw [(win17_ok u hu).2.1]; exact hi)
    intro u hu v hv i hi j hj k hk l hl h
    have a1 := key u hu ![⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩]
    have a2 := key v hv ![⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩]
    have a3 := a1.trans a2.symm
    simp only [Matrix.cons_val, pp u hu i hi, pp u hu j hj, pp u hu k hk, pp u hu l hl, pp v hv i hi, pp v hv j hj, pp v hv k hk, pp v hv l hl] at a3
    exact of_decide_eq_true (a3.symm.trans (decide_eq_true h))

end Shapes.Grid
#print axioms Shapes.Grid.grid_theorem
