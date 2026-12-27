import Bend.Pencil

/-!
# P1063: for most members the point `s = a + b` is close to the ray of the hub (in place of Lemma N)
-/
open Finset Filter Topology
namespace Shapes.Bend

/-- a grid point strictly between two numbers that are not close -/
lemma gridpt {q r c st W : ℝ} (hs : 0 < st) (h : |q - c| ≤ W * st) (far : 2 * st < |r - q|) {G : ℕ} (hG : W + 2 ≤ G) :
    ∃ k ∈ Icc (-(G : ℤ)) G, (r < c + k * st ∧ c + k * st < q) ∨ (q < c + k * st ∧ c + k * st < r) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  set v := (q - c) / st with hv
  have qv : q = c + v * st := by rw [hv]; field_simp; ring
  have v1 : -W ≤ v := by rw [hv, le_div_iff₀ hs]; linarith
  have v2 : v ≤ W := by rw [hv, div_le_iff₀ hs]; linarith
  rcases lt_abs.mp far with f | f
  · refine ⟨⌊v⌋ + 1, mem_Icc.mpr ⟨?_, ?_⟩, Or.inr ?_⟩
    · have := Int.lt_floor_add_one v
      have : (-(G : ℝ)) ≤ ((⌊v⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have := Int.floor_le v
      have : ((⌊v⌋ + 1 : ℤ) : ℝ) ≤ (G : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have a1 := Int.lt_floor_add_one v; have a2 := Int.floor_le v
      have b1 := mul_lt_mul_of_pos_right a1 hs; have b2 := mul_le_mul_of_nonneg_right a2 hs.le
      push_cast; constructor <;> nlinarith
  · refine ⟨⌈v⌉ - 1, mem_Icc.mpr ⟨?_, ?_⟩, Or.inl ?_⟩
    · have := Int.le_ceil v
      have : (-(G : ℝ)) ≤ ((⌈v⌉ - 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have := Int.ceil_lt_add_one v
      have : ((⌈v⌉ - 1 : ℤ) : ℝ) ≤ (G : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have a1 := Int.ceil_lt_add_one v; have a2 := Int.le_ceil v
      have b1 := mul_lt_mul_of_pos_right a1 hs; have b2 := mul_le_mul_of_nonneg_right a2 hs.le
      push_cast; constructor <;> nlinarith

/-- two quotients of nearby points -/
lemma quot {s i s' i' R L : ℝ} (hs : s ≠ 0) (hL : 0 < L) (hs' : |s'| = L) (h1 : |s| ≤ L) (h2 : |i| ≤ |s|) (h3 : |i'| ≤ L) (d1 : |s - s'| ≤ 2 * R) (d2 : |i - i'| ≤ 2 * R) :
    |i / s - i' / s'| ≤ 8 * R / L := by
  have s0 : 0 < |s| := abs_pos.mpr hs
  have s0' : s' ≠ 0 := fun e => by rw [e, abs_zero] at hs'; linarith
  by_cases c : L ≤ 4 * R
  · have q1 : |i / s| ≤ 1 := by rw [abs_div, div_le_one s0]; exact h2
    have q2 : |i' / s'| ≤ 1 := by rw [abs_div, hs', div_le_one hL]; exact h3
    have : 2 ≤ 8 * R / L := by rw [le_div_iff₀ hL]; linarith
    have := abs_sub (i / s) (i' / s'); linarith
  · push Not at c
    have big : L / 2 ≤ |s| := by have := abs_sub_abs_le_abs_sub s' s; rw [abs_sub_comm s' s] at this; linarith
    have e : i / s - i' / s' = ((i - i') * s' - i' * (s - s')) / (s * s') := by field_simp; ring
    rw [e, abs_div, abs_mul, hs', div_le_div_iff₀ (mul_pos s0 hL) hL]
    have n : |(i - i') * s' - i' * (s - s')| ≤ 4 * R * L := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, hs']
      have := mul_le_mul_of_nonneg_right d2 hL.le
      have := mul_le_mul h3 d1 (abs_nonneg _) hL.le
      linarith
    have R0 : 0 ≤ R := by have := abs_nonneg (s - s'); linarith
    calc _ ≤ 4 * R * L * L := mul_le_mul_of_nonneg_right n hL.le
      _ ≤ 8 * R * (|s| * L) := by nlinarith [mul_nonneg (mul_nonneg R0 hL.le) (sub_nonneg.mpr big)]

def sg : Bool → ℝ := fun e => if e then 1 else -1
lemma sg_mul (e : Bool) : sg e * sg e = 1 := by cases e <;> simp [sg]
lemma sg_abs (e : Bool) : |sg e| = 1 := by cases e <;> simp [sg]

/-- a coordinate as a linear form -/
noncomputable def cr (i : Fin 4) : E4 →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).toLinearMap
lemma cr_apply (i : Fin 4) (z : E4) : cr i z = z i := rfl

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]
variable {a : A → E4} {b : B → E4} {x : X → E4} {l : E4 →ₗ[ℝ] ℝ} {F : Finset (A × B × X)}

/-- **members whose point `a + b` is farther than `ρ` from the ray of the hub are few** (corners `a` in the ball of radius `R`) -/
theorem SF.near (h : SF a b x l F) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (H : ∀ m ∈ F, ‖a m.1‖ ≤ R ∧ ∀ c : ℝ, 0 ≤ c → ρ < ‖a m.1 + b m.2.1 - c • x m.2.2‖)
    {G : ℕ} (hG : 32 * R / ρ + 2 ≤ G)
    {n : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hX : Fintype.card X ≤ n) {M : ℕ} (hM : 0 < M) :
    (F.card : ℝ) ≤ 8 * (1 + 4 * (2 * G + 1)) * (12000 * n * (Real.sqrt (n / M + 1) * Real.sqrt n) + M * n) := by
  classical
  let s : A × B × X → E4 := fun m => a m.1 + b m.2.1
  have s0 : ∀ m, s m ≠ 0 := fun m e => by have := h.ls m.1 m.2.1; change 0 < l (s m) at this; rw [e, map_zero] at this; exact lt_irrefl _ this
  have ex : ∀ m, ∃ j, ∀ i, |s m i| ≤ |s m j| := fun m => by
    obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset (Fin 4)) (fun j => |s m j|) ⟨0, mem_univ _⟩
    exact ⟨j, fun i => hj i (mem_univ _)⟩
  choose j hj using ex
  have sj : ∀ m, s m (j m) ≠ 0 := fun m e => s0 m (by
    ext i; have := hj m i; rw [e, abs_zero] at this; simpa using abs_nonpos_iff.mp this)
  let H1 : Fin 4 × Bool → Finset (A × B × X) := fun w => F.filter fun m => j m = w.1 ∧ 0 < sg w.2 * s m w.1
  -- for every `b`: the largest `|s_j|` and the quotients there
  have cen : ∀ (w : Fin 4 × Bool) (y : B), ∃ (L : ℝ) (c : Fin 4 → ℝ), 0 < L ∧ ∀ m ∈ H1 w, m.2.1 = y → |s m w.1| ≤ L ∧ ∀ i, |s m i / s m w.1 - c i| ≤ 8 * R / L := by
    intro w y
    rcases ((H1 w).filter fun m => m.2.1 = y).eq_empty_or_nonempty with e | ne
    · refine ⟨1, 0, one_pos, fun m hm e' => ?_⟩
      have : m ∈ (H1 w).filter fun m => m.2.1 = y := mem_filter.mpr ⟨hm, e'⟩
      rw [e] at this; simp at this
    obtain ⟨m0, h0, h0'⟩ := exists_max_image _ (fun m => |s m w.1|) ne
    obtain ⟨h1, e0⟩ := mem_filter.mp h0
    obtain ⟨hF0, ej0, _⟩ := mem_filter.mp h1
    have p0 : s m0 w.1 ≠ 0 := by rw [← ej0]; exact sj m0
    refine ⟨|s m0 w.1|, fun i => s m0 i / s m0 w.1, abs_pos.mpr p0, fun m hm e => ⟨h0' m (mem_filter.mpr ⟨hm, e⟩), fun i => ?_⟩⟩
    obtain ⟨hF, ej, _⟩ := mem_filter.mp hm
    have dd : ∀ i, |s m i - s m0 i| ≤ 2 * R := fun i => by
      have e1 : s m - s m0 = a m.1 - a m0.1 := by simp only [s]; rw [e, e0]; abel
      have e2 : s m i - s m0 i = (a m.1 - a m0.1) i := by rw [← e1]; rfl
      rw [e2, ← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le _ i).trans ((norm_sub_le _ _).trans ?_)
      have := (H m hF).1; have := (H m0 hF0).1; linarith
    exact quot (by rw [← ej]; exact sj m) (abs_pos.mpr p0) rfl (h0' m (mem_filter.mpr ⟨hm, e⟩)) (by rw [← ej]; exact hj m i) (by rw [← ej0]; exact hj m0 i) (dd _) (dd _)
  choose L c L0 hc using cen
  let st : Fin 4 × Bool → B → ℝ := fun w y => ρ / 4 / L w y
  have st0 : ∀ w y, 0 < st w y := fun w y => div_pos (by linarith) (L0 w y)
  let P0 : Fin 4 × Bool → Finset (A × B × X) := fun w => (H1 w).filter fun m => sg w.2 * x m.2.2 w.1 ≤ 0
  let P : (Fin 4 × Bool) × (Fin 4 × ℤ) → Finset (A × B × X) := fun v => (H1 v.1).filter fun m => 0 < sg v.1.2 * x m.2.2 v.1.1 ∧
    ((x m.2.2 v.2.1 / x m.2.2 v.1.1 < c v.1 m.2.1 v.2.1 + v.2.2 * st v.1 m.2.1 ∧ c v.1 m.2.1 v.2.1 + v.2.2 * st v.1 m.2.1 < s m v.2.1 / s m v.1.1) ∨
      (s m v.2.1 / s m v.1.1 < c v.1 m.2.1 v.2.1 + v.2.2 * st v.1 m.2.1 ∧ c v.1 m.2.1 v.2.1 + v.2.2 * st v.1 m.2.1 < x m.2.2 v.2.1 / x m.2.2 v.1.1))
  set Q : ℝ := 12000 * n * (Real.sqrt (n / M + 1) * Real.sqrt n) + M * n with hQ
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have dv : ∀ (e : Bool) (p q : ℝ), sg e * p / (sg e * q) = p / q := fun e p q => mul_div_mul_left _ _ (by cases e <;> simp [sg])
  have c0 : ∀ w, ((P0 w).card : ℝ) ≤ Q := fun w => by
    have hs : P0 w ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    have := (h.mono hs).side (sg w.2 • cr w.1) l (fun m _ => h.lx _) (fun m _ => h.ls _ _) 0 (Or.inl fun m hm => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hm
      obtain ⟨_, _, h3⟩ := mem_filter.mp h1
      exact ⟨div_nonpos_of_nonpos_of_nonneg h2 (h.lx _).le, div_pos h3 (h.ls _ _)⟩) hA hB univ fun _ _ => mem_univ _
    refine this.trans ?_
    have h1 : Real.sqrt (univ : Finset X).card ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hX)
    have h2' : (0 : ℝ) ≤ n / M := by positivity
    have h2 : 1 ≤ Real.sqrt (n / M + 1) := Real.one_le_sqrt.mpr (by linarith)
    have h3 : Real.sqrt n ≤ Real.sqrt (n / M + 1) * Real.sqrt n := le_mul_of_one_le_left (Real.sqrt_nonneg _) h2
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity : (0 : ℝ) ≤ 4000 * n)
    have h5 : (0 : ℝ) ≤ n * (Real.sqrt (n / M + 1) * Real.sqrt n) := by positivity
    have h6 : (0 : ℝ) ≤ (M : ℝ) * n := by positivity
    rw [hQ]; nlinarith
  have c1 : ∀ v, ((P v).card : ℝ) ≤ Q := fun v => by
    have hs : P v ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    refine (h.mono hs).pencil (sg v.1.2 • cr v.2.1) (sg v.1.2 • cr v.1.1) (fun m hm => (mem_filter.mp hm).2.1) (fun m hm => (mem_filter.mp (mem_filter.mp hm).1).2.2)
      (fun y => c v.1 y v.2.1 + v.2.2 * st v.1 y) (fun m hm => ?_) hA hB hX hM
    have := (mem_filter.mp hm).2.2
    simp only [LinearMap.smul_apply, smul_eq_mul, cr_apply, dv]
    exact this
  let I : Finset (Fin 4 × ℤ) := univ ×ˢ Icc (-(G : ℤ)) G
  have cI : (I.card : ℝ) = 4 * (2 * G + 1) := by
    rw [card_product, Int.card_Icc, card_univ, Fintype.card_fin, show ((G : ℤ) + 1 - -(G : ℤ)).toNat = 2 * G + 1 by omega]; push_cast; ring
  have sub : F ⊆ (univ : Finset (Fin 4 × Bool)).biUnion fun w => P0 w ∪ I.biUnion fun i => P (w, i) := by
    intro m hm
    have sm := sj m
    obtain ⟨e, he⟩ : ∃ e, 0 < sg e * s m (j m) := by
      rcases lt_or_gt_of_ne sm with h | h
      · exact ⟨false, by simp only [sg]; simpa using h⟩
      · exact ⟨true, by simp only [sg]; simpa using h⟩
    have h1 : m ∈ H1 (j m, e) := mem_filter.mpr ⟨hm, rfl, he⟩
    refine mem_biUnion.mpr ⟨(j m, e), mem_univ _, ?_⟩
    by_cases hx : sg e * x m.2.2 (j m) ≤ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨h1, hx⟩)
    push Not at hx
    refine mem_union_right _ ?_
    by_contra hc'
    obtain ⟨k1, k2⟩ := hc (j m, e) m.2.1 m h1 rfl
    set Λ := L (j m, e) m.2.1 with hΛ
    have Λ0 : 0 < Λ := L0 _ _
    have xj : x m.2.2 (j m) ≠ 0 := fun e' => by rw [e', mul_zero] at hx; exact lt_irrefl _ hx
    have cl : ∀ i, |x m.2.2 i / x m.2.2 (j m) - s m i / s m (j m)| ≤ 2 * (ρ / 4 / Λ) := fun i => by
      by_contra far; push Not at far
      obtain ⟨k, hk, hk'⟩ := gridpt (c := c (j m, e) m.2.1 i) (W := 32 * R / ρ) (st0 (j m, e) m.2.1) ((k2 i).trans (le_of_eq (by
        show 8 * R / Λ = 32 * R / ρ * (ρ / 4 / Λ); field_simp; norm_num))) far hG
      exact hc' (mem_biUnion.mpr ⟨(i, k), mem_product.mpr ⟨mem_univ _, hk⟩, mem_filter.mpr ⟨h1, hx, hk'⟩⟩)
    have t0 : 0 ≤ s m (j m) / x m.2.2 (j m) := by
      have : s m (j m) / x m.2.2 (j m) = sg e * s m (j m) / (sg e * x m.2.2 (j m)) := (dv e _ _).symm
      rw [this]; exact (div_pos he hx).le
    refine absurd ((H m hm).2 _ t0) (not_lt.mpr ?_)
    have co : ∀ i, |(a m.1 + b m.2.1 - (s m (j m) / x m.2.2 (j m)) • x m.2.2) i| ≤ ρ / 2 := fun i => by
      have e1 : (a m.1 + b m.2.1 - (s m (j m) / x m.2.2 (j m)) • x m.2.2) i = -(s m (j m) * (x m.2.2 i / x m.2.2 (j m) - s m i / s m (j m))) := by
        show s m i - s m (j m) / x m.2.2 (j m) * x m.2.2 i = _
        field_simp; ring
      rw [e1, abs_neg, abs_mul]
      refine (mul_le_mul k1 (cl i) (abs_nonneg _) Λ0.le).trans (le_of_eq ?_)
      field_simp; norm_num
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨hρ.le, ?_⟩
    have sq : ∀ i, ‖(a m.1 + b m.2.1 - (s m (j m) / x m.2.2 (j m)) • x m.2.2) i‖ ^ 2 ≤ (ρ / 2) ^ 2 := fun i => by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (co i) 2
    refine (sum_le_sum fun i _ => sq i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have b1 : ∀ w, ((P0 w ∪ I.biUnion fun i => P (w, i)).card : ℝ) ≤ (1 + 4 * (2 * G + 1)) * Q := fun w => by
    have h1 : ((P0 w ∪ I.biUnion fun i => P (w, i)).card : ℝ) ≤ (P0 w).card + ∑ i ∈ I, ((P (w, i)).card : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have h2 : ∑ i ∈ I, ((P (w, i)).card : ℝ) ≤ I.card * Q := by
      refine (sum_le_sum fun i _ => c1 (w, i)).trans ?_
      rw [sum_const, nsmul_eq_mul]
    rw [cI] at h2
    have := c0 w; linarith
  have b2 : (F.card : ℝ) ≤ ∑ w : Fin 4 × Bool, ((P0 w ∪ I.biUnion fun i => P (w, i)).card : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
  refine b2.trans ((sum_le_sum fun w _ => b1 w).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
end Shapes.Bend
#print axioms Shapes.Bend.SF.near
