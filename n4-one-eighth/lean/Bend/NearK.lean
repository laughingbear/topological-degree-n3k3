import Bend.Near

/-!
# P1066, "Given 2" for `K` hubs: the proofs of P1063 (files Pencil and Near), only the number `K` of hubs is kept apart from `n`
-/
open Finset Filter Topology
namespace Shapes.Bend
variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]
variable {a : A → E4} {b : B → E4} {x : X → E4} {l : E4 →ₗ[ℝ] ℝ} {F : Finset (A × B × X)}

/-- **planes of one pencil that depend on `b`**: if the plane `f = τ(b) g` separates the hub and the crossing point for every member, there are few members.
The hubs are ordered by `f/g` and cut into groups; `M` is the size of the groups. -/
theorem SF.pencilK (h : SF a b x l F) (f g : E4 →ₗ[ℝ] ℝ) (gx : ∀ m ∈ F, 0 < g (x m.2.2)) (gs : ∀ m ∈ F, 0 < g (a m.1 + b m.2.1)) (τ : B → ℝ)
    (hτ : ∀ m ∈ F, (f (x m.2.2) / g (x m.2.2) < τ m.2.1 ∧ τ m.2.1 < f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1)) ∨
      (f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1) < τ m.2.1 ∧ τ m.2.1 < f (x m.2.2) / g (x m.2.2)))
    {n K : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hX : Fintype.card X ≤ K) {M : ℕ} (hM : 0 < M) :
    (F.card : ℝ) ≤ 12000 * n * (Real.sqrt (K / M + 1) * Real.sqrt K) + M * n := by
  classical
  let r : X → ℝ := fun k => f (x k) / g (x k)
  let q : A × B × X → ℝ := fun m => f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1)
  let c : X → ℕ := fun k => (univ.filter fun y => r y < r k).card
  let k : X → ℕ := fun y => c y / M
  have cm : ∀ {y z}, r y ≤ r z → k y ≤ k z := fun {y z} hh => Nat.div_le_div_right (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hw).2 hh⟩)
  let I : Finset ℕ := range (K / M + 1)
  have kI : ∀ y, k y ∈ I := fun y => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((card_le_univ _).trans hX)))
  let Z : ℕ → Finset X := fun i => univ.filter fun y => k y = i
  -- the largest and the smallest value in a group
  have tb : ∀ i, ∃ t s : ℝ, (∀ y ∈ Z i, s ≤ r y ∧ r y ≤ t) ∧ ((Z i).Nonempty → (∃ y ∈ Z i, r y = t) ∧ ∃ y ∈ Z i, r y = s) := fun i => by
    rcases (Z i).eq_empty_or_nonempty with e | ne
    · exact ⟨0, 0, by rw [e]; simp, by rw [e]; simp⟩
    · obtain ⟨y, h1, h2⟩ := exists_max_image (Z i) r ne
      obtain ⟨z, h3, h4⟩ := exists_min_image (Z i) r ne
      exact ⟨r y, r z, fun w hw => ⟨h4 w hw, h2 w hw⟩, fun _ => ⟨⟨y, h1, rfl⟩, ⟨z, h3, rfl⟩⟩⟩
  choose t s ts ts' using tb
  let F1 : ℕ → Finset (A × B × X) := fun i => F.filter fun m => k m.2.2 = i ∧ t i < q m
  let F2 : ℕ → Finset (A × B × X) := fun i => F.filter fun m => k m.2.2 = i ∧ q m < s i
  let F3 : ℕ → Finset (A × B × X) := fun i => F.filter fun m => k m.2.2 = i ∧ r m.2.2 = t i ∧ q m < t i
  let F4 : Finset (A × B × X) := F.filter fun m => r m.2.2 < t (k m.2.2) ∧ s (k m.2.2) ≤ q m ∧ q m ≤ t (k m.2.2)
  have zz : ∀ {m : A × B × X} {i}, k m.2.2 = i → m.2.2 ∈ Z i := fun h => mem_filter.mpr ⟨mem_univ _, h⟩
  have b1 : ∀ i, ((F1 i).card : ℝ) ≤ 4000 * n * Real.sqrt (Z i).card := fun i => (h.mono (filter_subset _ _)).side f g (fun m hm => gx m (mem_filter.mp hm).1)
    (fun m hm => gs m (mem_filter.mp hm).1) (t i) (Or.inl fun m hm => ⟨(ts i _ (zz (mem_filter.mp hm).2.1)).2, (mem_filter.mp hm).2.2⟩) hA hB (Z i) fun m hm => zz (mem_filter.mp hm).2.1
  have b2 : ∀ i, ((F2 i).card : ℝ) ≤ 4000 * n * Real.sqrt (Z i).card := fun i => (h.mono (filter_subset _ _)).side f g (fun m hm => gx m (mem_filter.mp hm).1)
    (fun m hm => gs m (mem_filter.mp hm).1) (s i) (Or.inr fun m hm => ⟨(ts i _ (zz (mem_filter.mp hm).2.1)).1, (mem_filter.mp hm).2.2⟩) hA hB (Z i) fun m hm => zz (mem_filter.mp hm).2.1
  have b3 : ∀ i, ((F3 i).card : ℝ) ≤ 4000 * n * Real.sqrt (Z i).card := fun i => (h.mono (filter_subset _ _)).side f g (fun m hm => gx m (mem_filter.mp hm).1)
    (fun m hm => gs m (mem_filter.mp hm).1) (t i) (Or.inr fun m hm => ⟨(mem_filter.mp hm).2.2.1.ge, (mem_filter.mp hm).2.2.2⟩) hA hB (Z i) fun m hm => zz (mem_filter.mp hm).2.1
  -- the rest: at most `M` for every `b`
  have b4 : F4.card ≤ M * n := by
    have : F4.card ≤ ∑ j : B, (F4.filter fun m => m.2.1 = j).card := (card_eq_sum_card_fiberwise fun m _ => mem_univ m.2.1).le
    refine this.trans ((sum_le_card_nsmul univ _ M fun j _ => ?_).trans (by rw [card_univ, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ hB))
    have dat : ∀ m ∈ F4.filter (fun m => m.2.1 = j), m ∈ F ∧ r m.2.2 < t (k m.2.2) ∧ s (k m.2.2) < τ j ∧ τ j < t (k m.2.2) := fun m hm => by
      obtain ⟨hm, e⟩ := mem_filter.mp hm
      obtain ⟨hF, h1, h2, h3⟩ := mem_filter.mp hm
      have h4 := (ts _ _ (zz (m := m) rfl)).1
      refine ⟨hF, h1, ?_⟩
      have w := hτ m hF
      change (r m.2.2 < τ m.2.1 ∧ τ m.2.1 < q m) ∨ (q m < τ m.2.1 ∧ τ m.2.1 < r m.2.2) at w
      rw [show τ m.2.1 = τ j from congrArg τ e] at w
      rcases w with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact ⟨lt_of_le_of_lt h4 p1, lt_of_lt_of_le p2 h3⟩
      · exact ⟨lt_of_le_of_lt h2 p1, p2.trans h1⟩
    rcases (F4.filter fun m => m.2.1 = j).eq_empty_or_nonempty with e | ne
    · rw [e]; simp
    -- all hubs lie in one group
    obtain ⟨m0, h0, h0'⟩ := exists_min_image _ (fun m => r m.2.2) ne
    have same : ∀ m ∈ F4.filter (fun m => m.2.1 = j), k m.2.2 = k m0.2.2 := by
      have key : ∀ m ∈ F4.filter (fun m => m.2.1 = j), ∀ m' ∈ F4.filter (fun m => m.2.1 = j), k m.2.2 ≤ k m'.2.2 := fun m hm m' hm' => by
        obtain ⟨_, _, h1, _⟩ := dat m hm
        obtain ⟨_, _, _, h2⟩ := dat m' hm'
        obtain ⟨_, y, hy, ey⟩ := ts' (k m.2.2) ⟨_, zz (m := m) rfl⟩
        obtain ⟨⟨z, hz, ez⟩, _⟩ := ts' (k m'.2.2) ⟨_, zz (m := m') rfl⟩
        have := cm (y := y) (z := z) (by rw [ey, ez]; exact (h1.trans h2).le)
        rwa [(mem_filter.mp hy).2, (mem_filter.mp hz).2] at this
      exact fun m hm => le_antisymm (key m hm m0 h0) (key m0 h0 m hm)
    obtain ⟨⟨y, hy, ey⟩, _⟩ := ts' (k m0.2.2) ⟨_, zz (m := m0) rfl⟩
    have in1 : (F4.filter fun m => m.2.1 = j).card ≤ ((univ.filter fun z => r z < r y) \ (univ.filter fun z => r z < r m0.2.2)).card := by
      refine card_le_card_of_injOn (fun m => m.2.2) (fun m hm => ?_) fun m hm m' hm' e => ?_
      · obtain ⟨_, h1, _⟩ := dat m hm
        rw [same m hm, ← ey] at h1
        exact mem_coe.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, fun hh => not_lt.mpr (h0' m hm) (mem_filter.mp hh).2⟩)
      · by_contra hne
        exact (h.fam m (dat m hm).1 m' (dat m' hm').1 hne).2.2 ⟨((mem_filter.mp hm).2).trans ((mem_filter.mp hm').2).symm, e⟩
    refine in1.trans ?_
    rw [card_sdiff_of_subset fun w hw => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hw).2 (by rw [ey]; exact (dat m0 h0).2.1.le)⟩]
    have e1 : c y / M = c m0.2.2 / M := (mem_filter.mp hy).2
    have e2 := Nat.div_add_mod (c y) M
    have e3 := Nat.div_add_mod (c m0.2.2) M
    have e4 := Nat.mod_lt (c y) hM
    rw [e1] at e2
    show c y - c m0.2.2 ≤ M
    omega
  have sub : F ⊆ ((I.biUnion F1 ∪ I.biUnion F2) ∪ I.biUnion F3) ∪ F4 := by
    intro m hm
    by_contra hc
    simp only [mem_union, mem_biUnion, not_or, not_exists, not_and] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have c1 : q m ≤ t (k m.2.2) := by by_contra hh; push Not at hh; exact c1 _ (kI m.2.2) (mem_filter.mpr ⟨hm, rfl, hh⟩)
    have c2 : s (k m.2.2) ≤ q m := by by_contra hh; push Not at hh; exact c2 _ (kI m.2.2) (mem_filter.mpr ⟨hm, rfl, hh⟩)
    have rt := (ts _ _ (zz (m := m) rfl)).2
    have c5 : r m.2.2 = t (k m.2.2) := by
      by_contra hh; exact c4 (mem_filter.mpr ⟨hm, lt_of_le_of_ne rt hh, c2, c1⟩)
    have c6 : q m = t (k m.2.2) := by
      by_contra hh; exact c3 _ (kI m.2.2) (mem_filter.mpr ⟨hm, rfl, c5, lt_of_le_of_ne c1 hh⟩)
    have := hτ m hm
    change (r m.2.2 < _ ∧ _ < q m) ∨ (q m < _ ∧ _ < r m.2.2) at this
    rw [c5, c6] at this
    rcases this with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> exact lt_irrefl _ (p1.trans p2)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have sz : ∑ i ∈ I, Real.sqrt (Z i).card ≤ Real.sqrt (K / M + 1) * Real.sqrt K := by
    have := Real.sum_sqrt_mul_sqrt_le I (f := fun _ => (1 : ℝ)) (g := fun i => ((Z i).card : ℝ)) (fun _ => by norm_num) fun _ => Nat.cast_nonneg _
    simp only [Real.sqrt_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [card_range]; push_cast; have := Nat.cast_div_le (α := ℝ) (m := K) (n := M); linarith
    · have : ∑ i ∈ I, (Z i).card = (univ : Finset X).card := (card_eq_sum_card_fiberwise fun y _ => kI y).symm
      have : ∑ i ∈ I, (Z i).card ≤ K := by rw [this]; exact hX
      exact_mod_cast this
  have bu : ∀ H : ℕ → Finset (A × B × X), (∀ i, ((H i).card : ℝ) ≤ 4000 * n * Real.sqrt (Z i).card) →
      ((I.biUnion H).card : ℝ) ≤ 4000 * n * (Real.sqrt (K / M + 1) * Real.sqrt K) := fun H hH => by
    have : ((I.biUnion H).card : ℝ) ≤ ∑ i ∈ I, ((H i).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine this.trans ((sum_le_sum fun i _ => hH i).trans ?_)
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left sz (by positivity)
  have r1 := bu F1 b1; have r2 := bu F2 b2; have r3 := bu F3 b3
  have r4 : (F4.card : ℝ) ≤ M * n := by exact_mod_cast b4
  have r5 : (F.card : ℝ) ≤ (I.biUnion F1).card + (I.biUnion F2).card + (I.biUnion F3).card + F4.card := by
    have h1 := card_le_card sub
    have h2 := card_union_le (I.biUnion F1 ∪ I.biUnion F2 ∪ I.biUnion F3) F4
    have h3 := card_union_le (I.biUnion F1 ∪ I.biUnion F2) (I.biUnion F3)
    have h4 := card_union_le (I.biUnion F1) (I.biUnion F2)
    exact_mod_cast (by omega : F.card ≤ (I.biUnion F1).card + (I.biUnion F2).card + (I.biUnion F3).card + F4.card)
  linarith
/-- **members whose point `a + b` is farther than `ρ` from the ray of the hub are few** (corners `a` in the ball of radius `R`) -/
theorem SF.nearK (h : SF a b x l F) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (H : ∀ m ∈ F, ‖a m.1‖ ≤ R ∧ ∀ c : ℝ, 0 ≤ c → ρ < ‖a m.1 + b m.2.1 - c • x m.2.2‖)
    {G : ℕ} (hG : 32 * R / ρ + 2 ≤ G)
    {n K : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hX : Fintype.card X ≤ K) {M : ℕ} (hM : 0 < M) :
    (F.card : ℝ) ≤ 8 * (1 + 4 * (2 * G + 1)) * (12000 * n * (Real.sqrt (K / M + 1) * Real.sqrt K) + M * n) := by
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
  set Q : ℝ := 12000 * n * (Real.sqrt (K / M + 1) * Real.sqrt K) + M * n with hQ
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have dv : ∀ (e : Bool) (p q : ℝ), sg e * p / (sg e * q) = p / q := fun e p q => mul_div_mul_left _ _ (by cases e <;> simp [sg])
  have c0 : ∀ w, ((P0 w).card : ℝ) ≤ Q := fun w => by
    have hs : P0 w ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    have := (h.mono hs).side (sg w.2 • cr w.1) l (fun m _ => h.lx _) (fun m _ => h.ls _ _) 0 (Or.inl fun m hm => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hm
      obtain ⟨_, _, h3⟩ := mem_filter.mp h1
      exact ⟨div_nonpos_of_nonpos_of_nonneg h2 (h.lx _).le, div_pos h3 (h.ls _ _)⟩) hA hB univ fun _ _ => mem_univ _
    refine this.trans ?_
    have h1 : Real.sqrt (univ : Finset X).card ≤ Real.sqrt K := Real.sqrt_le_sqrt (by exact_mod_cast hX)
    have h2' : (0 : ℝ) ≤ K / M := by positivity
    have h2 : 1 ≤ Real.sqrt (K / M + 1) := Real.one_le_sqrt.mpr (by linarith)
    have h3 : Real.sqrt K ≤ Real.sqrt (K / M + 1) * Real.sqrt K := le_mul_of_one_le_left (Real.sqrt_nonneg _) h2
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity : (0 : ℝ) ≤ 4000 * n)
    have h5 : (0 : ℝ) ≤ n * (Real.sqrt (K / M + 1) * Real.sqrt K) := by positivity
    have h6 : (0 : ℝ) ≤ (M : ℝ) * n := by positivity
    rw [hQ]; nlinarith
  have c1 : ∀ v, ((P v).card : ℝ) ≤ Q := fun v => by
    have hs : P v ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    refine (h.mono hs).pencilK (sg v.1.2 • cr v.2.1) (sg v.1.2 • cr v.1.1) (fun m hm => (mem_filter.mp hm).2.1) (fun m hm => (mem_filter.mp (mem_filter.mp hm).1).2.2)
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
#print axioms Shapes.Bend.SF.nearK
