import Bend.Sum
import Bend.StatementU

/-!
# P1063, first part: Theorem 4 in Euclidean 4-space, and planes that depend on `b` (this replaces Lemma N)
-/
open Finset Filter Topology
namespace Shapes.Bend



/-- the identity of `ℝ^4`, written two ways -/
noncomputable def toV : E4 ≃ₗ[ℝ] V4 where
  toFun z := (z 0, z 1, z 2, z 3)
  invFun z := !₂[z.1, z.2.1, z.2.2.1, z.2.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

variable {A B X : Type}

/-- **sum form** of a family (P1063, section 1): for every member `(i, j, k)` a linear form `u` and a number `κ` with `u·a = -κ, u·b = κ, u·x = 0` and `>` at
all other corners -/
structure SMemE (a : A → E4) (b : B → E4) (x : X → E4) (m : A × B × X) (u : E4 →ₗ[ℝ] ℝ) (κ : ℝ) : Prop where
  a0 : u (a m.1) + κ = 0
  b0 : u (b m.2.1) - κ = 0
  x0 : u (x m.2.2) = 0
  ap : ∀ i, i ≠ m.1 → 0 < u (a i) + κ
  bp : ∀ i, i ≠ m.2.1 → 0 < u (b i) - κ
  xp : ∀ i, i ≠ m.2.2 → 0 < u (x i)

/-- a family in the sum form -/
structure SF (a : A → E4) (b : B → E4) (x : X → E4) (l : E4 →ₗ[ℝ] ℝ) (F : Finset (A × B × X)) : Prop where
  fam : NoShare F
  mem : ∀ m ∈ F, ∃ u κ, SMemE a b x m u κ
  lx : ∀ k, 0 < l (x k)
  ls : ∀ i j, 0 < l (a i + b j)

variable {a : A → E4} {b : B → E4} {x : X → E4} {l : E4 →ₗ[ℝ] ℝ} {F G : Finset (A × B × X)}

lemma SF.mono (h : SF a b x l F) (s : G ⊆ F) : SF a b x l G := ⟨h.fam.mono s, fun m hm => h.mem m (s hm), h.lx, h.ls⟩

variable [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]

/-- Theorem 4 of P1062 -/
lemma SF.t4 (h : SF a b x l F) (v : E4 →ₗ[ℝ] ℝ) (hv : ∀ m ∈ F, v (x m.2.2) * v (a m.1 + b m.2.1) < 0) {n : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (Z : Finset X) (hZ : ∀ m ∈ F, m.2.2 ∈ Z) : (F.card : ℝ) ≤ 4000 * n * Real.sqrt Z.card := by
  have := sum_form univ (toV ∘ a) (toV ∘ b) (toV ∘ x) F h.fam (fun m hm => by
    obtain ⟨u, κ, M⟩ := h.mem m hm
    refine ⟨u ∘ₗ toV.symm.toLinearMap, κ, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, mem_univ _, fun i _ hi => ?_⟩
    · simpa using M.a0
    · simpa using M.b0
    · simpa using M.x0
    · simpa using M.ap i hi
    · simpa using M.bp i hi
    · simpa using M.xp i hi) (v ∘ₗ toV.symm.toLinearMap) (l ∘ₗ toV.symm.toLinearMap) (fun m hm => by simpa using hv m hm)
    fun m _ => ⟨by simpa using h.lx m.2.2, by simpa using h.ls m.1 m.2.1⟩
  refine this.trans ?_
  have N : ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : Fintype.card A + Fintype.card B ≤ 2 * n)
  have K : Real.sqrt (F.image fun m => m.2.2).card ≤ Real.sqrt Z.card := Real.sqrt_le_sqrt (by exact_mod_cast card_le_card (image_subset_iff.mpr hZ))
  calc _ ≤ 2000 * (2 * (n : ℝ)) * Real.sqrt Z.card := mul_le_mul (by linarith) K (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- hubs on one side of a number (or at it), crossing points strictly on the other side -/
lemma SF.side (h : SF a b x l F) (f g : E4 →ₗ[ℝ] ℝ) (gx : ∀ m ∈ F, 0 < g (x m.2.2)) (gs : ∀ m ∈ F, 0 < g (a m.1 + b m.2.1)) (t : ℝ)
    (hv : (∀ m ∈ F, f (x m.2.2) / g (x m.2.2) ≤ t ∧ t < f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1)) ∨
      (∀ m ∈ F, t ≤ f (x m.2.2) / g (x m.2.2) ∧ f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1) < t)) {n : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (Z : Finset X) (hZ : ∀ m ∈ F, m.2.2 ∈ Z) : (F.card : ℝ) ≤ 4000 * n * Real.sqrt Z.card := by
  rcases F.eq_empty_or_nonempty with rfl | ne
  · simp; positivity
  rcases hv with hv | hv
  · obtain ⟨m0, h0, h1⟩ := exists_min_image F (fun m => f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1)) ne
    obtain ⟨θ, t1, t2⟩ := exists_between (hv m0 h0).2
    refine h.t4 (f - θ • g) (fun m hm => ?_) hA hB Z hZ
    have q1 := lt_of_le_of_lt (hv m hm).1 t1
    have q2 := lt_of_lt_of_le t2 (h1 m hm)
    rw [div_lt_iff₀ (gx m hm)] at q1
    rw [lt_div_iff₀ (gs m hm)] at q2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · obtain ⟨m0, h0, h1⟩ := exists_max_image F (fun m => f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1)) ne
    obtain ⟨θ, t1, t2⟩ := exists_between (hv m0 h0).2
    refine h.t4 (f - θ • g) (fun m hm => ?_) hA hB Z hZ
    have q1 := lt_of_lt_of_le t2 (hv m hm).1
    have q2 := lt_of_le_of_lt (h1 m hm) t1
    rw [lt_div_iff₀ (gx m hm)] at q1
    rw [div_lt_iff₀ (gs m hm)] at q2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- **planes of one pencil that depend on `b`**: if the plane `f = τ(b) g` separates the hub and the crossing point for every member, there are few members.
The hubs are ordered by `f/g` and cut into groups; `M` is the size of the groups. -/
theorem SF.pencil (h : SF a b x l F) (f g : E4 →ₗ[ℝ] ℝ) (gx : ∀ m ∈ F, 0 < g (x m.2.2)) (gs : ∀ m ∈ F, 0 < g (a m.1 + b m.2.1)) (τ : B → ℝ)
    (hτ : ∀ m ∈ F, (f (x m.2.2) / g (x m.2.2) < τ m.2.1 ∧ τ m.2.1 < f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1)) ∨
      (f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1) < τ m.2.1 ∧ τ m.2.1 < f (x m.2.2) / g (x m.2.2)))
    {n : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hX : Fintype.card X ≤ n) {M : ℕ} (hM : 0 < M) :
    (F.card : ℝ) ≤ 12000 * n * (Real.sqrt (n / M + 1) * Real.sqrt n) + M * n := by
  classical
  let r : X → ℝ := fun k => f (x k) / g (x k)
  let q : A × B × X → ℝ := fun m => f (a m.1 + b m.2.1) / g (a m.1 + b m.2.1)
  let c : X → ℕ := fun k => (univ.filter fun y => r y < r k).card
  let k : X → ℕ := fun y => c y / M
  have cm : ∀ {y z}, r y ≤ r z → k y ≤ k z := fun {y z} hh => Nat.div_le_div_right (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hw).2 hh⟩)
  let I : Finset ℕ := range (n / M + 1)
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
  have sz : ∑ i ∈ I, Real.sqrt (Z i).card ≤ Real.sqrt (n / M + 1) * Real.sqrt n := by
    have := Real.sum_sqrt_mul_sqrt_le I (f := fun _ => (1 : ℝ)) (g := fun i => ((Z i).card : ℝ)) (fun _ => by norm_num) fun _ => Nat.cast_nonneg _
    simp only [Real.sqrt_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [card_range]; push_cast; have := Nat.cast_div_le (α := ℝ) (m := n) (n := M); linarith
    · have : ∑ i ∈ I, (Z i).card = (univ : Finset X).card := (card_eq_sum_card_fiberwise fun y _ => kI y).symm
      have : ∑ i ∈ I, (Z i).card ≤ n := by rw [this]; exact hX
      exact_mod_cast this
  have bu : ∀ H : ℕ → Finset (A × B × X), (∀ i, ((H i).card : ℝ) ≤ 4000 * n * Real.sqrt (Z i).card) →
      ((I.biUnion H).card : ℝ) ≤ 4000 * n * (Real.sqrt (n / M + 1) * Real.sqrt n) := fun H hH => by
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
end Shapes.Bend
#print axioms Shapes.Bend.SF.pencil
