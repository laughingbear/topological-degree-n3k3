import StraightSph.Final

/-!
# P822, Remark B341: all the spheres of Theorem 2 on ONE set of rays
The placement `x` of the corners is chosen before the complexes.  The proofs repeat `many` and `theorem2` of Thm2 with this order.
-/
open Finset TwoPolygons

namespace Straight

/-- **Remark B341**: for every `ε > 0` and all large `n` there are `n` vectors `x 0, ..., x (n-1)` of 4-space and at least
`2^((3/64 - ε) n²)` complexes on the names `0, ..., n-1`, such that EVERY one of them, with the corners at these same vectors, is a
straight 3-sphere using all `n` corners, and no two are equal up to a change of names. -/
def OneSet : Prop := ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∃ x : Fin n → V4, Function.Injective x ∧
  ∃ F : Finset (Finset (Finset (Fin n))),
    (∀ A ∈ F, StraightSphere (A.image fun T => T.image x) ∧ corners A = univ) ∧
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ SameType A B) ∧ (2 : ℝ) ^ ((3 / 64 - ε) * (n : ℝ) ^ 2) ≤ (F.card : ℝ)

/-- the same, said for the tetrahedra themselves: one set `X` of `n` vectors on `n` different rays, and at least
`2^((3/64 - ε) n²)` different straight 3-spheres whose set of corners is exactly `X` -/
def OneSetFillings : Prop := ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∃ X : Finset V4, X.card = n ∧
  (∀ v ∈ X, v ≠ 0) ∧ (∀ v ∈ X, ∀ w ∈ X, ∀ c : ℝ, 0 < c → w = c • v → w = v) ∧
  ∃ 𝒦 : Finset (Finset (Finset V4)), (∀ K ∈ 𝒦, StraightSphere K ∧ corners K = X) ∧
    (2 : ℝ) ^ ((3 / 64 - ε) * (n : ℝ) ^ 2) ≤ (𝒦.card : ℝ)

/-- as `many` in Thm2, with one placement `x` of the corners for all complexes -/
lemma many_rays (n N : ℕ) (hn : 2 ≤ n) (hN : 1 + ((n - 1) / 3 + n / 3 + 1) + 2 * (n + 1) ≤ N) : ∃ x : Fin N → V4, Function.Injective x ∧ ∃ F : Finset (Finset (Finset (Fin N))),
    (∀ A ∈ F, StraightSphere (A.image fun T => T.image x) ∧ corners A = univ) ∧ (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ SameType A B) ∧ 2 ^ ((n - 2) * ((n - 2) / 3)) ≤ N.factorial * F.card := by
  classical
  let S : Par := ⟨1, n, le_rfl, hn⟩
  let T0 : Finset V4 := (Rule.t0 S).cs
  obtain ⟨P, X, hP⟩ := pad (N - (1 + ((n - 1) / 3 + n / 3 + 1) + 2 * (n + 1))) T0
  -- the padded sphere for a set of switches
  let 𝒮 := (Free n).powerset
  let Q : {s // s ∈ 𝒮} → Finset (Finset V4) := fun s => (rule3 S s.1 (mem_powerset.mp s.2)).cx.erase T0 ∪ P
  have m0 : ∀ s : {s // s ∈ 𝒮}, T0 ∈ (rule3 S s.1 (mem_powerset.mp s.2)).cx := fun s => by
    refine (Rule.mem_cx _).mpr ⟨Rule.t0 S, ?_, rfl⟩
    rw [Rule.K_eq]; exact Multiset.mem_cons_self _ _
  have H := fun s : {s // s ∈ 𝒮} => hP _ (rule3 S s.1 (mem_powerset.mp s.2)).straight (m0 s)
  let V : Finset V4 := S.W (I3 n) ∪ X
  have cQ : ∀ s, corners (Q s) = V := fun s => by rw [(H s).2.2.2.1, corners3]
  have cV : V.card = N := by
    have s0 : {s // s ∈ 𝒮} := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    have h := H s0
    have d := h.2.2.1
    rw [corners3] at d
    change (S.W (I3 n) ∪ X).card = N
    rw [card_union_of_disjoint d.symm, h.2.1, S.card_W, card_I3 (by change 1 ≤ n; omega)]
    change 1 + ((n - 1) / 3 + n / 3 + 1) + 2 * (n + 1) + _ = N
    omega
  have iQ : Function.Injective Q := by
    intro s s' h
    apply Subtype.ext
    refine cx_inj S (mem_powerset.mp s.2) (mem_powerset.mp s'.2) ?_
    have e : ∀ s, (rule3 S s.1 (mem_powerset.mp s.2)).cx = insert T0 (Q s \ P) := by
      intro s
      have : Q s \ P = (rule3 S s.1 (mem_powerset.mp s.2)).cx.erase T0 := by
        change (_ ∪ P) \ P = _
        rw [union_sdiff_right]
        exact sdiff_eq_self_of_disjoint (disjoint_right.mpr fun U hU => (H s).2.2.2.2.1 U hU)
      rw [this, insert_erase (m0 s)]
    rw [e, e, h]
  -- names
  let f : Fin N ≃ V := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cV])).symm
  let x : Fin N → V4 := fun i => (f i : V4)
  have xi : Function.Injective x := fun a b h => f.injective (Subtype.ext h)
  have xV : ∀ v ∈ V, ∃ i, x i = v := fun v hv => ⟨f.symm ⟨v, hv⟩, by simp [x]⟩
  let nm : Finset V4 → Finset (Fin N) := fun T => univ.filter fun i => x i ∈ T
  have nx : ∀ T ⊆ V, (nm T).image x = T := by
    intro T hT
    ext v
    simp only [nm, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv
      obtain ⟨i, rfl⟩ := xV v (hT hv)
      exact ⟨i, hv, rfl⟩
  let A : {s // s ∈ 𝒮} → Finset (Finset (Fin N)) := fun s => (Q s).image nm
  have sub : ∀ s, ∀ T ∈ Q s, T ⊆ V := fun s T hT => by rw [← cQ s]; exact subset_biUnion_of_mem id hT
  have back : ∀ s, (A s).image (fun T => T.image x) = Q s := by
    intro s
    rw [image_image]
    conv_rhs => rw [← image_id (s := Q s)]
    exact image_congr fun T hT => nx T (sub s T hT)
  have iA : Function.Injective A := fun s s' h => iQ (by rw [← back s, ← back s', h])
  obtain ⟨F, h1, h2, h3⟩ := pick (univ.image A)
  refine ⟨x, xi, F, fun B hB => ?_, h2, ?_⟩
  · obtain ⟨s, _, rfl⟩ := mem_image.mp (h1 hB)
    refine ⟨?_, ?_⟩
    · rw [back]; exact (H s).1
    · rw [eq_univ_iff_forall]
      intro i
      have : x i ∈ corners (Q s) := by rw [cQ]; exact (f i).2
      obtain ⟨T, hT, hi⟩ := mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨nm T, mem_image_of_mem _ hT, by simpa [nm] using hi⟩
  · refine le_trans ?_ h3
    rw [card_image_of_injective _ iA, card_univ, Fintype.card_coe, card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) (card_Free n)

/-- **Remark B341 of P822** -/
theorem oneSet : OneSet := by
  intro ε hε
  -- `log N` is small compared with `N`
  have lo : ∀ᶠ N : ℕ in Filter.atTop, Real.log N ≤ (ε / 2 * Real.log 2) * N := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Real.isLittleO_log_id_atTop.bound (show 0 < ε / 2 * Real.log 2 by have := Real.log_pos one_lt_two; positivity))
    filter_upwards [h] with N hN
    simp only [id, Real.norm_eq_abs, Nat.abs_cast] at hN
    exact (le_abs_self _).trans hN
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp lo
  obtain ⟨n2, hn2⟩ := exists_nat_gt (4 / ε)
  refine ⟨max (max n1 n2) 40, fun N hN => ?_⟩
  have a1 : n1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have a2 : n2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have a3 : 40 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨x, xi, F, h1, h2, h3⟩ := many_rays ((3 * N - 12) / 8) N (by omega) (by omega)
  refine ⟨x, xi, F, h1, h2, ?_⟩
  set n := (3 * N - 12) / 8 with hn
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- the exponent
  have ex : 3 / 64 * (N : ℝ) ^ 2 - 2 * N ≤ (((n - 2) * ((n - 2) / 3) : ℕ) : ℝ) := by
    have g1 : (3 * (N : ℝ) - 19) / 8 ≤ n := by
      have : 3 * N ≤ 8 * n + 19 := by omega
      have : (3 * (N : ℝ)) ≤ 8 * n + 19 := by exact_mod_cast this
      linarith
    have g2 : ((n : ℝ) - 4) / 3 ≤ ((n - 2) / 3 : ℕ) := by
      have : n ≤ 3 * ((n - 2) / 3) + 4 := by omega
      have : (n : ℝ) ≤ 3 * ((n - 2) / 3 : ℕ) + 4 := by exact_mod_cast this
      linarith
    have g3 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have N40 : (40 : ℝ) ≤ N := by exact_mod_cast a3
    push_cast
    rw [g3]
    calc 3 / 64 * (N : ℝ) ^ 2 - 2 * N ≤ ((3 * (N : ℝ) - 19) / 8 - 2) * (((3 * (N : ℝ) - 19) / 8 - 4) / 3) := by nlinarith
      _ ≤ ((n : ℝ) - 2) * (((n : ℝ) - 4) / 3) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast g2) (by linarith)
  -- the factor `N!`
  have fa : (N.factorial : ℝ) ≤ (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ = Real.exp (Real.log N * N) := by rw [Real.exp_mul, Real.exp_log N0, Real.rpow_natCast]
      _ ≤ Real.exp (Real.log 2 * (ε / 2 * (N : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right (hn1 N a1) N0.le
        nlinarith
      _ = _ := by rw [Real.exp_mul, Real.exp_log two_pos]
  have e2 : 2 * (N : ℝ) ≤ ε / 2 * (N : ℝ) ^ 2 := by
    have : 4 / ε < N := lt_of_lt_of_le hn2 (by exact_mod_cast a2)
    have : 4 < N * ε := (div_lt_iff₀ hε).mp this
    nlinarith
  have h3' : (2 : ℝ) ^ (((n - 2) * ((n - 2) / 3) : ℕ) : ℝ) ≤ N.factorial * F.card := by rw [Real.rpow_natCast]; exact_mod_cast h3
  have p : (0 : ℝ) < (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) := by positivity
  have : (2 : ℝ) ^ ((3 / 64 - ε) * (N : ℝ) ^ 2) * (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) ≤ F.card * (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) := by
    rw [← Real.rpow_add two_pos]
    calc (2 : ℝ) ^ ((3 / 64 - ε) * (N : ℝ) ^ 2 + ε / 2 * (N : ℝ) ^ 2) ≤ (2 : ℝ) ^ (((n - 2) * ((n - 2) / 3) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      _ ≤ N.factorial * F.card := h3'
      _ ≤ (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) * F.card := mul_le_mul_of_nonneg_right fa (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  exact le_of_mul_le_mul_right this p

/-- the corners of a straight sphere are not zero -/
lemma corner_ne {K : Finset (Finset V4)} (h : StraightSphere K) {v : V4} (hv : v ∈ corners K) : v ≠ 0 := by
  obtain ⟨T, hT, hv⟩ := mem_biUnion.mp hv
  exact (h.indep T hT).ne_zero (mem_coe.mpr hv)

/-- different corners lie on different rays -/
lemma corner_ray {K : Finset (Finset V4)} (h : StraightSphere K) {v w : V4} (hv : v ∈ corners K) (hw : w ∈ corners K) {c : ℝ} (hc : 0 < c)
    (e : w = c • v) : w = v := by
  classical
  obtain ⟨T, hT, hv⟩ := mem_biUnion.mp hv
  obtain ⟨U, hU, hw⟩ := mem_biUnion.mp hw
  change v ∈ T at hv; change w ∈ U at hw
  have one : ∀ {S : Finset V4} {y : V4} (a : ℝ), 0 ≤ a → y ∈ S → a • y ∈ cone S := fun {S y} a ha hy =>
    ⟨fun x => if x = y then a else 0, fun x => by (try dsimp only); split_ifs <;> simp [ha], by simp [ite_smul, hy]⟩
  have m : w ∈ cone T ∩ cone U := ⟨e ▸ one c hc.le hv, by simpa using one 1 zero_le_one hw⟩
  rw [h.face T hT U hU] at m
  obtain ⟨g, _, eg⟩ := m
  -- `w` in the coordinates of `U`
  have e1 : ∑ x ∈ U, (if x = w then (1 : ℝ) else 0) • x = ∑ x ∈ U, (if x ∈ T then g x else 0) • x := by
    trans w
    · simp [ite_smul, hw]
    · rw [eg]; simp only [ite_smul, zero_smul]; rw [← sum_filter, inter_comm, ← filter_mem_eq_inter]
  have wT : w ∈ T := by
    by_contra q
    have := ind_uniq (h.indep U hU) e1 w hw
    simp [q] at this
  have e2 : ∑ x ∈ T, (if x = w then (1 : ℝ) else 0) • x = ∑ x ∈ T, (if x = v then c else 0) • x := by
    simp [ite_smul, hv, wT, ← e]
  by_contra q
  have := ind_uniq (h.indep T hT) e2 w wT
  simp [q] at this

theorem oneSetFillings : OneSetFillings := by
  classical
  intro ε hε
  obtain ⟨n0, h⟩ := oneSet ε hε
  refine ⟨max n0 1, fun n hn => ?_⟩
  obtain ⟨x, xi, F, h1, _, h3⟩ := h n (le_trans (le_max_left _ _) hn)
  have F0 : F.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) h3
    exact_mod_cast this
  have cor : ∀ A ∈ F, corners (A.image fun T => T.image x) = univ.image x := by
    intro A hA
    rw [← (h1 A hA).2]
    ext v
    simp only [corners, mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, hv⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact ⟨i, ⟨T, hT, hi⟩, rfl⟩
    · rintro ⟨i, ⟨T, hT, hi⟩, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, mem_image_of_mem _ hi⟩
  obtain ⟨A0, hA0⟩ := F0
  refine ⟨univ.image x, by rw [card_image_of_injective _ xi, card_univ, Fintype.card_fin], ?_, ?_, F.image (fun A => A.image fun T => T.image x), ?_, ?_⟩
  · intro v hv; rw [← cor A0 hA0] at hv; exact corner_ne (h1 A0 hA0).1 hv
  · intro v hv w hw c hc e; rw [← cor A0 hA0] at hv hw; exact corner_ray (h1 A0 hA0).1 hv hw hc e
  · intro K hK
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hK
    exact ⟨(h1 A hA).1, cor A hA⟩
  · rw [card_image_of_injective _ (image_injective (image_injective xi))]; exact h3

/-- Remark B341 contains Theorem 2 -/
theorem theorem2_of_oneSet (h : OneSet) : Theorem2 := fun ε hε => by
  obtain ⟨n0, h⟩ := h ε hε
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨x, xi, F, h1, h2, h3⟩ := h n hn
  exact ⟨F, fun A hA => ⟨x, xi, h1 A hA⟩, h2, h3⟩

end Straight
#print axioms Straight.oneSet
#print axioms Straight.oneSetFillings
