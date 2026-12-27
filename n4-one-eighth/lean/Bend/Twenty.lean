import Bend.Fan23
import JThm.Final

/-!
# P1066: Lemma 21, Lemma 22, Theorems 19 and 20
-/
open Finset
namespace Shapes.Bend

/-- the point of the cone of `a`, `b` nearest to `x` -/
lemma nearest {s : ℝ} (s0 : 0 < s) (σ0 : 0 < Real.sin s) {a b x : E5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ ≤ 1) (h : Apart s a b) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ (inner ℝ (α • a + β • b - x) a : ℝ) ∧ 0 ≤ (inner ℝ (α • a + β • b - x) b : ℝ) ∧ (inner ℝ (α • a + β • b - x) (α • a + β • b) : ℝ) = 0 ∧
      ‖α • a + β • b - x‖ ≤ 1 := by
  set N : ℝ := 3 / Real.sin s with hN
  have N0 : 0 ≤ N := by positivity
  let φ : ℝ × ℝ → ℝ := fun w => ‖w.1 • a + w.2 • b - x‖
  have cφ : Continuous φ := by fun_prop
  obtain ⟨w, hw, mn⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc 0 N ×ˢ Set.Icc 0 N)).exists_isMinOn ⟨(0, 0), ⟨⟨le_rfl, N0⟩, ⟨le_rfl, N0⟩⟩⟩ cφ.continuousOn
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩⟩ := hw
  have z : φ w ≤ 1 := by
    have : φ w ≤ φ (0, 0) := mn (show ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc 0 N ×ˢ Set.Icc 0 N from ⟨⟨le_rfl, N0⟩, ⟨le_rfl, N0⟩⟩)
    refine this.trans ?_
    simp only [φ, zero_smul, add_zero, zero_sub, norm_neg]; exact hx
  have all : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → φ w ≤ φ (α, β) := fun α β h1 h2 => by
    by_cases c : α ≤ N ∧ β ≤ N
    · exact mn (show (α, β) ∈ Set.Icc 0 N ×ˢ Set.Icc 0 N from ⟨⟨h1, c.1⟩, ⟨h2, c.2⟩⟩)
    · refine z.trans ?_
      have big : 3 ≤ ‖α • a + β • b‖ := by
        rcases not_and_or.mp c with c | c <;> push Not at c
        · have := h.comb s0 ha hb α β
          rw [abs_of_nonneg h1] at this
          rw [hN, div_lt_iff₀ σ0] at c; linarith
        · have := h.symm.comb s0 hb ha β α
          rw [abs_of_nonneg h2, add_comm] at this
          rw [hN, div_lt_iff₀ σ0] at c; linarith
      have := norm_sub_norm_le (α • a + β • b) x
      show 1 ≤ ‖α • a + β • b - x‖
      linarith
  set nn := w.1 • a + w.2 • b - x with hnn
  -- moving in a direction of the cone
  have mv : ∀ v : E5, (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖nn‖ ≤ ‖nn + t • v‖) → 0 ≤ (inner ℝ nn v : ℝ) := fun v hv => by
    by_contra hc; push Not at hc
    set I : ℝ := inner ℝ nn v with hI
    have dn : 0 < ‖v‖ ^ 2 + 1 + -I := by have := sq_nonneg ‖v‖; linarith
    set t := -I / (‖v‖ ^ 2 + 1 + -I) with ht
    have t0 : 0 < t := div_pos (by linarith) dn
    have t1 : t ≤ 1 := by rw [ht, div_le_one dn]; have := sq_nonneg ‖v‖; linarith
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hv t t0.le t1) 2
    rw [norm_add_sq_real, inner_smul_right, ← hI, norm_smul, Real.norm_eq_abs, abs_of_pos t0, mul_pow] at h1
    have h2 : t * ‖v‖ ^ 2 ≤ -I := by
      have : t * (‖v‖ ^ 2 + 1 + -I) = -I := by rw [ht]; field_simp
      nlinarith
    nlinarith
  have pa : 0 ≤ (inner ℝ nn a : ℝ) := mv a fun t t0 _ => by
    have := all (w.1 + t) w.2 (by linarith) w3
    have e : (w.1 + t) • a + w.2 • b - x = nn + t • a := by rw [hnn]; module
    simpa only [φ, e] using this
  have pb : 0 ≤ (inner ℝ nn b : ℝ) := mv b fun t t0 _ => by
    have := all w.1 (w.2 + t) w1 (by linarith)
    have e : w.1 • a + (w.2 + t) • b - x = nn + t • b := by rw [hnn]; module
    simpa only [φ, e] using this
  have pc : 0 ≤ (inner ℝ nn (-(w.1 • a + w.2 • b)) : ℝ) := mv _ fun t t0 t1 => by
    have := all ((1 - t) * w.1) ((1 - t) * w.2) (mul_nonneg (by linarith) w1) (mul_nonneg (by linarith) w3)
    have e : ((1 - t) * w.1) • a + ((1 - t) * w.2) • b - x = nn + t • -(w.1 • a + w.2 • b) := by rw [hnn]; module
    simpa only [φ, e] using this
  refine ⟨w.1, w.2, w1, w3, pa, pb, le_antisymm ?_ ?_, z⟩
  · rw [inner_neg_right] at pc; linarith
  · rw [inner_add_right, inner_smul_right, inner_smul_right]; positivity

/-- **Lemma 21 of P1066**: finitely many cuts force the hub near the cone -/
theorem cuts {s r1 : ℝ} (s0 : 0 < s) (σ0 : 0 < Real.sin s) (hr : 0 < r1) : ∃ V : Finset E5, ∀ a b x : E5, ‖a‖ = 1 → ‖b‖ = 1 → ‖x‖ ≤ 1 → Apart s a b →
    (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ‖x - (α • a + β • b)‖ ≤ r1) ∨ ∃ v ∈ V, 0 < (inner ℝ v a : ℝ) ∧ 0 < (inner ℝ v b : ℝ) ∧ (inner ℝ v x : ℝ) < 0 := by
  classical
  set τ : ℝ := Real.sin s ^ 2 / 4 with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 := by have := Real.sin_sq_le_one s; rw [hτ]; linarith
  set kk : ℝ := r1 ^ 2 * τ / 2 with hk
  have k0 : 0 < kk := by positivity
  obtain ⟨V, _, Vf, hV⟩ := (isCompact_closedBall (0 : E5) 2).finite_cover_balls k0
  refine ⟨Vf.toFinset, fun a b x ha hb hx h => ?_⟩
  obtain ⟨α, β, h1, h2, h3, h4, h5, h6⟩ := nearest s0 σ0 ha hb hx h
  set nn := α • a + β • b - x with hnn
  by_cases c : ‖nn‖ ≤ r1
  · left; exact ⟨α, β, h1, h2, by rw [norm_sub_rev]; exact c⟩
  right; push Not at c
  have d2 : r1 ^ 2 ≤ ‖nn‖ ^ 2 := pow_le_pow_left₀ hr.le c.le 2
  have d1 : ‖nn‖ ^ 2 ≤ 1 := by have := pow_le_pow_left₀ (norm_nonneg _) h6 2; linarith
  have ix : (inner ℝ nn x : ℝ) = -‖nn‖ ^ 2 := by
    have : x = (α • a + β • b) - nn := by rw [hnn]; abel
    rw [this, inner_sub_right, h5, real_inner_self_eq_norm_sq]; ring
  -- the direction in the middle
  set u : E5 := (1 / 2 : ℝ) • (a + b) with hu
  have ab : 2 * τ ≤ (1 + inner ℝ a b) / 1 := by
    have := h.cos s0 ha hb
    have h' : -(1 - 2 * τ) ≤ (inner ℝ a b : ℝ) := by
      refine (abs_le_of_sq_le_sq' (?_ : (inner ℝ a b : ℝ) ^ 2 ≤ (1 - 2 * τ) ^ 2) (by have := Real.sin_sq_le_one s; rw [hτ]; linarith)).1
      rw [hτ]; nlinarith [sq_nonneg (Real.sin s ^ 2)]
    linarith
  have aa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have bb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have ua : τ ≤ (inner ℝ u a : ℝ) := by rw [hu, real_inner_smul_left, inner_add_left, aa, real_inner_comm]; linarith
  have ub : τ ≤ (inner ℝ u b : ℝ) := by rw [hu, real_inner_smul_left, inner_add_left, bb]; linarith
  have u1 : ‖u‖ ≤ 1 := by
    rw [hu, norm_smul]; have := norm_add_le a b; rw [ha, hb] at this; norm_num; linarith
  have ux : (inner ℝ u x : ℝ) ≤ 1 := (real_inner_le_norm _ _).trans (mul_le_one₀ u1 (norm_nonneg _) hx)
  set v0 : E5 := nn + (‖nn‖ ^ 2 / 2) • u with hv0
  have e : ∀ z, (inner ℝ v0 z : ℝ) = inner ℝ nn z + ‖nn‖ ^ 2 / 2 * inner ℝ u z := fun z => by rw [hv0, inner_add_left, real_inner_smul_left]
  have va : kk ≤ (inner ℝ v0 a : ℝ) := by
    rw [e, hk]; have := mul_le_mul (by linarith : r1 ^ 2 / 2 ≤ ‖nn‖ ^ 2 / 2) ua τ0.le (by positivity); linarith
  have vb : kk ≤ (inner ℝ v0 b : ℝ) := by
    rw [e, hk]; have := mul_le_mul (by linarith : r1 ^ 2 / 2 ≤ ‖nn‖ ^ 2 / 2) ub τ0.le (by positivity); linarith
  have vx : (inner ℝ v0 x : ℝ) ≤ -kk := by
    rw [e, ix, hk]; have := mul_le_mul_of_nonneg_left ux (by positivity : 0 ≤ ‖nn‖ ^ 2 / 2); nlinarith [sq_nonneg r1]
  have v2 : v0 ∈ Metric.closedBall (0 : E5) 2 := by
    rw [mem_closedBall_zero_iff, hv0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := mul_le_mul (by linarith : ‖nn‖ ^ 2 / 2 ≤ 1) u1 (norm_nonneg _) (by norm_num); linarith
  obtain ⟨v, hv, hd⟩ := Set.mem_iUnion₂.mp (hV v2)
  rw [Metric.mem_ball, dist_eq_norm] at hd
  have cl : ∀ z : E5, ‖z‖ ≤ 1 → |(inner ℝ v0 z : ℝ) - inner ℝ v z| < kk := fun z hz => by
    rw [← inner_sub_left]
    refine lt_of_le_of_lt (abs_real_inner_le_norm _ _) (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz) hd)
  refine ⟨v, Vf.mem_toFinset.mpr hv, ?_, ?_, ?_⟩
  · have := (abs_lt.mp (cl a ha.le)).2; linarith
  · have := (abs_lt.mp (cl b hb.le)).2; linarith
  · have := (abs_lt.mp (cl x hx)).1; linarith

variable {A B X : Type}

open Classical in
/-- the members that keep their corners when corners are deleted -/
noncomputable def delF [Fintype A] [Fintype B] [Fintype X] (F : Finset (A × B × X)) (p : A → Prop) (q : B → Prop) (r : X → Prop) : Finset ({i // p i} × {j // q j} × {k // r k}) :=
  univ.filter fun m => (m.1.1, m.2.1.1, m.2.2.1) ∈ F

lemma mem_delF [Fintype A] [Fintype B] [Fintype X] {F : Finset (A × B × X)} {p : A → Prop} {q : B → Prop} {r : X → Prop} {m : {i // p i} × {j // q j} × {k // r k}} :
    m ∈ delF F p q r ↔ (m.1.1, m.2.1.1, m.2.2.1) ∈ F := by simp [delF]

open Classical in
lemma card_delF [Fintype A] [Fintype B] [Fintype X] (F : Finset (A × B × X)) (p : A → Prop) (q : B → Prop) (r : X → Prop) :
    (F.filter fun m => p m.1 ∧ q m.2.1 ∧ r m.2.2).card ≤ (delF F p q r).card := by
  have : ∀ m ∈ F.filter (fun m => p m.1 ∧ q m.2.1 ∧ r m.2.2), ∃ w ∈ delF F p q r, (w.1.1, w.2.1.1, w.2.2.1) = m := fun m hm => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp hm
    exact ⟨(⟨m.1, h2⟩, ⟨m.2.1, h3⟩, ⟨m.2.2, h4⟩), mem_delF.mpr h1, rfl⟩
  choose f hf he using this
  rw [← card_attach]
  refine card_le_card_of_injOn (fun m => f m.1 m.2) (fun m _ => mem_coe.mpr (hf m.1 m.2)) fun m _ m' _ e => Subtype.ext ?_
  rw [← he m.1 m.2, ← he m'.1 m'.2]; simp only at e; rw [e]

lemma Vec.Family.del [Fintype A] [Fintype B] [Fintype X] {C : Vec A B X} {F : Finset (A × B × X)} (h : C.Family F) (p : A → Prop) (q : B → Prop) (r : X → Prop) :
    (C.del p q r).Family (delF F p q r) := by
  refine ⟨fun m hm => ?_, fun m hm m' hm' ne => ?_⟩
  · obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := h.1 _ (mem_delF.mp hm)
    exact ⟨y, h1, h2, h3, fun k hk => h4 k fun e => hk (Subtype.ext e), fun k hk => h5 k fun e => hk (Subtype.ext e), fun k hk => h6 k fun e => hk (Subtype.ext e)⟩
  · have := h.2 _ (mem_delF.mp hm) _ (mem_delF.mp hm') fun e => ne (by
      simp only [Prod.mk.injEq] at e; exact Prod.ext (Subtype.ext e.1) (Prod.ext (Subtype.ext e.2.1) (Subtype.ext e.2.2)))
    exact ⟨fun e => this.1 ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2⟩, fun e => this.2.1 ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2⟩,
      fun e => this.2.2 ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2⟩⟩

open Classical in
/-- **one cut** in a class with (UP) -/
lemma one_cut {Q : Class} (cl : Q.Closed) {f : ℕ → ℝ} (up : Q.UP f) {n : ℕ} [Fintype A] [Fintype B] [Fintype X] {C : Vec A B X} (hQ : Q n A B X C) (hn : AtMost n A B X)
    {F : Finset (A × B × X)} (hF : C.Family F) (E : E5 →ₗ[ℝ] ℝ) : ((F.filter fun m => 0 < E (C.a m.1) ∧ 0 < E (C.b m.2.1) ∧ E (C.x m.2.2) < 0).card : ℝ) ≤ f n := by
  refine le_trans ?_ (up n _ _ _ (C.del (fun i => 0 < E (C.a i)) (fun i => 0 < E (C.b i)) fun i => E (C.x i) < 0) (cl n A B X C hQ _ _ _)
    ⟨(Fintype.card_subtype_le _).trans hn.1, (Fintype.card_subtype_le _).trans hn.2.1, (Fintype.card_subtype_le _).trans hn.2.2⟩ ⟨E, fun i => i.2, fun i => i.2, fun i => i.2⟩ _ (hF.del _ _ _))
  exact_mod_cast card_delF F (fun i => 0 < E (C.a i)) (fun i => 0 < E (C.b i)) fun i => E (C.x i) < 0

/-- the sign of a form at a vector does not change when the vector is scaled -/
lemma unit_pos {E : E5 →ₗ[ℝ] ℝ} {v : E5} : (0 < E (unit v) → 0 < E v) ∧ (E (unit v) < 0 → E v < 0) := by
  have e : E (unit v) = ‖v‖⁻¹ * E v := by rw [unit, map_smul, smul_eq_mul]
  have h := inv_nonneg.mpr (norm_nonneg v)
  rw [e]
  exact ⟨fun p => by by_contra hc; push Not at hc; have := mul_nonpos_of_nonneg_of_nonpos h hc; linarith, fun p => by by_contra hc; push Not at hc; have := mul_nonneg h hc; linarith⟩

set_option maxHeartbeats 1000000 in
/-- **Theorem 20 of P1066** -/
theorem twenty {c : ℝ} (c0 : 0 < c) : Twenty c (dl c) := by
  classical
  intro f hf s0 r0 hs s1 hr r1
  have σ0 : 0 < Real.sin s0 := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_gt_three])
  have σ1 := Real.sin_le_one s0
  set σ := Real.sin s0 with hσ
  set η : ℝ := r0 * σ ^ 3 / 40 with hη
  have η0 : 0 < η := by positivity
  have σ3 : σ ^ 3 ≤ 1 := pow_le_one₀ σ0.le σ1
  have η1 : η ≤ r0 / 40 := by rw [hη]; nlinarith
  set r2 : ℝ := σ / 2 * η / 15 with hr2
  have r20 : 0 < r2 := by positivity
  have r2η : r2 ≤ η / 30 := by rw [hr2]; nlinarith [mul_le_mul_of_nonneg_right σ1 η0.le]
  have r2σ : r2 ≤ σ / 2 := by have : η ≤ 1 := by linarith
                              rw [hr2]; nlinarith [mul_le_mul_of_nonneg_left this σ0.le]
  obtain ⟨V, hV⟩ := cuts hs σ0 r20
  have vp : (0 : ℝ) < V.card + 1 := by positivity
  obtain ⟨n1, hn1⟩ := hf (c / 2 / (V.card + 1)) (by positivity)
  have hN := exists_nat_gt (1 / c)
  refine ⟨max (max n1 hN.choose) 1, fun Q cl up n hn A B X _ _ _ C g F cn hQ hF big W => ?_⟩
  have np : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  have npr : (0 : ℝ) < n := by exact_mod_cast np
  have fD := hF.pic g
  set D := C.pic g with hD
  have hn2 := hN.choose_spec
  set n2 := hN.choose
  rcases D.positive fD cn with h | ⟨l, la, lb, lx⟩
  · exfalso
    have : (n2 : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have h2 : 1 < c * n := by rw [div_lt_iff₀ c0] at hn2; nlinarith
    nlinarith
  have na : ∀ i, ‖D.a i‖ = 1 := fun i => unit_norm' fun e => by have := la i; change 0 < l (unit _) at this; rw [e, map_zero] at this; exact lt_irrefl _ this
  have nb : ∀ i, ‖D.b i‖ = 1 := fun i => unit_norm' fun e => by have := lb i; change 0 < l (unit _) at this; rw [e, map_zero] at this; exact lt_irrefl _ this
  have nx : ∀ i, ‖D.x i‖ = 1 := fun i => unit_norm' fun e => by have := lx i; change 0 < l (unit _) at this; rw [e, map_zero] at this; exact lt_irrefl _ this
  let E : E5 → (E5 →ₗ[ℝ] ℝ) := fun v => (innerSL ℝ v).toLinearMap ∘ₗ g.toLinearMap
  let Z : E5 → Finset (A × B × X) := fun v => F.filter fun m => 0 < E v (C.a m.1) ∧ 0 < E v (C.b m.2.1) ∧ E v (C.x m.2.2) < 0
  let F1 := F.filter fun m => ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ‖D.x m.2.2 - (α • D.a m.1 + β • D.b m.2.1)‖ ≤ r2
  -- Step 1
  have few : (F.card : ℝ) ≤ F1.card + c / 2 * (n : ℝ) ^ 2 := by
    have sub : F ⊆ F1 ∪ V.biUnion Z := fun m hm => by
      rcases hV _ _ (D.x m.2.2) (na m.1) (nb m.2.1) (nx m.2.2).le (W m hm).1 with h | ⟨v, hv, h1, h2, h3⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hm, h⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hm, ?_, ?_, ?_⟩⟩)
        · exact (unit_pos (E := (innerSL ℝ v).toLinearMap)).1 h1
        · exact (unit_pos (E := (innerSL ℝ v).toLinearMap)).1 h2
        · exact (unit_pos (E := (innerSL ℝ v).toLinearMap)).2 h3
    have h1 : (F.card : ℝ) ≤ F1.card + ∑ v ∈ V, ((Z v).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have h2 : ∑ v ∈ V, ((Z v).card : ℝ) ≤ V.card * (c / 2 / (V.card + 1) * (n : ℝ) ^ 2) := by
      refine (sum_le_sum fun v _ => (one_cut cl up hQ cn hF (E v)).trans (hn1 n (((le_max_left _ _).trans (le_max_left _ _)).trans hn))).trans ?_
      rw [sum_const, nsmul_eq_mul]
    have h3 : (V.card : ℝ) * (c / 2 / (V.card + 1) * (n : ℝ) ^ 2) ≤ c / 2 * (n : ℝ) ^ 2 := by
      have e : (V.card : ℝ) * (c / 2 / (V.card + 1) * (n : ℝ) ^ 2) = c / 2 * (n : ℝ) ^ 2 * (V.card / (V.card + 1)) := by field_simp
      rw [e]; exact mul_le_of_le_one_right (by positivity) ((div_le_one vp).mpr (by linarith))
    linarith
  have big1 : c / 2 * (n : ℝ) ^ 2 ≤ F1.card := by linarith
  have sF : F1 ⊆ F := filter_subset _ _
  -- Step 2
  have num : ∀ m ∈ F1, ∃ α β : ℝ, σ / 2 ≤ α ∧ σ / 2 ≤ β ∧ α ≤ 2 / σ ∧ β ≤ 2 / σ ∧ ‖D.x m.2.2 - (α • D.a m.1 + β • D.b m.2.1)‖ ≤ r2 := fun m hm => by
    obtain ⟨hmF, α, β, a0, b0, h⟩ := mem_filter.mp hm
    obtain ⟨w1, w2, w3⟩ := W m hmF
    have p1 := w3.symm.comb hs (nx _) (nb _) 1 (-β)
    have p2 := w2.symm.comb hs (nx _) (na _) 1 (-α)
    have p3 := w1.comb hs (na _) (nb _) α β
    have p4 := w1.symm.comb hs (nb _) (na _) β α
    rw [abs_one, one_mul, ← hσ] at p1 p2
    rw [← hσ, abs_of_nonneg a0] at p3
    rw [← hσ, abs_of_nonneg b0, add_comm] at p4
    have q1 : ‖(1 : ℝ) • D.x m.2.2 + (-β) • D.b m.2.1‖ ≤ r2 + α := by
      have e : (1 : ℝ) • D.x m.2.2 + (-β) • D.b m.2.1 = (D.x m.2.2 - (α • D.a m.1 + β • D.b m.2.1)) + α • D.a m.1 := by module
      rw [e]; refine (norm_add_le _ _).trans (add_le_add h (le_of_eq ?_))
      rw [norm_smul, na, Real.norm_eq_abs, abs_of_nonneg a0, mul_one]
    have q2 : ‖(1 : ℝ) • D.x m.2.2 + (-α) • D.a m.1‖ ≤ r2 + β := by
      have e : (1 : ℝ) • D.x m.2.2 + (-α) • D.a m.1 = (D.x m.2.2 - (α • D.a m.1 + β • D.b m.2.1)) + β • D.b m.2.1 := by module
      rw [e]; refine (norm_add_le _ _).trans (add_le_add h (le_of_eq ?_))
      rw [norm_smul, nb, Real.norm_eq_abs, abs_of_nonneg b0, mul_one]
    have q3 : ‖α • D.a m.1 + β • D.b m.2.1‖ ≤ 2 := by
      have := norm_sub_norm_le (α • D.a m.1 + β • D.b m.2.1) (D.x m.2.2)
      rw [norm_sub_rev, nx] at this; linarith
    exact ⟨α, β, by linarith, by linarith, by rw [le_div_iff₀ σ0]; linarith, by rw [le_div_iff₀ σ0]; linarith, h⟩
  -- Steps 3 and 4
  obtain ⟨y, G', sG, hG', tri⟩ := one_hub (fD.2.mono sF) np cn c0 big1
  obtain ⟨P, dP, yP, hP⟩ := (fD.mono ((filter_subset (fun m => m.2.2 = y) F1).trans sF)).fan23 η0 (by positivity : 0 < σ / 2) y (nx y) fun m hm => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hm
    obtain ⟨α, β, a1, b1, _, _, h⟩ := num m h1
    rw [h2] at h
    exact ⟨h2, α, β, a1, by linarith, h⟩
  have at_y : ∀ i j, (i, j, y) ∈ F1 → far (D.a i) P ≤ η ∧ far (D.b j) P ≤ 5 * η / σ ^ 2 := fun i j h => by
    have fa := hP _ (mem_filter.mpr ⟨h, rfl⟩)
    refine ⟨fa, ?_⟩
    obtain ⟨α, β, a1, b1, a2, _, h⟩ := num _ h
    simp only at h fa
    have e : β • D.b j = D.x y + ((-1 : ℝ) • (D.x y - (α • D.a i + β • D.b j)) + (-α) • D.a i) := by module
    have g1 := far_add (D.x y) ((-1 : ℝ) • (D.x y - (α • D.a i + β • D.b j)) + (-α) • D.a i) P
    have g2 := far_add ((-1 : ℝ) • (D.x y - (α • D.a i + β • D.b j))) ((-α) • D.a i) P
    have g3 := far_le_norm (D.x y - (α • D.a i + β • D.b j)) P
    rw [far_smul, far_smul, abs_neg, abs_neg, abs_one, one_mul, abs_of_nonneg (by linarith : 0 ≤ α)] at g2
    rw [← e, far_smul, abs_of_nonneg (by linarith : 0 ≤ β), far_mem yP] at g1
    have g4 := mul_le_mul a2 fa (far_nonneg _ _) (by positivity)
    have g5 := mul_le_mul_of_nonneg_right b1 (far_nonneg (D.b j) P)
    have g6 : σ / 2 * far (D.b j) P ≤ r2 + 2 / σ * η := by linarith
    have g7 : r2 + 2 / σ * η ≤ 5 / 2 * η / σ := by
      have : 5 / 2 * η / σ = 2 / σ * η + η / 2 / σ := by ring
      rw [this]; have : η / 2 ≤ η / 2 / σ := by rw [le_div_iff₀ σ0]; nlinarith
      linarith
    have g8 := g6.trans g7
    rw [le_div_iff₀ σ0] at g8
    rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨P, dP, G', sG.trans sF, hG', fun m hm => ?_⟩
  obtain ⟨⟨j, hj⟩, i, hi⟩ := tri m hm
  have fa := (at_y _ _ hj).1
  have fb := (at_y _ _ hi).2
  have w1 : 5 * η / σ ^ 2 ≤ r0 / 8 := by rw [div_le_iff₀ (by positivity), hη]; nlinarith [mul_le_mul_of_nonneg_left σ1 (by positivity : 0 ≤ r0 * σ ^ 2)]
  refine ⟨fa.trans (by linarith), fb.trans (by linarith), ?_⟩
  obtain ⟨α, β, a1, b1, a2, b2, h⟩ := num m (sG hm)
  have e : D.x m.2.2 = (D.x m.2.2 - (α • D.a m.1 + β • D.b m.2.1)) + (α • D.a m.1 + β • D.b m.2.1) := by abel
  have g1 := far_add (D.x m.2.2 - (α • D.a m.1 + β • D.b m.2.1)) (α • D.a m.1 + β • D.b m.2.1) P
  have g2 := far_add (α • D.a m.1) (β • D.b m.2.1) P
  have g3 := far_le_norm (D.x m.2.2 - (α • D.a m.1 + β • D.b m.2.1)) P
  rw [← e] at g1
  rw [far_smul, far_smul, abs_of_nonneg (by linarith : 0 ≤ α), abs_of_nonneg (by linarith : 0 ≤ β)] at g2
  have g4 := mul_le_mul a2 fa (far_nonneg _ _) (by positivity)
  have g5 := mul_le_mul b2 fb (far_nonneg _ _) (by positivity)
  have g6 : 2 / σ * η + 2 / σ * (5 * η / σ ^ 2) ≤ 12 * η / σ ^ 3 := by
    have e1 : 2 / σ * η + 2 / σ * (5 * η / σ ^ 2) = (2 * σ ^ 2 * η + 10 * η) / σ ^ 3 := by field_simp; ring
    rw [e1]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : σ ^ 2 ≤ 1 := pow_le_one₀ σ0.le σ1
    nlinarith
  have g7 : 12 * η / σ ^ 3 = 12 / 40 * r0 := by rw [hη]; field_simp; try norm_num
  linarith
end Shapes.Bend
#print axioms Shapes.Bend.twenty
