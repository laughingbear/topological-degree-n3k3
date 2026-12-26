import MThree.Halve

/-!
# P833, Theorem 9 (weak form): all but `ε n²` members are additive up to `L` places
-/
open Finset
namespace Shapes.MThree
namespace Sys
variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X]

open Classical in
/-- place of an element in its group -/
noncomputable def rk {T : Type} [Fintype T] (a : T → ℝ) (p : T) : ℕ := (univ.filter fun p' => a p' < a p).card

lemma rk_lt {T : Type} [Fintype T] {a : T → ℝ} {p p' : T} (h : a p < a p') : rk a p < rk a p' := by
  classical
  refine card_lt_card ⟨fun x hx => ?_, fun hh => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans h⟩
  · exact lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ p, h⟩))).2

lemma rk_mono {T : Type} [Fintype T] {a : T → ℝ} {p p' : T} (h : a p ≤ a p') : rk a p ≤ rk a p' := by
  rcases h.eq_or_lt with h | h
  · unfold rk; rw [h]
  · exact (rk_lt h).le

lemma rk_inj {T : Type} [Fintype T] {a : T → ℝ} (ia : Function.Injective a) : Function.Injective (rk a) := fun p p' h => by
  rcases lt_trichotomy (a p) (a p') with l | l | l
  · have := rk_lt l; omega
  · exact ia l
  · have := rk_lt l; omega

lemma rk_card {T : Type} [Fintype T] {a : T → ℝ} (p : T) : rk a p < Fintype.card T := by
  classical
  rw [← card_univ]
  exact card_lt_card ⟨subset_univ _, fun h => lt_irrefl _ (mem_filter.mp (h (mem_univ p))).2⟩

open Classical in
/-- blocks of `K` consecutive elements -/
noncomputable def blk {T : Type} [Fintype T] (a : T → ℝ) (K β : ℕ) : Finset T := univ.filter fun p => rk a p / K = β

lemma mem_blk {T : Type} [Fintype T] {a : T → ℝ} {K β : ℕ} {p : T} : p ∈ blk a K β ↔ rk a p / K = β := by unfold blk; simp

lemma blk_card {T : Type} [Fintype T] {a : T → ℝ} (ia : Function.Injective a) {K : ℕ} (hK : 0 < K) (β : ℕ) : (blk a K β).card ≤ K := by
  classical
  have := card_le_card_of_injOn (s := blk a K β) (t := Ico (β * K) (β * K + K)) (rk a) (fun p hp => ?_) ((rk_inj ia).injOn)
  · simpa using this
  · have := mem_blk.mp hp
    rw [mem_coe, mem_Ico, ← this]
    exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hK⟩

/-- the elementary inequality for one box -/
lemma box_num {k B U V c : ℝ} (hk : 1 ≤ k) (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V) (h : B ≤ k ^ 2) (h1 : c ≤ 39 * (Real.sqrt (B * V * U) + B + V + U)) (h2 : c ≤ U * V) :
    c ≤ 117 * k * (U + V) := by
  have k0 : 0 < k := by linarith
  rcases le_total (U * V) (k ^ 2) with l | l
  · have : U ≤ k ∨ V ≤ k := by
      by_contra hh; push Not at hh
      nlinarith [mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)]
    rcases this with l' | l'
    · nlinarith [mul_le_mul_of_nonneg_right l' hV, mul_nonneg k0.le hU]
    · nlinarith [mul_le_mul_of_nonneg_left l' hU, mul_nonneg k0.le hV]
  · have a : k ≤ U + V := by
      apply abs_le_of_sq_le_sq' _ (by linarith) |>.2
      nlinarith [mul_nonneg hU hV]
    have b : Real.sqrt (B * V * U) ≤ k * (U + V) := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have e1 : B * V * U ≤ k ^ 2 * (V * U) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h (mul_nonneg hV hU)
      have e2 : k ^ 2 * (V * U) ≤ k ^ 2 * (U + V) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hU hV]) (by positivity)
      nlinarith
    have c1 : B ≤ k * (U + V) := h.trans (by nlinarith [mul_le_mul_of_nonneg_left a k0.le])
    have d1 : V + U ≤ k * (U + V) := by nlinarith [mul_le_mul_of_nonneg_right hk (add_nonneg hU hV)]
    linarith

/-- members of one block and one class -/
lemma block (S : Sys P Q X) (κ β : ℕ) (N : Finset (P × Q × X)) (hN : N ⊆ S.M) (hb : ∀ m ∈ N, m.1 ∈ blk S.a (2 ^ κ) β)
    (h1 : ∀ m ∈ N, 2 ^ κ ≤ S.Dp m) (h2 : ∀ m ∈ N, S.Dq m < 2 * 2 ^ κ) (h3 : ∀ m ∈ N, S.Dx m < 2 * 2 ^ κ) :
    (N.card : ℝ) ≤ 117 * Real.sqrt (2 ^ κ) * (κ + 4) * (Fintype.card X + Fintype.card Q) := by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨m0, hm0⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  obtain ⟨p0, hp0, pmin⟩ := (blk S.a (2 ^ κ) β).exists_min_image S.a ⟨_, hb m0 hm0⟩
  set B := blk S.a (2 ^ κ) β with hBdef
  have cB : B.card ≤ 2 ^ κ := blk_card S.ia (by positivity) β
  let u : P × Q × X → X ⊕ Q := fun m => Sum.inl m.2.2
  let v : P × Q × X → X ⊕ Q := fun m => Sum.inr m.2.1
  let val : X ⊕ Q → ℝ := Sum.elim (fun x => S.d x - S.a p0) S.b
  have inj : Function.Injective val := by
    rintro (x | q) (x' | q') h <;> simp only [val, Sum.elim_inl, Sum.elim_inr] at h
    · rw [S.id (by linarith : S.d x = S.d x')]
    · exact absurd (by linarith) (S.gen p0 q' x)
    · exact absurd (by linarith) (S.gen p0 q x')
    · rw [S.ib h]
  have low : ∀ m ∈ N, S.a m.1 - S.s m < S.a p0 := fun m hm => by
    by_contra hh; push Not at hh
    -- otherwise all the elements counted by `Dp` lie in the block
    have : S.Dp m < B.card := by
      unfold Dp
      refine card_lt_card ⟨fun p hp => ?_, fun h => ?_⟩
      · obtain ⟨_, a1, a2⟩ := mem_filter.mp hp
        have r1 := mem_blk.mp hp0
        have r2 := mem_blk.mp (hb m hm)
        have l1 := rk_mono (a := S.a) (hh.trans a1.le)
        have l2 := rk_mono (a := S.a) a2.le
        exact mem_blk.mpr (le_antisymm (r2 ▸ Nat.div_le_div_right l2) (r1 ▸ Nat.div_le_div_right l1))
      · exact lt_irrefl _ (mem_filter.mp (h (hb m hm))).2.2
    have := h1 m hm; omega
  have lt : ∀ m ∈ N, val (u m) < val (v m) := fun m hm => by
    have := low m hm
    simp only [val, u, v, Sum.elim_inl, Sum.elim_inr]; unfold s at this; linarith
  have k1 : (1 : ℝ) ≤ Real.sqrt (2 ^ κ) := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
  have ksq : Real.sqrt (2 ^ κ) ^ 2 = 2 ^ κ := Real.sq_sqrt (by positivity)
  have box : ∀ A A' : Finset (X ⊕ Q), (∀ s ∈ A, ∀ t ∈ A', val s < val t) → (cnt N u v A A' : ℝ) ≤ 117 * Real.sqrt (2 ^ κ) * (A.card + A'.card) := by
    intro A A' h
    let E : Finset X := univ.filter fun x => Sum.inl x ∈ A
    let D : Finset Q := univ.filter fun q => Sum.inr q ∈ A'
    have cE : E.card ≤ A.card := card_le_card_of_injOn Sum.inl (fun x hx => (mem_filter.mp hx).2) Sum.inl_injective.injOn
    have cD : D.card ≤ A'.card := card_le_card_of_injOn Sum.inr (fun x hx => (mem_filter.mp hx).2) Sum.inr_injective.injOn
    have mm : ∀ m ∈ N.filter fun m => u m ∈ A ∧ v m ∈ A', m.1 ∈ B ∧ m.2.1 ∈ D ∧ m.2.2 ∈ E := fun m hm => by
      obtain ⟨a1, a2, a3⟩ := mem_filter.mp hm
      exact ⟨hb m a1, mem_filter.mpr ⟨mem_univ _, a3⟩, mem_filter.mpr ⟨mem_univ _, a2⟩⟩
    have b1 := S.box B D E (fun p hp q hq x hx => by
      have := h _ (mem_filter.mp hx).2 _ (mem_filter.mp hq).2
      have := pmin p hp
      simp only [val, Sum.elim_inl, Sum.elim_inr] at *; linarith) (N.filter fun m => u m ∈ A ∧ v m ∈ A') ((filter_subset _ _).trans hN) mm
    have b2 : (N.filter fun m => u m ∈ A ∧ v m ∈ A').card ≤ E.card * D.card := by
      rw [← card_product]
      refine card_le_card_of_injOn (fun m => (m.2.2, m.2.1)) (fun m hm => mem_product.mpr ⟨(mm m hm).2.2, (mm m hm).2.1⟩) fun m hm m' hm' e => ?_
      by_contra hne
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact (S.dis m (hN (mem_filter.mp hm).1) m' (hN (mem_filter.mp hm').1) hne).2.2 ⟨e2, e1⟩
    have := box_num (k := Real.sqrt (2 ^ κ)) (B := B.card) (U := E.card) (V := D.card) (c := cnt N u v A A') k1 (by positivity) (by positivity) (by positivity)
      (by rw [ksq]; exact_mod_cast cB) b1 (by exact_mod_cast b2)
    refine this.trans ?_
    have e1 : (E.card : ℝ) ≤ A.card := by exact_mod_cast cE
    have e2 : (D.card : ℝ) ≤ A'.card := by exact_mod_cast cD
    gcongr
  have cl := close (N := N) (u := u) (v := v) (val := val) (C := 117 * Real.sqrt (2 ^ κ)) inj (by positivity) lt box (κ + 2) univ (fun m hm => by
    have sub : (univ.filter fun t => val (u m) < val t ∧ val t < val (v m)) ⊆
        ((univ.filter fun x => S.d m.2.2 < S.d x ∧ S.d x < S.d m.2.2 + S.s m).image Sum.inl) ∪
        ((univ.filter fun q => S.b m.2.1 - S.s m < S.b q ∧ S.b q < S.b m.2.1).image Sum.inr) := by
      have l := pmin _ (hb m hm)
      rintro (x | q) ht <;> obtain ⟨_, t1, t2⟩ := mem_filter.mp ht <;> simp only [val, u, v, Sum.elim_inl, Sum.elim_inr] at t1 t2
      · refine mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, by linarith, ?_⟩)); unfold s; linarith
      · refine mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, ?_, t2⟩)); unfold s; linarith
    refine (card_le_card sub).trans_lt ((card_union_le _ _).trans_lt ?_)
    rw [card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective]
    have a1 := h2 m hm; have a2 := h3 m hm
    unfold Dq at a1; unfold Dx at a2
    rw [pow_add]; omega) _ univ (subset_univ _) le_rfl
  have e : cnt N u v univ univ = N.card := by unfold cnt; congr 1; ext m; simp
  rw [e, card_univ, Fintype.card_sum] at cl
  refine cl.trans (le_of_eq ?_)
  push_cast; ring

/-- one class: `Dp` between `2^κ` and `2^(κ+1)`, the two others not above it -/
lemma klass (S : Sys P Q X) (κ n : ℕ) (cp : Fintype.card P ≤ n) (cq : Fintype.card Q ≤ n) (cx : Fintype.card X ≤ n) (N : Finset (P × Q × X)) (hN : N ⊆ S.M)
    (h1 : ∀ m ∈ N, 2 ^ κ ≤ S.Dp m) (h2 : ∀ m ∈ N, S.Dq m < 2 * 2 ^ κ) (h3 : ∀ m ∈ N, S.Dx m < 2 * 2 ^ κ) :
    (N.card : ℝ) ≤ 468 * ((κ + 4) * (Real.sqrt 2)⁻¹ ^ κ) * n ^ 2 := by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨m0, hm0⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  have Kn : 2 ^ κ ≤ n := by
    refine (h1 m0 hm0).trans (le_trans ?_ cp)
    unfold Dp; rw [← card_univ]; exact card_le_card (subset_univ _)
  have K0 : 0 < 2 ^ κ := by positivity
  have cov : N ⊆ (range (n / 2 ^ κ + 1)).biUnion fun β => N.filter fun m => m.1 ∈ blk S.a (2 ^ κ) β := fun m hm =>
    mem_biUnion.mpr ⟨rk S.a m.1 / 2 ^ κ, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((rk_card m.1).le.trans cp))), mem_filter.mpr ⟨hm, mem_blk.mpr rfl⟩⟩
  have c1 : (N.card : ℝ) ≤ ∑ β ∈ range (n / 2 ^ κ + 1), ((N.filter fun m => m.1 ∈ blk S.a (2 ^ κ) β).card : ℝ) := by
    exact_mod_cast (card_le_card cov).trans card_biUnion_le
  have c2 : ∀ β ∈ range (n / 2 ^ κ + 1), ((N.filter fun m => m.1 ∈ blk S.a (2 ^ κ) β).card : ℝ) ≤ 117 * Real.sqrt (2 ^ κ) * (κ + 4) * (2 * n) := fun β _ => by
    refine (block S κ β _ ((filter_subset _ _).trans hN) (fun m hm => (mem_filter.mp hm).2) (fun m hm => h1 m (mem_filter.mp hm).1)
      (fun m hm => h2 m (mem_filter.mp hm).1) (fun m hm => h3 m (mem_filter.mp hm).1)).trans ?_
    have a : (Fintype.card X : ℝ) ≤ n := by exact_mod_cast cx
    have b : (Fintype.card Q : ℝ) ≤ n := by exact_mod_cast cq
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have c3 := c1.trans (sum_le_card_nsmul _ _ _ c2)
  rw [card_range, nsmul_eq_mul] at c3
  have c4 : ((n / 2 ^ κ + 1 : ℕ) : ℝ) ≤ 2 * n / 2 ^ κ := by
    rw [le_div_iff₀ (by positivity)]
    have : (n / 2 ^ κ + 1) * 2 ^ κ ≤ 2 * n := by have := Nat.div_mul_le_self n (2 ^ κ); nlinarith
    exact_mod_cast this
  refine c3.trans ((mul_le_mul_of_nonneg_right c4 (by positivity)).trans (le_of_eq ?_))
  have r0 : (Real.sqrt 2) ≠ 0 := by positivity
  have e1 : Real.sqrt (2 ^ κ) = Real.sqrt 2 ^ κ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have e2 : (2 : ℝ) ^ κ = Real.sqrt 2 ^ κ * Real.sqrt 2 ^ κ := by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  rw [e1, inv_pow, e2]
  field_simp; ring

lemma tail (ε : ℝ) (hε : 0 < ε) : ∃ κ0 : ℕ, ∀ T : Finset ℕ, (∀ κ ∈ T, κ0 ≤ κ) → ∑ κ ∈ T, 468 * (((κ : ℝ) + 4) * (Real.sqrt 2)⁻¹ ^ κ) ≤ ε := by
  have r1 : ‖(Real.sqrt 2)⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 r1
  have s2 := (summable_geometric_of_norm_lt_one r1).mul_left 4
  have s3 := (s1.add s2).mul_left 468
  have s4 : Summable fun κ : ℕ => 468 * (((κ : ℝ) + 4) * (Real.sqrt 2)⁻¹ ^ κ) := s3.congr fun κ => by ring
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp s4 ε hε
  refine ⟨F.sup _root_.id + 1, fun T hT => ?_⟩
  refine (le_abs_self _).trans (hF T (disjoint_left.mpr fun κ h h' => ?_)).le
  have := hT κ h
  have := le_sup (f := _root_.id) h'
  simp only [id_eq] at this; omega

/-- members with `Dp` large and not below the two others -/
lemma near_p (ε : ℝ) (hε : 0 < ε) : ∃ L : ℕ, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (S : Sys P Q X) (n : ℕ), Fintype.card P ≤ n → Fintype.card Q ≤ n →
    Fintype.card X ≤ n → ∀ N ⊆ S.M, (∀ m ∈ N, L ≤ S.Dp m ∧ S.Dq m ≤ S.Dp m ∧ S.Dx m ≤ S.Dp m) → (N.card : ℝ) ≤ ε * n ^ 2 := by
  classical
  obtain ⟨κ0, h0⟩ := tail ε hε
  refine ⟨2 ^ κ0, fun P Q X _ _ _ S n cp cq cx N hN hD => ?_⟩
  let T := N.image fun m => Nat.log 2 (S.Dp m)
  have pos : ∀ m ∈ N, S.Dp m ≠ 0 := fun m hm => by have := (hD m hm).1; have : 0 < 2 ^ κ0 := by positivity
                                                   omega
  have cov : N ⊆ T.biUnion fun κ => N.filter fun m => Nat.log 2 (S.Dp m) = κ := fun m hm =>
    mem_biUnion.mpr ⟨_, mem_image_of_mem _ hm, mem_filter.mpr ⟨hm, rfl⟩⟩
  have c1 : (N.card : ℝ) ≤ ∑ κ ∈ T, ((N.filter fun m => Nat.log 2 (S.Dp m) = κ).card : ℝ) := by
    exact_mod_cast (card_le_card cov).trans card_biUnion_le
  refine c1.trans ((sum_le_sum fun κ _ => klass S κ n cp cq cx _ ((filter_subset _ _).trans hN) (fun m hm => ?_) (fun m hm => ?_) fun m hm => ?_).trans ?_)
  · obtain ⟨a, b⟩ := mem_filter.mp hm
    rw [← b]; exact Nat.pow_log_le_self 2 (pos m a)
  · obtain ⟨a, b⟩ := mem_filter.mp hm
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (S.Dp m)
    rw [b, Nat.pow_succ] at this; have := (hD m a).2.1; omega
  · obtain ⟨a, b⟩ := mem_filter.mp hm
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (S.Dp m)
    rw [b, Nat.pow_succ] at this; have := (hD m a).2.2; omega
  · rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right (h0 T fun κ hκ => ?_) (by positivity)
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hκ
    exact Nat.le_log_of_pow_le (by norm_num) (hD m hm).1

lemma swap_Dp (S : Sys P Q X) (m : P × Q × X) : S.swap.Dp (e1 P Q X m) = S.Dq m := by
  unfold Dp Dq s; congr! 4 <;> simp [swap, e1, add_comm]
lemma swap_Dq (S : Sys P Q X) (m : P × Q × X) : S.swap.Dq (e1 P Q X m) = S.Dp m := by
  unfold Dp Dq s; congr! 4 <;> simp [swap, e1, add_comm]
lemma swap_Dx (S : Sys P Q X) (m : P × Q × X) : S.swap.Dx (e1 P Q X m) = S.Dx m := by
  unfold Dx s; congr! 4 <;> simp [swap, e1, add_comm]
lemma dual_s (S : Sys P Q X) (m : P × Q × X) : S.dual.s (e2 P Q X m) = S.s m := by
  unfold s; simp only [dual, e2, Equiv.coe_fn_mk]; ring
lemma dual_Dp (S : Sys P Q X) (m : P × Q × X) : S.dual.Dp (e2 P Q X m) = S.Dx m := by
  unfold Dp Dx; rw [dual_s]
  refine congrArg card (Finset.ext fun x => ?_); rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, dual, e2, Equiv.coe_fn_mk]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
lemma dual_Dx (S : Sys P Q X) (m : P × Q × X) : S.dual.Dx (e2 P Q X m) = S.Dp m := by
  unfold Dp Dx; rw [dual_s]
  refine congrArg card (Finset.ext fun x => ?_); rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, dual, e2, Equiv.coe_fn_mk]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
lemma dual_Dq (S : Sys P Q X) (m : P × Q × X) : S.dual.Dq (e2 P Q X m) = S.Dq m := by
  unfold Dq; rw [dual_s]; rfl

/-- **Theorem 9, weak form.** -/
theorem near (ε : ℝ) (hε : 0 < ε) : ∃ L : ℕ, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (S : Sys P Q X) (n : ℕ), Fintype.card P ≤ n → Fintype.card Q ≤ n →
    Fintype.card X ≤ n → ∀ N ⊆ S.M, (∀ m ∈ N, L ≤ S.Dp m ∨ L ≤ S.Dq m ∨ L ≤ S.Dx m) → (N.card : ℝ) ≤ ε * n ^ 2 := by
  classical
  obtain ⟨L, hL⟩ := near_p (ε / 3) (by linarith)
  refine ⟨L, fun P Q X _ _ _ S n cp cq cx N hN hD => ?_⟩
  let A := N.filter fun m => S.Dq m ≤ S.Dp m ∧ S.Dx m ≤ S.Dp m
  let B := N.filter fun m => S.Dp m ≤ S.Dq m ∧ S.Dx m ≤ S.Dq m
  let C := N.filter fun m => S.Dp m ≤ S.Dx m ∧ S.Dq m ≤ S.Dx m
  have cov : N ⊆ (A ∪ B) ∪ C := fun m hm => by
    simp only [A, B, C, mem_union, mem_filter, hm, true_and]
    rcases le_total (S.Dp m) (S.Dq m) with h | h <;> rcases le_total (S.Dq m) (S.Dx m) with h' | h' <;> rcases le_total (S.Dp m) (S.Dx m) with h'' | h'' <;> omega
  have a := hL P Q X S n cp cq cx A ((filter_subset _ _).trans hN) fun m hm => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hm
    exact ⟨by have := hD m h1; omega, h2, h3⟩
  have b := hL Q P X S.swap n cq cp cx (B.map (e1 P Q X).toEmbedding) (map_subset_map.mpr ((filter_subset _ _).trans hN)) fun m hm => by
    obtain ⟨m, hm', rfl⟩ := mem_map.mp hm
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hm'
    show L ≤ S.swap.Dp (e1 P Q X m) ∧ S.swap.Dq (e1 P Q X m) ≤ S.swap.Dp (e1 P Q X m) ∧ S.swap.Dx (e1 P Q X m) ≤ S.swap.Dp (e1 P Q X m)
    rw [swap_Dp, swap_Dq, swap_Dx]
    exact ⟨by have := hD m h1; omega, h2, h3⟩
  have c := hL X Q P S.dual n cx cq cp (C.map (e2 P Q X).toEmbedding) (map_subset_map.mpr ((filter_subset _ _).trans hN)) fun m hm => by
    obtain ⟨m, hm', rfl⟩ := mem_map.mp hm
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hm'
    show L ≤ S.dual.Dp (e2 P Q X m) ∧ S.dual.Dq (e2 P Q X m) ≤ S.dual.Dp (e2 P Q X m) ∧ S.dual.Dx (e2 P Q X m) ≤ S.dual.Dp (e2 P Q X m)
    rw [dual_Dp, dual_Dq, dual_Dx]
    exact ⟨by have := hD m h1; omega, h3, h2⟩
  rw [card_map] at b c
  have d : (N.card : ℝ) ≤ A.card + B.card + C.card := by
    exact_mod_cast (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  linarith

end Sys
end Shapes.MThree
#print axioms Shapes.MThree.Sys.near
