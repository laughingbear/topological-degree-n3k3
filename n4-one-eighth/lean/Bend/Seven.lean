import Bend.Final
import Bend.Near
import Bend.Fan

/-!
# P1063, Theorem 7
-/
open Finset Filter Topology
namespace Shapes.Bend

section
variable {A B X : Type}

/-- a convex shape in an affine picture `T` of the points `a^`, as a sum form -/
theorem Shape.sf' (S : Shape A B X) {F : Finset (A × B × X)} (hF : ∀ m ∈ F, S.Member m) (fam : NoShare F) (T : E4 ≃ᵃ[ℝ] E4) :
    ∃ l : E4 →ₗ[ℝ] ℝ, SF (fun i => T (S.ahat i)) (fun j => T.linear (S.bhat j) - T 0) (fun k => T.linear (lift (S.wx k) 1)) l F := by
  let g : E4 ≃ₗ[ℝ] E4 := T.linear
  let c : E4 := T 0
  have Tz : ∀ z, T z = g z + c := fun z => by
    have := T.map_vadd 0 z
    simp only [vadd_eq_add, add_zero] at this
    exact this
  have pa := S.above
  have pb : ∀ j, 0 < -S.tb j := fun j => by have := S.below j; linarith
  have c4 : ∀ (w : P3) (t : ℝ), (lift w t) 3 = 1 / t := fun w t => by simp [lift]
  show ∃ l : E4 →ₗ[ℝ] ℝ, SF (fun i => T (S.ahat i)) (fun j => g (S.bhat j) - c) (fun k => g (lift (S.wx k) 1)) l F
  refine ⟨cr 3 ∘ₗ g.symm.toLinearMap, fam, fun m hm => ?_, fun k => ?_, fun i j => ?_⟩
  · obtain ⟨y, k, h1, h2, h3, h4, h5, h6⟩ := hF m hm
    -- the function `u(z) = y(z1, z2, z3, 0) + k z4`
    let u0 : E4 →ₗ[ℝ] ℝ := (form (y ∘ₗ (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ ℝ ℝ)))) k) ∘ₗ toV.toLinearMap
    set κ := y (0, 0, 0, 1) with hκ
    have uv : ∀ (w : P3) (t s : ℝ), t ≠ 0 → u0 (lift w t) = 1 / t * (y (at4 w s) + k - s * κ) := fun w t s ht => by
      have e : toV (lift w t) = pt4 (1 / t) w 1 := by unfold lift pt4; rw [map_smul]; rfl
      have e2 : at4 w s = at4 w 0 + s • ((0, 0, 0, 1) : V4) := by simp [at4]
      have e3 : y (at4 w 0) = (y ∘ₗ (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ ℝ ℝ)))) w := rfl
      show form _ k (toV (lift w t)) = _
      rw [e, form_pt, e2, map_add, map_smul, smul_eq_mul, e3]; ring
    have ua : ∀ i, u0 (S.ahat i) + κ = 1 / S.ta i * (y (at4 (S.wa i) (S.ta i)) + k) := fun i => by
      rw [Shape.ahat, uv _ _ (S.ta i) (pa i).ne']; have := (pa i).ne'; field_simp; ring
    have ub : ∀ j, u0 (S.bhat j) - κ = 1 / -S.tb j * (y (at4 (S.wb j) (S.tb j)) + k) := fun j => by
      rw [Shape.bhat, uv _ _ (S.tb j) (pb j).ne']; have := (S.below j).ne; field_simp; ring
    have ux : ∀ l, u0 (lift (S.wx l) 1) = y (at4 (S.wx l) 0) + k := fun l => by rw [uv _ _ 0 one_ne_zero]; ring
    have gg : ∀ z, (u0 ∘ₗ g.symm.toLinearMap) (g z) = u0 z := fun z => by simp
    refine ⟨u0 ∘ₗ g.symm.toLinearMap, κ - (u0 ∘ₗ g.symm.toLinearMap) c, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [Tz, map_add, gg]; have := ua m.1; rw [h1, mul_zero] at this; linarith
    · simp only [map_sub, gg]; have := ub m.2.1; rw [h2, mul_zero] at this; linarith
    · simp only [gg]; rw [ux, h3]
    · simp only [Tz, map_add, gg]; have := ua i; have := mul_pos (one_div_pos.mpr (pa i)) (h4 i hi); linarith
    · simp only [map_sub, gg]; have := ub i; have := mul_pos (one_div_pos.mpr (pb i)) (h5 i hi); linarith
    · simp only [gg]; rw [ux]; exact h6 i hi
  · simp [cr_apply, c4]
  · have e : T (S.ahat i) + (g (S.bhat j) - c) = g (S.ahat i + S.bhat j) := by rw [Tz, map_add]; abel
    rw [e]
    have : (cr 3 ∘ₗ g.symm.toLinearMap) (g (S.ahat i + S.bhat j)) = 1 / S.ta i + 1 / -S.tb j := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_add, cr_apply, Shape.ahat, Shape.bhat, c4]
    rw [this]; exact add_pos (one_div_pos.mpr (pa i)) (one_div_pos.mpr (pb j))

theorem Shape.sf (S : Shape A B X) {F : Finset (A × B × X)} (hF : ∀ m ∈ F, S.Member m) (fam : NoShare F) (T : E4 ≃ᵃ[ℝ] E4) :
    ∃ (b : B → E4) (x : X → E4) (l : E4 →ₗ[ℝ] ℝ), SF (fun i => T (S.ahat i)) b x l F := by
  obtain ⟨l, h⟩ := S.sf' hF fam T
  exact ⟨_, _, l, h⟩

/-- the bound of `SF.near` -/
noncomputable def bd (G M n : ℕ) : ℝ := 8 * (1 + 4 * (2 * G + 1)) * (12000 * n * (Real.sqrt (n / M + 1) * Real.sqrt n) + M * n)

lemma bd_small (G : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, 0 < M ∧ ∃ n0 : ℕ, ∀ n ≥ n0, bd G M n ≤ ε * (n : ℝ) ^ 2 := by
  set C : ℝ := 8 * (1 + 4 * (2 * G + 1)) with hC
  have C0 : 0 < C := by positivity
  obtain ⟨μ, hμ⟩ := exists_nat_gt (max 1 (3 * (12000 * C) / ε))
  have μ1 : (1 : ℝ) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
  have μ2 : 3 * (12000 * C) / ε < μ := lt_of_le_of_lt (le_max_right _ _) hμ
  rw [div_lt_iff₀ hε] at μ2
  obtain ⟨n0, hn0⟩ := exists_nat_gt (max ((μ : ℝ) ^ 2) (3 * C * (μ : ℝ) ^ 2 / ε))
  refine ⟨μ ^ 2, by have : 0 < μ := by exact_mod_cast (by linarith : (0 : ℝ) < μ)
                    positivity, n0, fun n hn => ?_⟩
  have nn : (n0 : ℝ) ≤ n := by exact_mod_cast hn
  have n1 : (μ : ℝ) ^ 2 < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hn0) nn
  have n2 : 3 * C * (μ : ℝ) ^ 2 / ε < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hn0) nn
  rw [div_lt_iff₀ hε] at n2
  have μ0 : (0 : ℝ) < μ := by linarith
  have np : (0 : ℝ) < n := lt_trans (by positivity) n1
  have s : Real.sqrt (n / ((μ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt n ≤ 2 * (n / μ) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    push_cast
    have : (n : ℝ) ≤ (n / μ) ^ 2 := by rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
    have e : ((n : ℝ) / μ ^ 2 + 1) * n = (n / μ) ^ 2 + n := by field_simp
    rw [e]; nlinarith
  have e1 : (n : ℝ) / μ * (12000 * C) * 3 ≤ ε * n := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ μ0]; nlinarith
  unfold bd
  rw [← hC]
  push_cast at s ⊢
  have t1 := mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ C * (12000 * n))
  have t2 := mul_le_mul_of_nonneg_right e1 np.le
  have t3 := mul_le_mul_of_nonneg_right n2.le np.le
  nlinarith

variable [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]

/-- **all but few members: at every hub the corners `a` lie near one 2-plane** -/
theorem SF.planes {a : A → E4} {b : B → E4} {x : X → E4} {l : E4 →ₗ[ℝ] ℝ} {F : Finset (A × B × X)} (h : SF a b x l F) {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    (H : ∀ m ∈ F, ‖a m.1‖ ≤ R) {G : ℕ} (hG : 32 * R / (η / 20) + 2 ≤ G)
    {n : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hX : Fintype.card X ≤ n) {M : ℕ} (hM : 0 < M) :
    ∃ E ⊆ F, (E.card : ℝ) ≤ bd G M n ∧ ∀ z, ∃ P : AffineSubspace ℝ E4, IsPlane P ∧ ∀ m ∈ F, m ∉ E → m.2.2 = z → Metric.infDist (a m.1) P ≤ η := by
  classical
  let E := F.filter fun m => ∀ c : ℝ, 0 ≤ c → η / 20 < ‖a m.1 + b m.2.1 - c • x m.2.2‖
  refine ⟨E, filter_subset _ _, (h.mono (filter_subset _ _)).near (by linarith) hR (fun m hm => ⟨H m (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩) hG hA hB hX hM, fun z => ?_⟩
  obtain ⟨P, h1, h2⟩ := (h.mono (filter_subset (fun m => m ∉ E ∧ m.2.2 = z) F)).fan hη z (fun m hm => (mem_filter.mp hm).2.2) fun m hm => by
    obtain ⟨hF, hE, _⟩ := mem_filter.mp hm
    by_contra hc; push Not at hc
    exact hE (mem_filter.mpr ⟨hF, hc⟩)
  exact ⟨P, h1, fun m hm hE hz => h2 m (mem_filter.mpr ⟨hm, hE, hz⟩)⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- members counted hub by hub -/
lemma by_hub {F : Finset (A × B × X)} (fam : NoShare F) {k : ℝ} (W : X → Finset A) (hW : ∀ m ∈ F, m.1 ∈ W m.2.2) (hk : ∀ z, ((W z).card : ℝ) ≤ k) {n : ℕ}
    (hX : Fintype.card X ≤ n) (k0 : 0 ≤ k) : (F.card : ℝ) ≤ k * n := by
  classical
  have e : F.card = ∑ z : X, (F.filter fun m => m.2.2 = z).card := card_eq_sum_card_fiberwise fun m _ => mem_univ _
  have s : ∀ z, ((F.filter fun m => m.2.2 = z).card : ℝ) ≤ k := fun z => by
    refine le_trans ?_ (hk z)
    exact_mod_cast card_le_card_of_injOn (fun m : A × B × X => m.1) (fun m hm => by obtain ⟨h1, h2⟩ := mem_filter.mp hm; rw [← h2]; exact mem_coe.mpr (hW m h1)) fun m hm m' hm' e => by
      obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hm); obtain ⟨h1', h2'⟩ := mem_filter.mp (mem_coe.mp hm')
      by_contra hne; exact (fam m h1 m' h1' hne).2.1 ⟨e, h2.trans h2'.symm⟩
  rw [e]; push_cast
  refine (sum_le_sum fun z _ => s z).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hX) k0
end

/-- **Theorem 7 of P1063** -/
theorem theorem7 : Theorem7 := by
  classical
  intro A B X _ _ _ S T hc hN δ hδ
  obtain ⟨h1, h2⟩ := hN
  obtain ⟨R0, n1, hR0⟩ := h1 (δ / 3) (by linarith)
  obtain ⟨r, r0, n2, hr⟩ := h2 (δ / 3) (by linarith)
  set R := max R0 1 with hR
  have Rp : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨G, hG⟩ := exists_nat_ge (32 * R / (r / 2 / 20) + 2)
  obtain ⟨M, M0, n3, hM⟩ := bd_small G (by linarith : 0 < δ / 3)
  refine ⟨max n1 (max n2 n3), fun n hn F hF fam => ?_⟩
  have k1 := (le_max_left _ _).trans hn
  have k2 := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have k3 := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hA, hB, hX⟩ := hc n
  obtain ⟨b, x, l, h⟩ := (S n).sf hF fam (T n)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  let F1 := F.filter fun m => ‖T n ((S n).ahat m.1)‖ ≤ R
  let F2 := F.filter fun m => ¬ ‖T n ((S n).ahat m.1)‖ ≤ R
  have e : (F.card : ℝ) = F1.card + F2.card := by exact_mod_cast (card_filter_add_card_filter_not _).symm
  have b2 : (F2.card : ℝ) ≤ δ / 3 * n * n := by
    refine by_hub (fam.mono (filter_subset _ _)) (fun _ => univ.filter fun i => R0 < ‖T n ((S n).ahat i)‖) (fun m hm => ?_) (fun _ => ?_) hX (by positivity)
    · exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (le_max_left _ _) (not_le.mp (mem_filter.mp hm).2)⟩
    · refine le_trans (le_of_eq ?_) (hR0 n k1); unfold outside; congr!
  obtain ⟨E, EF, Ec, hE⟩ := (h.mono (filter_subset _ _ : F1 ⊆ F)).planes (by linarith : 0 < r / 2) Rp (fun m hm => (mem_filter.mp hm).2) hG hA hB hX M0
  choose P P2 hP using hE
  have b1 : ((F1 \ E).card : ℝ) ≤ δ / 3 * n * n := by
    refine by_hub (fam.mono (sdiff_subset.trans (filter_subset _ _))) (fun z => univ.filter fun i => Metric.infDist (T n ((S n).ahat i)) (P z) < r) (fun m hm => ?_) (fun z => ?_) hX (by positivity)
    · obtain ⟨q1, q2⟩ := mem_sdiff.mp hm
      exact mem_filter.mpr ⟨mem_univ _, by have := hP m.2.2 m q1 q2 rfl; linarith⟩
    · refine le_trans (le_of_eq ?_) (hr n k2 (P z) (P2 z)); unfold close; congr!
  have b3 := Ec.trans (hM n k3)
  have e2 : (F1.card : ℝ) = (F1 \ E).card + E.card := by exact_mod_cast (card_sdiff_add_card_eq_card EF).symm
  rw [e, e2]; nlinarith

/-- `a` and `b` exchanged -/
def Shape.swap {A B X : Type} (S : Shape A B X) : Shape B A X where
  wa := S.wb
  ta j := -S.tb j
  wb := S.wa
  tb i := -S.ta i
  wx := S.wx
  above j := by have := S.below j; linarith
  below i := by have := S.above i; linarith

lemma Shape.swap_member {A B X : Type} (S : Shape A B X) {i : A} {j : B} {k : X} (h : S.Member (i, j, k)) : S.swap.Member (j, i, k) := by
  obtain ⟨y, c, h1, h2, h3, h4, h5, h6⟩ := h
  have e : ∀ w t, (y ∘ₗ (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (-LinearMap.id))))) (at4 w t) = y (at4 w (-t)) := fun _ _ => rfl
  refine ⟨y ∘ₗ (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (-LinearMap.id)))), c, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [e]; simp only [Shape.swap, neg_neg]; exact h2
  · rw [e]; simp only [Shape.swap, neg_neg]; exact h1
  · rw [e, neg_zero]; exact h3
  · rw [e]; simp only [Shape.swap, neg_neg]; exact h5 i hi
  · rw [e]; simp only [Shape.swap, neg_neg]; exact h4 i hi
  · rw [e, neg_zero]; exact h6 i hi

/-- **Theorem 7 with `a` and `b` exchanged** -/
theorem theorem7b : Theorem7b := by
  classical
  intro A B X _ _ _ S T hc hN δ hδ
  obtain ⟨n0, h⟩ := theorem7 B A X (fun n => (S n).swap) T (fun n => ⟨(hc n).2.1, (hc n).1, (hc n).2.2⟩) hN δ hδ
  refine ⟨n0, fun n hn F hF fam => ?_⟩
  let e : A n × B n × X n ↪ B n × A n × X n := ⟨fun m => (m.2.1, m.1, m.2.2), fun m m' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)⟩
  have := h n hn (F.map e) (fun _ h' => by obtain ⟨m, hm, rfl⟩ := mem_map.mp h'; exact (S n).swap_member (hF m hm)) (fun _ h' _ h'' ne => by
    obtain ⟨m, hm, rfl⟩ := mem_map.mp h'
    obtain ⟨m', hm', rfl⟩ := mem_map.mp h''
    have := fam m hm m' hm' fun h => ne (by rw [h])
    exact ⟨fun h => this.1 ⟨h.2, h.1⟩, this.2.2, this.2.1⟩)
  rwa [card_map] at this
end Shapes.Bend
#print axioms Shapes.Bend.theorem7
#print axioms Shapes.Bend.theorem7b
