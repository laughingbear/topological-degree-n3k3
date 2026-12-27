import Bend.NearK
import Bend.StatementV

/-!
# P1066: hubs in one hyperplane, in `ℝ^5` (sum form), and the sum over the hyperplanes (Lemma 20)
-/
open Finset
namespace Shapes.Bend

/-- the hyperplane with unit normal `t` is a copy of `ℝ^4` -/
lemma chart {t : E5} (ht : ‖t‖ = 1) : ∃ ι : E4 →ₗᵢ[ℝ] E5, (∀ z, inner ℝ t (ι z) = 0) ∧ ∀ v, inner ℝ t v = 0 → ∃ z, ι z = v := by
  haveI : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp⟩
  have t0 : t ≠ 0 := fun e => by rw [e, norm_zero] at ht; norm_num at ht
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4 t0).repr
  refine ⟨(ℝ ∙ t)ᗮ.subtypeₗᵢ.comp e.symm.toLinearIsometry, fun z => ?_, fun v hv => ⟨e ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩, ?_⟩⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e.symm z).2
  · show ((e.symm (e _) : (ℝ ∙ t)ᗮ) : E5) = v
    rw [LinearIsometryEquiv.symm_apply_apply]

variable {A B X : Type}

/-- a family is small or some linear form is positive at all corners -/
lemma Vec.positive [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) {F : Finset (A × B × X)} (hF : C.Family F) {n : ℕ} (hn : AtMost n A B X) :
    (F.card : ℝ) ≤ n ∨ ∃ l : E5 →ₗ[ℝ] ℝ, (∀ i, 0 < l (C.a i)) ∧ (∀ i, 0 < l (C.b i)) ∧ ∀ i, 0 < l (C.x i) := by
  classical
  obtain ⟨mem, fam⟩ := hF
  by_cases ga : ∃ i, ∀ m ∈ F, m.1 = i
  · obtain ⟨i, hi⟩ := ga
    left
    have : F.card ≤ Fintype.card B := by
      rw [← card_univ]; refine card_le_card_of_injOn (fun m => m.2.1) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' e => ?_
      by_contra ne; exact (fam m hm m' hm' ne).1 ⟨(hi m hm).trans (hi m' hm').symm, e⟩
    exact_mod_cast this.trans hn.2.1
  by_cases gb : ∃ i, ∀ m ∈ F, m.2.1 = i
  · obtain ⟨i, hi⟩ := gb
    left
    have : F.card ≤ Fintype.card A := by
      rw [← card_univ]; refine card_le_card_of_injOn (fun m => m.1) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' e => ?_
      by_contra ne; exact (fam m hm m' hm' ne).1 ⟨e, (hi m hm).trans (hi m' hm').symm⟩
    exact_mod_cast this.trans hn.1
  by_cases gx : ∃ i, ∀ m ∈ F, m.2.2 = i
  · obtain ⟨i, hi⟩ := gx
    left
    have : F.card ≤ Fintype.card A := by
      rw [← card_univ]; refine card_le_card_of_injOn (fun m => m.1) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' e => ?_
      by_contra ne; exact (fam m hm m' hm' ne).2.1 ⟨e, (hi m hm).trans (hi m' hm').symm⟩
    exact_mod_cast this.trans hn.1
  right
  push Not at ga gb gx
  choose! y h1 h2 h3 h4 h5 h6 using mem
  refine ⟨∑ m ∈ F, y m, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> rw [LinearMap.sum_apply]
  · obtain ⟨m, hm, ne⟩ := ga i
    refine sum_pos' (fun m hm => ?_) ⟨m, hm, h4 m hm i ne.symm⟩
    by_cases e : i = m.1
    · rw [e, h1 m hm]
    · exact (h4 m hm i e).le
  · obtain ⟨m, hm, ne⟩ := gb i
    refine sum_pos' (fun m hm => ?_) ⟨m, hm, h5 m hm i ne.symm⟩
    by_cases e : i = m.2.1
    · rw [e, h2 m hm]
    · exact (h5 m hm i e).le
  · obtain ⟨m, hm, ne⟩ := gx i
    refine sum_pos' (fun m hm => ?_) ⟨m, hm, h6 m hm i ne.symm⟩
    by_cases e : i = m.2.2
    · rw [e, h3 m hm]
    · exact (h6 m hm i e).le

/-- only the hubs with `p` are kept -/
def Vec.hub (C : Vec A B X) (p : X → Prop) : Vec A B {k // p k} := ⟨C.a, C.b, fun k => C.x k⟩

open Classical in
/-- the members with these hubs -/
noncomputable def hubF (F : Finset (A × B × X)) (p : X → Prop) : Finset (A × B × {k // p k}) :=
  (F.filter fun m => p m.2.2).attach.image fun m => (m.1.1, m.1.2.1, ⟨m.1.2.2, ((mem_filter (p := fun m : A × B × X => p m.2.2)).mp m.2).2⟩)

lemma mem_hubF {F : Finset (A × B × X)} {p : X → Prop} {m : A × B × {k // p k}} : m ∈ hubF F p ↔ (m.1, m.2.1, m.2.2.1) ∈ F := by
  classical
  unfold hubF
  rw [mem_image]
  constructor
  · rintro ⟨w, _, rfl⟩; exact (mem_filter.mp w.2).1
  · intro h; exact ⟨⟨_, mem_filter.mpr ⟨h, m.2.2.2⟩⟩, mem_attach _ _, rfl⟩

open Classical in
lemma card_hubF (F : Finset (A × B × X)) (p : X → Prop) : (hubF F p).card = (F.filter fun m => p m.2.2).card := by
  unfold hubF
  rw [card_image_of_injective, card_attach]
  intro m m' h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

lemma Vec.Family.hub {C : Vec A B X} {F : Finset (A × B × X)} (h : C.Family F) (p : X → Prop) : (C.hub p).Family (hubF F p) := by
  refine ⟨fun m hm => ?_, fun m hm m' hm' ne => ?_⟩
  · obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := h.1 _ (mem_hubF.mp hm)
    exact ⟨y, h1, h2, h3, h4, h5, fun k hk => h6 k fun e => hk (Subtype.ext e)⟩
  · have := h.2 _ (mem_hubF.mp hm) _ (mem_hubF.mp hm') fun e => ne (by
      simp only [Prod.mk.injEq] at e; exact Prod.ext e.1 (Prod.ext e.2.1 (Subtype.ext e.2.2)))
    exact ⟨this.1, fun e => this.2.1 ⟨e.1, congrArg Subtype.val e.2⟩, fun e => this.2.2 ⟨e.1, congrArg Subtype.val e.2⟩⟩

/-- `a / τ(a) + b / |τ(b)|` -/
noncomputable def ss (t a b : E5) : E5 := (inner ℝ t a)⁻¹ • a + (-inner ℝ t b)⁻¹ • b

/-- **the sum form of a configuration with all hubs in one separating hyperplane** -/
theorem Vec.toSF (C : Vec A B X) {F : Finset (A × B × X)} (hF : C.Family F) {l : E5 →ₗ[ℝ] ℝ} (la : ∀ i, 0 < l (C.a i)) (lb : ∀ i, 0 < l (C.b i)) (lx : ∀ i, 0 < l (C.x i))
    {t : E5} (ht : ‖t‖ = 1) (ta : ∀ i, 0 < inner ℝ t (C.a i)) (tb : ∀ i, inner ℝ t (C.b i) < 0) (tx : ∀ i, inner ℝ t (C.x i) = 0) :
    ∃ (ι : E4 →ₗᵢ[ℝ] E5) (a : A → E4) (b : B → E4) (x : X → E4), (∀ i, ι (a i) = (inner ℝ t (C.a i))⁻¹ • C.a i - t) ∧
      (∀ i, ι (b i) = (-inner ℝ t (C.b i))⁻¹ • C.b i + t) ∧ (∀ i, ι (x i) = C.x i) ∧ SF a b x (l ∘ₗ ι.toLinearMap) F := by
  obtain ⟨ι, -, h⟩ := chart ht
  have tt : inner ℝ t t = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ht]; norm_num
  have e1 : ∀ i, ∃ z, ι z = (inner ℝ t (C.a i))⁻¹ • C.a i - t := fun i => h _ (by
    rw [inner_sub_right, inner_smul_right, tt, inv_mul_cancel₀ (ta i).ne']; ring)
  have e2 : ∀ i, ∃ z, ι z = (-inner ℝ t (C.b i))⁻¹ • C.b i + t := fun i => h _ (by
    have := (tb i).ne
    rw [inner_add_right, inner_smul_right, tt]; field_simp; ring)
  have e3 : ∀ i, ∃ z, ι z = C.x i := fun i => h _ (tx i)
  choose a ha using e1
  choose b hb using e2
  choose x hx using e3
  refine ⟨ι, a, b, x, ha, hb, hx, hF.2, fun m hm => ?_, fun k => ?_, fun i j => ?_⟩
  · obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := hF.1 m hm
    have ua : ∀ i, (y ∘ₗ ι.toLinearMap) (a i) + y t = (inner ℝ t (C.a i))⁻¹ * y (C.a i) := fun i => by
      show y (ι (a i)) + y t = _
      rw [ha, map_sub, map_smul, smul_eq_mul]; ring
    have ub : ∀ i, (y ∘ₗ ι.toLinearMap) (b i) - y t = (-inner ℝ t (C.b i))⁻¹ * y (C.b i) := fun i => by
      show y (ι (b i)) - y t = _
      rw [hb, map_add, map_smul, smul_eq_mul]; ring
    have ux : ∀ i, (y ∘ₗ ι.toLinearMap) (x i) = y (C.x i) := fun i => by show y (ι (x i)) = _; rw [hx]
    refine ⟨y ∘ₗ ι.toLinearMap, y t, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [ua, h1, mul_zero]
    · rw [ub, h2, mul_zero]
    · rw [ux, h3]
    · rw [ua]; exact mul_pos (inv_pos.mpr (ta i)) (h4 i hi)
    · rw [ub]; exact mul_pos (inv_pos.mpr (neg_pos.mpr (tb i))) (h5 i hi)
    · rw [ux]; exact h6 i hi
  · show 0 < l (ι (x k)); rw [hx]; exact lx k
  · show 0 < l (ι (a i + b j))
    rw [map_add, ha, hb, show (inner ℝ t (C.a i))⁻¹ • C.a i - t + ((-inner ℝ t (C.b j))⁻¹ • C.b j + t) = (inner ℝ t (C.a i))⁻¹ • C.a i + (-inner ℝ t (C.b j))⁻¹ • C.b j by abel,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_pos (mul_pos (inv_pos.mpr (ta i)) (la i)) (mul_pos (inv_pos.mpr (neg_pos.mpr (tb j))) (lb j))

lemma sum_eq_ss {ι : E4 →ₗᵢ[ℝ] E5} {t u v : E5} {a b : E4} (ha : ι a = (inner ℝ t u)⁻¹ • u - t) (hb : ι b = (-inner ℝ t v)⁻¹ • v + t) : ι (a + b) = ss t u v := by
  rw [map_add, ha, hb, ss]; abel

section
variable [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq X] in
/-- hubs counted class by class -/
lemma classes {r : ℕ} (c : X → Fin r) {n : ℕ} (hX : Fintype.card X ≤ n) : ∑ i, (Fintype.card {k // c k = i} : ℝ) ≤ n := by
  classical
  have : ∑ i, Fintype.card {k // c k = i} = Fintype.card X := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv c)
  rw [← Nat.cast_sum, this]; exact_mod_cast hX

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq X] in
lemma classes_sqrt {r : ℕ} (c : X → Fin r) {n : ℕ} (hX : Fintype.card X ≤ n) : ∑ i, Real.sqrt (Fintype.card {k // c k = i}) ≤ Real.sqrt (r * n) := by
  have := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Fin r)) (f := fun _ => (1 : ℝ)) (g := fun i => (Fintype.card {k // c k = i} : ℝ)) (fun _ => by norm_num) fun _ => Nat.cast_nonneg _
  simp only [Real.sqrt_one, one_mul, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at this
  refine this.trans ?_
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (classes c hX) (Nat.cast_nonneg _))

omit [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X] in
lemma card_classes (F : Finset (A × B × X)) {r : ℕ} (c : X → Fin r) : (F.card : ℝ) = ∑ i, ((hubF F fun k => c k = i).card : ℝ) := by
  classical
  have := card_eq_sum_card_fiberwise (f := fun m : A × B × X => c m.2.2) (s := F) (t := univ) fun m _ => mem_coe.mpr (mem_univ _)
  rw [this]; push_cast
  exact sum_congr rfl fun i _ => by rw [card_hubF]; congr!

/-- the bound of Lemma 20 -/
noncomputable def bk (G M n r : ℕ) : ℝ := 8 * (1 + 4 * (2 * G + 1)) * (12000 * n * (n / Real.sqrt M + Real.sqrt (r * n)) + M * n * r)

/-- **Lemma 20 of P1066**: hubs in `r` hyperplanes; the members whose point `s` is not near the ray of the hub -/
theorem Vec.cleaned (C : Vec A B X) {F : Finset (A × B × X)} (hF : C.Family F) {l : E5 →ₗ[ℝ] ℝ} (la : ∀ i, 0 < l (C.a i)) (lb : ∀ i, 0 < l (C.b i)) (lx : ∀ i, 0 < l (C.x i))
    {r : ℕ} {T : Fin r → E5} {c : X → Fin r} (S : Separating C T c) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (H : ∀ m ∈ F, ‖(inner ℝ (T (c m.2.2)) (C.a m.1))⁻¹ • C.a m.1 - T (c m.2.2)‖ ≤ R ∧ ∀ d : ℝ, 0 ≤ d → ρ < ‖ss (T (c m.2.2)) (C.a m.1) (C.b m.2.1) - d • C.x m.2.2‖)
    {G : ℕ} (hG : 32 * R / ρ + 2 ≤ G) {n : ℕ} (hn : AtMost n A B X) {M : ℕ} (hM : 0 < M) : (F.card : ℝ) ≤ bk G M n r := by
  obtain ⟨S1, S2, S3, S4⟩ := S
  have cl : ∀ i, ((hubF F fun k => c k = i).card : ℝ) ≤ 8 * (1 + 4 * (2 * G + 1)) *
      (12000 * n * (Real.sqrt ((Fintype.card {k // c k = i} : ℕ) / M + 1) * Real.sqrt (Fintype.card {k // c k = i} : ℕ)) + M * n) := fun i => by
    obtain ⟨ι, a, b, x, ha, hb, hx, sf⟩ := (C.hub fun k => c k = i).toSF (hF.hub _) la lb (fun k => lx k) (S1 i) (S3 i) (S4 i) (fun k => (congrArg (fun j => inner ℝ (T j) (C.x k.1)) k.2).symm.trans (S2 _))
    refine sf.nearK hρ hR (fun m hm => ?_) hG hn.1 hn.2.1 le_rfl hM
    have h := H _ (mem_hubF.mp hm)
    simp only [m.2.2.2] at h
    refine ⟨?_, fun d hd => ?_⟩
    · rw [← ι.norm_map, ha]; exact h.1
    · rw [← ι.norm_map, map_sub, map_smul, sum_eq_ss (ha _) (hb _), hx]; exact h.2 d hd
  rw [card_classes F c]
  refine (sum_le_sum fun i _ => cl i).trans ?_
  rw [← mul_sum, bk]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have q : ∀ i, Real.sqrt ((Fintype.card {k // c k = i} : ℕ) / M + 1) * Real.sqrt (Fintype.card {k // c k = i} : ℕ) ≤
      (Fintype.card {k // c k = i} : ℝ) / Real.sqrt M + Real.sqrt (Fintype.card {k // c k = i}) := fun i => by
    set k : ℝ := (Fintype.card {k // c k = i} : ℝ)
    have k0 : 0 ≤ k := Nat.cast_nonneg _
    have p1 : Real.sqrt (k / M + 1) ≤ Real.sqrt (k / M) + 1 := by
      have h1 := Real.sq_sqrt (div_nonneg k0 M0.le)
      have h2 := Real.sqrt_nonneg (k / M)
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc _ ≤ (Real.sqrt (k / M) + 1) * Real.sqrt k := mul_le_mul_of_nonneg_right p1 (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_div k0, add_mul, one_mul, div_mul_eq_mul_div, Real.mul_self_sqrt k0]
  have q2 : ∑ i, Real.sqrt ((Fintype.card {k // c k = i} : ℕ) / M + 1) * Real.sqrt (Fintype.card {k // c k = i} : ℕ) ≤ n / Real.sqrt M + Real.sqrt (r * n) := by
    refine (sum_le_sum fun i _ => q i).trans ?_
    rw [sum_add_distrib, ← sum_div]
    exact add_le_add (div_le_div_of_nonneg_right (classes c hn.2.2) (Real.sqrt_nonneg _)) (classes_sqrt c hn.2.2)
  have := mul_le_mul_of_nonneg_left q2 (by positivity : (0 : ℝ) ≤ 12000 * n)
  linarith
end

/-- the bound is small when `M` is large and `r / n` small -/
lemma bk_small (G : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, 0 < M ∧ ∃ kap : ℝ, 0 < kap ∧ ∀ n r : ℕ, (r : ℝ) ≤ kap * n → bk G M n r ≤ ε * (n : ℝ) ^ 2 := by
  set D : ℝ := 8 * (1 + 4 * (2 * G + 1)) with hD
  have D0 : 0 < D := by positivity
  obtain ⟨μ, hμ⟩ := exists_nat_gt (3 * (12000 * D) / ε)
  have μ0 : (0 : ℝ) < μ := lt_of_le_of_lt (by positivity) hμ
  rw [div_lt_iff₀ hε] at hμ
  set θ : ℝ := ε / (3 * (12000 * D)) with hθ
  have θ0 : 0 < θ := by positivity
  refine ⟨μ ^ 2, by have : 0 < μ := by exact_mod_cast μ0
                    positivity, min (θ ^ 2) (ε / (3 * D * (μ : ℝ) ^ 2)), by positivity, fun n r hr => ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have r1 : (r : ℝ) ≤ θ ^ 2 * n := hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n0)
  have r2 : (r : ℝ) ≤ ε / (3 * D * (μ : ℝ) ^ 2) * n := hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) n0)
  have s1 : Real.sqrt (r * n) ≤ θ * n := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have s2 : Real.sqrt ((μ ^ 2 : ℕ) : ℝ) = μ := by push_cast; exact Real.sqrt_sq μ0.le
  unfold bk
  rw [← hD, s2]
  push_cast
  have t1 : D * (12000 * n * (n / μ)) ≤ ε / 3 * (n : ℝ) ^ 2 := by
    have : D * (12000 * n * (n / μ)) = (12000 * D) * (n : ℝ) ^ 2 / μ := by ring
    rw [this, div_le_iff₀ μ0]; nlinarith [sq_nonneg (n : ℝ)]
  have t2 : D * (12000 * n * Real.sqrt (r * n)) ≤ ε / 3 * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ D * (12000 * n))
    calc _ = D * (12000 * n) * Real.sqrt (r * n) := by ring
      _ ≤ _ := this
      _ = _ := by rw [hθ]; field_simp
  have t3 : D * ((μ : ℝ) ^ 2 * n * r) ≤ ε / 3 * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ D * ((μ : ℝ) ^ 2 * n))
    calc _ = D * ((μ : ℝ) ^ 2 * n) * r := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  nlinarith
end Shapes.Bend
#print axioms Shapes.Bend.Vec.cleaned
