import Bend.Ten
import Bend.Zoom

/-!
# P1065, Theorem 11 and Corollaries 11.1, 11.3, 11.4; P1064, Corollary 10.1
-/
open Finset
namespace Shapes.Bend

lemma ang_smul {p : ℝ} (pp : 0 < p) (V : Submodule ℝ E4) (x : E4) : ang (p • x) V = ang x V := by
  have sc : Metric.infDist (p • x) (V : Set E4) = p * Metric.infDist x (V : Set E4) := by
    have := infDist_smul₀ p (V : Set E4) x
    rw [Real.norm_of_nonneg pp.le] at this
    rw [← this]; congr 1
    ext v; rw [Set.mem_smul_set_iff_inv_smul_mem₀ pp.ne']
    exact (V.smul_mem_iff (inv_ne_zero pp.ne')).symm
  unfold ang
  rw [sc, norm_smul, Real.norm_of_nonneg pp.le, mul_div_mul_left _ _ pp.ne']

/-- Theorem 10 in the picture `(g, z, q)` of Lemma P -/
lemma half {c' δ r : ℝ} {n0 : ℕ} (H : ∀ n ≥ n0,
    ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (S : Shape A B X) (T : E4 ≃ᵃ[ℝ] E4) (F : Finset (A × B × X)),
    Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card X ≤ n → (∀ m ∈ F, S.Member m) → NoShare F → c' * (n : ℝ) ^ 2 ≤ F.card →
    (∀ m ∈ F, ‖T (S.ahat m.1)‖ ≤ 1 ∧ 1 / 2 ≤ ‖T.linear (S.ahat m.1 + S.bhat m.2.1)‖) →
    ∃ W : AffineSubspace ℝ E4, IsPlane W ∧ ∃ G ⊆ F, δ * (n : ℝ) ^ 2 ≤ G.card ∧ ∀ m ∈ G,
      Metric.infDist (T (S.ahat m.1)) W ≤ r ∧ Metric.infDist (-(T.linear (S.bhat m.2.1) - T 0)) W ≤ r ∧ ang (T.linear (S.xhat m.2.2)) W.direction ≤ r)
    {n : ℕ} (hn : n0 ≤ n) {A B X : Type} [Fintype A] [Fintype B] [Fintype X] (S : Shape A B X) (g : E4 ≃ₗ[ℝ] E4) (F : Finset (A × B × X))
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hX : Fintype.card X ≤ n) (hF : ∀ m ∈ F, S.Member m) (fam : NoShare F) (big : c' * (n : ℝ) ^ 2 ≤ F.card)
    {z : E4} {q : ℝ} (qp : 0 < q) (h : ∀ m ∈ F, ‖g (S.ahat m.1) - z‖ ≤ q ∧ q ≤ ‖g (S.ahat m.1 + S.bhat m.2.1)‖) :
    ∃ V : Submodule ℝ E4, IsPlane0 V ∧ ∃ G ⊆ F, δ * (n : ℝ) ^ 2 ≤ G.card ∧ ∀ m ∈ G, ang (g (S.xhat m.2.2)) V ≤ r := by
  have qi : 0 < q⁻¹ := inv_pos.mpr qp
  let T : E4 ≃ᵃ[ℝ] E4 := (g.trans (LinearEquiv.smulOfNeZero ℝ E4 q⁻¹ qi.ne')).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E4 (-(q⁻¹ • z)))
  have T1 : ∀ y, T y = q⁻¹ • (g y - z) := fun y => by
    show -(q⁻¹ • z) + q⁻¹ • g y = _
    rw [smul_sub]; abel
  have T2 : ∀ y, T.linear y = q⁻¹ • g y := fun y => rfl
  obtain ⟨W, hW, G, sG, cG, hG⟩ := H n hn A B X S T F hA hB hX hF fam big fun m hm => by
    obtain ⟨h1, h2⟩ := h m hm
    rw [T1, T2, norm_smul, norm_smul, Real.norm_of_nonneg qi.le]
    constructor
    · rw [inv_mul_le_iff₀ qp, mul_one]; exact h1
    · have : 1 ≤ q⁻¹ * ‖g (S.ahat m.1 + S.bhat m.2.1)‖ := by rw [le_inv_mul_iff₀ qp, mul_one]; exact h2
      linarith
  refine ⟨W.direction, hW, G, sG, cG, fun m hm => ?_⟩
  have := (hG m hm).2.2
  rwa [T2, ang_smul qi] at this

/-- **Theorem 11 of P1065** -/
theorem theorem11 : Theorem11 := by
  classical
  intro c c0 c1
  have c' : 0 < c ^ 2 / (64 * 9 ^ 4) := by positivity
  have c'1 : c ^ 2 / (64 * 9 ^ 4) < 1 := by rw [div_lt_one (by norm_num)]; nlinarith
  obtain ⟨δ, δ0, H⟩ := theorem10 _ c' c'1
  refine ⟨δ, δ0, fun r r0 r1 => ?_⟩
  obtain ⟨n0, H⟩ := H r (1 / 2) r0 r1 (by norm_num) (by norm_num)
  obtain ⟨n1, hn1⟩ := exists_nat_ge (16 * 9 ^ 4 / c)
  refine ⟨max n0 n1, fun n hn A B X _ _ _ dX S g F hA hB hX hF fam big => ?_⟩
  have hnn : 16 * 9 ^ 4 / c ≤ n := hn1.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have np : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnn
  have hn0 : n0 ≤ n := (le_max_left _ _).trans hn
  suffices main : ∃ V : Submodule ℝ E4, IsPlane0 V ∧ ∃ G ⊆ F, δ * (n : ℝ) ^ 2 ≤ G.card ∧ ∀ m ∈ G, ang (g (S.xhat m.2.2)) V ≤ r by
    obtain ⟨V, hV, G, sG, cG, hG⟩ := main
    refine ⟨V, hV, G, sG, cG, hG, ?_⟩
    have h1 : G.card ≤ n * (G.image fun m => m.2.2).card := card_le_mul_card_image G n fun k _ => by
      refine (card_le_card_of_injOn (t := univ) (fun m => m.1) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' e => ?_).trans hA
      obtain ⟨a1, a2⟩ := mem_filter.mp hm
      obtain ⟨a3, a4⟩ := mem_filter.mp hm'
      by_contra ne
      exact (fam m (sG a1) m' (sG a3) ne).2.1 ⟨e, a2.trans a4.symm⟩
    have h2 : (G.card : ℝ) ≤ n * ((G.image fun m => m.2.2).card : ℝ) := by exact_mod_cast h1
    refine le_of_mul_le_mul_left ?_ np
    calc (n : ℝ) * (δ * n) = δ * (n : ℝ) ^ 2 := by ring
      _ ≤ _ := cG.trans h2
  obtain ⟨z, q, qp, G, sG, cG, h⟩ := lemmaP c n A B X S g F c0 c1 hnn hA hB hX hF fam big
  have cG' : c ^ 2 / (64 * 9 ^ 4) * (n : ℝ) ^ 2 ≤ G.card := by rw [div_mul_eq_mul_div]; exact cG
  rcases h with h | h
  · obtain ⟨V, hV, G', s', c', h'⟩ := half H hn0 S g G hA hB hX (fun m hm => hF m (sG hm)) (fam.mono sG) cG' qp h
    exact ⟨V, hV, G', s'.trans sG, c', h'⟩
  · let e : A × B × X ↪ B × A × X := ⟨fun m => (m.2.1, m.1, m.2.2), fun m m' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)⟩
    let e' : B × A × X ↪ A × B × X := ⟨fun m => (m.2.1, m.1, m.2.2), fun m m' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)⟩
    have bs : ∀ i, S.swap.bhat i = S.ahat i := fun i => by simp [Shape.bhat, Shape.ahat, Shape.swap]
    obtain ⟨V, hV, G', s', c', h'⟩ := half H hn0 S.swap g (G.map e) hB hA hX (fun _ h' => by obtain ⟨m, hm, rfl⟩ := mem_map.mp h'; exact S.swap_member (hF m (sG hm)))
      (fun _ h' _ h'' ne => by
        obtain ⟨m, hm, rfl⟩ := mem_map.mp h'
        obtain ⟨m', hm', rfl⟩ := mem_map.mp h''
        have := fam m (sG hm) m' (sG hm') fun h => ne (by rw [h])
        exact ⟨fun h => this.1 ⟨h.2, h.1⟩, this.2.2, this.2.1⟩) (by rw [card_map]; exact cG') qp (fun _ h' => by
        obtain ⟨m, hm, rfl⟩ := mem_map.mp h'
        show ‖g (S.bhat m.2.1) - z‖ ≤ q ∧ q ≤ ‖g (S.bhat m.2.1 + S.swap.bhat m.1)‖
        rw [bs, add_comm (S.bhat m.2.1)]
        exact h m hm)
    refine ⟨V, hV, G'.map e', fun _ hm => ?_, by rw [card_map]; exact c', fun _ hm => ?_⟩
    · obtain ⟨m, hm2, rfl⟩ := mem_map.mp hm
      obtain ⟨m1, hm1, rfl⟩ := mem_map.mp (s' hm2)
      exact sG hm1
    · obtain ⟨m, hm2, rfl⟩ := mem_map.mp hm
      exact h' m hm2

/-- **Corollary 11.3** -/
theorem corollary113 : Corollary113 := by
  intro c1 h0 h1
  obtain ⟨δ, δ0, H⟩ := theorem11 c1 h0 h1
  refine ⟨δ, δ0, fun r r0 r1 => ?_⟩
  obtain ⟨n0, H⟩ := H r r0 r1
  refine ⟨n0, fun n hn A B X _ _ _ _ S F hA hB hX hF fam G g sG cG => ?_⟩
  obtain ⟨V, hV, G', s', _, h1, h2⟩ := H n hn A B X S g G hA hB hX (fun m hm => hF m (sG hm)) (fam.mono sG) cG
  refine ⟨V, hV, _, image_subset_image s', h2, fun k hk => ?_⟩
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
  exact h1 m hm

/-- families whose hubs all lie in one class that does not pile up near a line -/
lemma oneClass (A B X : ℕ → Type) [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (X n)] (S : ∀ n, Shape (A n) (B n) (X n)) (g : ℕ → E4 ≃ₗ[ℝ] E4)
    (hc : Sizes A B X) (Q : ∀ n, X n → Prop) [∀ n, Fintype {y : X n // Q n y}] (hN : NoPile (fun n => {y : X n // Q n y}) fun n y => g n ((S n).xhat y.1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ F : Finset (A n × B n × X n), (∀ m ∈ F, (S n).Member m) → NoShare F → (∀ m ∈ F, Q n m.2.2) → (F.card : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨δ1, d0, H⟩ := theorem11 (min δ (1 / 2)) (lt_min hδ (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨r, r0, n1, hr⟩ := hN (δ1 / 2) (by positivity)
  obtain ⟨n0, H⟩ := H (min r (1 / 2)) (lt_min r0 (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨max (max n0 n1) 1, fun n hn F hF fam hQ => ?_⟩
  have np : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  have hn' := (le_max_left _ _).trans hn
  by_contra hh
  obtain ⟨V, hV, G, sG, _, h1, h2⟩ := H n ((le_max_left _ _).trans hn') (A n) (B n) (X n) (S n) (g n) F (hc n).1 (hc n).2.1 (hc n).2.2 hF fam
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (not_le.mp hh).le)
  have h3 := hr n ((le_max_right _ _).trans hn') V hV
  let U := univ.filter fun y : {y : X n // Q n y} => ang (g n ((S n).xhat y.1)) V ≤ r
  have eU : nearV (fun y : {y : X n // Q n y} => g n ((S n).xhat y.1)) V r = U.card := by unfold nearV; congr!
  have h4 : (G.image fun m => m.2.2).card ≤ U.card := by
    refine (card_le_card (t := U.image Subtype.val) fun k hk => ?_).trans card_image_le
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨⟨m.2.2, hQ m (sG hm)⟩, mem_filter.mpr ⟨mem_univ _, (h1 m hm).trans (min_le_left _ _)⟩, rfl⟩
  rw [eU] at h3
  have h5 : ((G.image fun m => m.2.2).card : ℝ) ≤ U.card := by exact_mod_cast h4
  have : 0 < δ1 * n := by positivity
  linarith

/-- **Corollary 11.4** -/
theorem corollary114 : Corollary114 := by
  classical
  intro k A B X _ _ _ S cl g hc hN δ hδ
  have dk : 0 < δ / (k + 1) := by positivity
  choose n0 H using fun i : Fin k => oneClass A B X S (fun n => g n i) hc (fun n y => cl n y = i) (hN i) dk
  refine ⟨univ.sup n0, fun n hn F hF fam => ?_⟩
  have e : F.card = ∑ i : Fin k, (F.filter fun m => cl n m.2.2 = i).card := card_eq_sum_card_fiberwise fun m _ => mem_univ (cl n m.2.2)
  have h1 : ∀ i ∈ (univ : Finset (Fin k)), ((F.filter fun m => cl n m.2.2 = i).card : ℝ) ≤ δ / (k + 1) * (n : ℝ) ^ 2 := fun i _ =>
    H i n ((le_sup (mem_univ i)).trans hn) _ (fun m hm => hF m (mem_filter.mp hm).1) (fam.mono (filter_subset _ _)) fun m hm => (mem_filter.mp hm).2
  rw [e]; push_cast
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (k : ℝ) * (δ / (k + 1)) ≤ δ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc _ = (k : ℝ) * (δ / (k + 1)) * (n : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

/-- **Corollary 11.1** -/
theorem corollary111 : Corollary111 := by
  classical
  intro A B X _ _ _ S g hc hN δ hδ
  obtain ⟨n0, H⟩ := oneClass A B X S g hc (fun _ _ => True) (fun ε hε => by
    obtain ⟨r, r0, n1, h⟩ := hN ε hε
    refine ⟨r, r0, n1, fun n hn V hV => le_trans ?_ (h n hn V hV)⟩
    let U := univ.filter fun y : {y : X n // True} => ang (g n ((S n).xhat y.1)) V ≤ r
    let U' := univ.filter fun y : X n => ang (g n ((S n).xhat y)) V ≤ r
    have e1 : nearV (fun y : {y : X n // True} => g n ((S n).xhat y.1)) V r = U.card := by unfold nearV; congr!
    have e2 : nearV (fun y => g n ((S n).xhat y)) V r = U'.card := by unfold nearV; congr!
    have mt : ∀ y ∈ U, y.1 ∈ U' := fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    rw [e1, e2]
    exact_mod_cast card_le_card_of_injOn Subtype.val mt fun _ _ _ _ h => Subtype.ext h) hδ
  exact ⟨n0, fun n hn F hF fam => H n hn F hF fam fun _ _ => trivial⟩

/-- **Corollary 10.1 of P1064** (the bound on the `a` is not needed) -/
theorem corollary101 : Corollary101 := by
  intro R _ A B X _ _ _ S hc _ hN
  exact corollary111 A B X S (fun _ => LinearEquiv.refl ℝ E4) hc hN
end Shapes.Bend
#print axioms Shapes.Bend.theorem11
#print axioms Shapes.Bend.corollary113
#print axioms Shapes.Bend.corollary114
#print axioms Shapes.Bend.corollary111
#print axioms Shapes.Bend.corollary101
