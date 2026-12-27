import Bend.Seven
import Bend.StatementH
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# P1064, Theorem 10
-/
open Finset Filter Topology
namespace Shapes.Bend

section
variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]
open SimpleGraph SimpleGraph.TripartiteFromTriangles

/-- triples whose three pairs are used by members (maybe by different ones) -/
def mixed (F : Finset (A × B × X)) : Finset (A × B × X) :=
  univ.filter fun w => (∃ k, (w.1, w.2.1, k) ∈ F) ∧ (∃ j, (w.1, j, w.2.2) ∈ F) ∧ ∃ i, (i, w.2.1, w.2.2) ∈ F

/-- **the triangle removal lemma for a family** -/
lemma removal {F : Finset (A × B × X)} (fam : NoShare F) {n : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hX : Fintype.card X ≤ n) {c : ℝ} (c0 : 0 < c)
    (hF : c * (n : ℝ) ^ 2 ≤ F.card) : triangleRemovalBound (c / 9) * c ^ 3 * (n : ℝ) ^ 3 ≤ (mixed F).card := by
  classical
  have t0 := triangleRemovalBound_pos (show 0 < c / 9 by positivity)
  haveI : ExplicitDisjoint F := by
    have w : ∀ {m m'}, m ∈ F → m' ∈ F → (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∨ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∨ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2) → m = m' := fun {m m'} h h' e => by
      by_contra ne; obtain ⟨a, b, c⟩ := fam m h m' h' ne; tauto
    constructor
    · intro a b c a' h h'; exact (Prod.ext_iff.mp (w h h' (Or.inr (Or.inr ⟨rfl, rfl⟩)))).1
    · intro a b c b' h h'; exact (Prod.ext_iff.mp (Prod.ext_iff.mp (w h h' (Or.inr (Or.inl ⟨rfl, rfl⟩)))).2).1
    · intro a b c c' h h'; exact (Prod.ext_iff.mp (Prod.ext_iff.mp (w h h' (Or.inl ⟨rfl, rfl⟩))).2).2
  have far : (graph F).FarFromTriangleFree (c / 9) := farFromTriangleFree F (by
    have : ((Fintype.card A + Fintype.card B + Fintype.card X : ℕ) : ℝ) ≤ 3 * n := by exact_mod_cast (by omega : Fintype.card A + Fintype.card B + Fintype.card X ≤ 3 * n)
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
    push_cast at h2 ⊢
    refine le_trans ?_ hF
    calc _ ≤ c / 9 * (3 * (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring)
  have key := far.le_card_cliqueFinset
  have up : #((graph F).cliqueFinset 3) ≤ (mixed F).card := by
    refine (card_le_card (t := (mixed F).image toTriangle) fun s hs => ?_).trans card_image_le
    rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs
    obtain ⟨a, b, k, habc, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
    refine mem_image.mpr ⟨(a, b, k), mem_filter.mpr ⟨mem_univ _, Graph.in₀₁_iff.mp hab, Graph.in₀₂_iff.mp hac, Graph.in₁₂_iff.mp hbc⟩, habc⟩
  have cn : c * n ≤ (Fintype.card (A ⊕ B ⊕ X) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp; positivity
    have np : (0 : ℝ) < n := by exact_mod_cast h
    have h1 : (F.card : ℝ) ≤ (Fintype.card A : ℝ) * n := by
      have : F.card ≤ Fintype.card A * Fintype.card B := by
        rw [← Fintype.card_prod, ← card_univ]
        refine card_le_card_of_injOn (fun m => (m.1, m.2.1)) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' e => ?_
        by_contra ne; exact (fam m hm m' hm' ne).1 (Prod.ext_iff.mp e)
      calc (F.card : ℝ) ≤ (Fintype.card A : ℝ) * Fintype.card B := by exact_mod_cast this
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg _)
    have h2 : c * n ≤ Fintype.card A := by
      refine le_of_mul_le_mul_right ?_ np
      calc c * n * n = c * (n : ℝ) ^ 2 := by ring
        _ ≤ _ := hF.trans h1
    refine h2.trans ?_
    simp only [Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card B) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (Fintype.card X) : (0 : ℝ) ≤ _)]
  have c3 := pow_le_pow_left₀ (by positivity) cn 3
  calc _ = triangleRemovalBound (c / 9) * (c * n) ^ 3 := by ring
    _ ≤ triangleRemovalBound (c / 9) * (Fintype.card (A ⊕ B ⊕ X) : ℝ) ^ 3 := mul_le_mul_of_nonneg_left c3 t0.le
    _ ≤ #((graph F).cliqueFinset 3) := key
    _ ≤ _ := by exact_mod_cast up

/-- as `SF.planes`, with the direction of the hub and the nearness of the members that are left -/
theorem SF.planes' {a : A → E4} {b : B → E4} {x : X → E4} {l : E4 →ₗ[ℝ] ℝ} {F : Finset (A × B × X)} (h : SF a b x l F) {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    (H : ∀ m ∈ F, ‖a m.1‖ ≤ R) {G : ℕ} (hG : 32 * R / (η / 20) + 2 ≤ G)
    {n : ℕ} (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hX : Fintype.card X ≤ n) {M : ℕ} (hM : 0 < M) :
    ∃ F1 ⊆ F, ((F \ F1).card : ℝ) ≤ bd G M n ∧ (∀ m ∈ F1, ∃ c : ℝ, 0 ≤ c ∧ ‖a m.1 + b m.2.1 - c • x m.2.2‖ ≤ η / 20) ∧
      ∀ z, ∃ P : AffineSubspace ℝ E4, IsPlane P ∧ x z ∈ P.direction ∧ ∀ m ∈ F1, m.2.2 = z → Metric.infDist (a m.1) P ≤ η := by
  classical
  let F1 := F.filter fun m => ∃ c : ℝ, 0 ≤ c ∧ ‖a m.1 + b m.2.1 - c • x m.2.2‖ ≤ η / 20
  have n1 : ∀ m ∈ F1, ∃ c : ℝ, 0 ≤ c ∧ ‖a m.1 + b m.2.1 - c • x m.2.2‖ ≤ η / 20 := fun m hm => (mem_filter.mp hm).2
  refine ⟨F1, filter_subset _ _, ?_, n1, fun z => ?_⟩
  · refine (h.mono sdiff_subset).near (by linarith) hR (fun m hm => ?_) hG hA hB hX hM
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hm
    refine ⟨H m h1, fun c hc => ?_⟩
    by_contra hh; push Not at hh
    exact h2 (mem_filter.mpr ⟨h1, c, hc, hh⟩)
  · obtain ⟨P, h1, h2, h3⟩ := (h.mono ((filter_subset (fun m => m.2.2 = z) F1).trans (filter_subset _ _))).fan' hη z (fun m hm => (mem_filter.mp hm).2)
      fun m hm => n1 m (mem_filter.mp hm).1
    exact ⟨P, h1, h2, fun m hm hz => h3 m (mem_filter.mpr ⟨hm, hz⟩)⟩
end

lemma ang_le {x : E4} {V : Submodule ℝ E4} {r : ℝ} (hr : 0 < r) (r1 : r < 1) (hx : x ≠ 0) (h : Metric.infDist x (V : Set E4) ≤ r / 2 * ‖x‖) : ang x V ≤ r := by
  unfold ang
  have h1 : Metric.infDist x (V : Set E4) / ‖x‖ ≤ r / 2 := by rw [div_le_iff₀ (norm_pos_iff.mpr hx)]; exact h
  have h2 : r / 2 ≤ Real.sin r := by
    have := Real.mul_le_sin hr.le (by linarith [Real.pi_gt_three])
    have p : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  rw [Real.arcsin_le_iff_le_sin' ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
  exact h1.trans h2

/-- moving by a vector of the direction space -/
lemma infDist_add_dir {P : AffineSubspace ℝ E4} {z v : E4} (hv : v ∈ P.direction) : Metric.infDist (z + v) P ≤ Metric.infDist z P := by
  rcases (P : Set E4).eq_empty_or_nonempty with e | ne
  · rw [e, Metric.infDist_empty, Metric.infDist_empty]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨q, hq, hd⟩ := (Metric.infDist_lt_iff ne).mp (lt_add_of_pos_right (Metric.infDist z P) hε)
  refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (AffineSubspace.vadd_mem_of_mem_direction hv hq)) ?_
  rwa [vadd_eq_add, add_comm v q, dist_add_right]

/-- the difference of two points near `P` is near the direction space -/
lemma infDist_dir {P : AffineSubspace ℝ E4} (ne : (P : Set E4).Nonempty) {z z' : E4} {ε ε' : ℝ} (h : Metric.infDist z P < ε) (h' : Metric.infDist z' P < ε') :
    Metric.infDist (z - z') (P.direction : Set E4) ≤ ε + ε' := by
  obtain ⟨q, hq, hd⟩ := (Metric.infDist_lt_iff ne).mp h
  obtain ⟨q', hq', hd'⟩ := (Metric.infDist_lt_iff ne).mp h'
  refine (Metric.infDist_le_dist_of_mem (AffineSubspace.vsub_mem_direction hq hq')).trans ?_
  rw [vsub_eq_sub]
  refine (dist_sub_sub_le _ _ _ _).trans (by linarith)

lemma IsPlane.nonempty {P : AffineSubspace ℝ E4} (hP : IsPlane P) : (P : Set E4).Nonempty := by
  rw [AffineSubspace.nonempty_iff_ne_bot]
  intro h
  unfold IsPlane at hP
  rw [h, AffineSubspace.direction_bot, finrank_bot] at hP
  norm_num at hP

/-- **Theorem 10 of P1064** -/
theorem theorem10 : Theorem10 := by
  classical
  intro c c0 c1
  have t0 := SimpleGraph.triangleRemovalBound_pos (show 0 < c / 2 / 9 by positivity)
  refine ⟨SimpleGraph.triangleRemovalBound (c / 2 / 9) * (c / 2) ^ 3, by positivity, fun r s0 r0 r1 hs s1 => ?_⟩
  set δ := SimpleGraph.triangleRemovalBound (c / 2 / 9) * (c / 2) ^ 3 with hδ
  set η : ℝ := r * s0 / 20 with hη
  have η0 : 0 < η := by positivity
  have ηr : η ≤ r / 20 := by rw [hη]; nlinarith
  have ηs : η ≤ s0 / 20 := by rw [hη]; nlinarith
  obtain ⟨G, hG⟩ := exists_nat_ge (32 * 1 / (η / 20) + 2)
  obtain ⟨M, M0, n1, hM⟩ := bd_small G (by positivity : 0 < c / 2)
  refine ⟨max n1 1, fun n hn A B X _ _ _ S T F hA hB hX hF fam big H => ?_⟩
  have np : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  have npr : (0 : ℝ) < n := by exact_mod_cast np
  obtain ⟨l, h⟩ := S.sf' hF fam T
  set a : A → E4 := fun i => T (S.ahat i) with ha
  set b : B → E4 := fun j => T.linear (S.bhat j) - T 0 with hb
  set x : X → E4 := fun k => T.linear (lift (S.wx k) 1) with hx
  have ab : ∀ i j, a i + b j = T.linear (S.ahat i + S.bhat j) := fun i j => by
    have := T.map_vadd 0 (S.ahat i)
    simp only [vadd_eq_add, add_zero] at this
    simp only [ha, hb]
    rw [this, map_add]
    show T.linear (S.ahat i) + T 0 + (T.linear (S.bhat j) - T 0) = _
    abel
  obtain ⟨F1, sF, few, near, pl⟩ := h.planes' η0 one_pos (fun m hm => (H m hm).1) hG hA hB hX M0
  choose P P2 Pd hP using pl
  have big1 : c / 2 * (n : ℝ) ^ 2 ≤ F1.card := by
    have e : (F.card : ℝ) = (F \ F1).card + F1.card := by exact_mod_cast (card_sdiff_add_card_eq_card sF).symm
    have := few.trans (hM n ((le_max_left _ _).trans hn)); linarith
  have rem := removal (fam.mono sF) hA hB hX (by positivity : 0 < c / 2) big1
  rw [← hδ] at rem
  -- one hub `y` in many triangles
  obtain ⟨y, hy⟩ : ∃ y : X, δ * (n : ℝ) ^ 2 ≤ ((mixed F1).filter fun w => w.2.2 = y).card := by
    by_contra hc; push Not at hc
    have e : (mixed F1).card = ∑ y : X, ((mixed F1).filter fun w => w.2.2 = y).card := card_eq_sum_card_fiberwise fun w _ => mem_univ w.2.2
    have e' : ((mixed F1).card : ℝ) = ∑ y : X, (((mixed F1).filter fun w => w.2.2 = y).card : ℝ) := by exact_mod_cast e
    have mp : (0 : ℝ) < (mixed F1).card := lt_of_lt_of_le (by positivity) rem
    have ne : (univ : Finset X).Nonempty := by
      by_contra hh; rw [not_nonempty_iff_eq_empty] at hh; rw [e', hh] at mp; simp at mp
    have : ((mixed F1).card : ℝ) < ∑ _y : X, δ * (n : ℝ) ^ 2 := by rw [e']; exact sum_lt_sum_of_nonempty ne fun y _ => hc y
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    have h2 : (Fintype.card X : ℝ) * (δ * (n : ℝ) ^ 2) ≤ n * (δ * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by positivity)
    nlinarith
  have na : ∀ m ∈ F1, Metric.infDist (a m.1) (P m.2.2) ≤ η := fun m hm => hP _ m hm rfl
  have nb : ∀ m ∈ F1, Metric.infDist (-b m.2.1) (P m.2.2) ≤ η + η / 20 := fun m hm => by
    obtain ⟨c, _, hc⟩ := near m hm
    have e : -b m.2.1 = (a m.1 + (-c) • x m.2.2) + -(a m.1 + b m.2.1 - c • x m.2.2) := by module
    have q1 : Metric.infDist (a m.1 + (-c) • x m.2.2) (P m.2.2) ≤ η := (infDist_add_dir (Submodule.smul_mem _ _ (Pd m.2.2))).trans (na m hm)
    have q2 := Metric.infDist_le_infDist_add_dist (s := (P m.2.2 : Set E4)) (x := -b m.2.1) (y := a m.1 + (-c) • x m.2.2)
    have q3 : dist (-b m.2.1) (a m.1 + (-c) • x m.2.2) ≤ η / 20 := by
      rw [dist_eq_norm, e, add_sub_cancel_left, norm_neg]; exact hc
    linarith
  let Qm : A × B × X → Prop := fun m => ∃ w ∈ (mixed F1).filter (fun w => w.2.2 = y), w.1 = m.1 ∧ w.2.1 = m.2.1
  let G' := F1.filter Qm
  refine ⟨P y, P2 y, G', (filter_subset _ _).trans sF, hy.trans ?_, fun m hm => ?_⟩
  · have : ∀ w ∈ (mixed F1).filter (fun w => w.2.2 = y), ∃ m ∈ F1, w.1 = m.1 ∧ w.2.1 = m.2.1 := fun w hw => by
      obtain ⟨k, hk⟩ := (mem_filter.mp (mem_filter.mp hw).1).2.1
      exact ⟨_, hk, rfl, rfl⟩
    choose! f hf hf' using this
    have mt : ∀ w ∈ (mixed F1).filter (fun w => w.2.2 = y), f w ∈ G' := fun w hw => by
      refine mem_filter.mpr ⟨hf w hw, ?_⟩
      exact ⟨w, hw, hf' w hw⟩
    exact_mod_cast card_le_card_of_injOn f mt fun w hw w' hw' e => by
      have e1 := hf' w hw; have e2 := hf' w' hw'
      rw [← e] at e2
      exact Prod.ext (e1.1.trans e2.1.symm) (Prod.ext (e1.2.trans e2.2.symm) ((mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm))
  · obtain ⟨hF1, w, hw, w1, w2⟩ := mem_filter.mp hm
    obtain ⟨hw, wy⟩ := mem_filter.mp hw
    obtain ⟨_, _, ⟨j, hj⟩, ⟨i, hi⟩⟩ := mem_filter.mp hw
    have d1 := na _ hj; have d2 := nb _ hi
    simp only at d1 d2
    rw [w1, wy] at d1
    rw [w2, wy] at d2
    refine ⟨d1.trans (by linarith), d2.trans (by linarith), ?_⟩
    obtain ⟨p, p0, hp⟩ := near m hF1
    have ds : Metric.infDist (a m.1 + b m.2.1) ((P y).direction : Set E4) ≤ (η + η / 100) + (η + η / 20 + η / 100) := by
      have := infDist_dir (P2 y).nonempty (lt_of_le_of_lt d1 (by linarith : η < η + η / 100)) (lt_of_le_of_lt d2 (by linarith : η + η / 20 < η + η / 20 + η / 100))
      rwa [sub_neg_eq_add] at this
    have dp : Metric.infDist (p • x m.2.2) ((P y).direction : Set E4) ≤ 3 * η := by
      have := Metric.infDist_le_infDist_add_dist (s := ((P y).direction : Set E4)) (x := p • x m.2.2) (y := a m.1 + b m.2.1)
      rw [dist_comm, dist_eq_norm] at this; linarith
    have big2 : s0 / 2 ≤ ‖p • x m.2.2‖ := by
      have h1 := (H m (sF hF1)).2
      rw [← ab] at h1
      have := norm_sub_norm_le (a m.1 + b m.2.1) (p • x m.2.2); linarith
    have pp : 0 < p := by
      rcases p0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_smul, norm_zero] at big2; linarith
    have xn : x m.2.2 ≠ 0 := fun e => by rw [e, smul_zero, norm_zero] at big2; linarith
    show ang (x m.2.2) _ ≤ r
    refine ang_le r0 r1 xn ?_
    have sc : Metric.infDist (p • x m.2.2) ((P y).direction : Set E4) = p * Metric.infDist (x m.2.2) ((P y).direction : Set E4) := by
      have := infDist_smul₀ p ((P y).direction : Set E4) (x m.2.2)
      rw [Real.norm_of_nonneg pp.le] at this
      rw [← this]; congr 1
      ext v; rw [Set.mem_smul_set_iff_inv_smul_mem₀ pp.ne']
      exact ((P y).direction.smul_mem_iff (inv_ne_zero pp.ne')).symm
    rw [sc] at dp
    rw [norm_smul, Real.norm_of_nonneg pp.le] at big2
    refine le_of_mul_le_mul_left ?_ pp
    have : 3 * η ≤ r / 2 * (s0 / 2) := by rw [hη]; nlinarith
    calc _ ≤ 3 * η := dp
      _ ≤ r / 2 * (s0 / 2) := this
      _ ≤ r / 2 * (p * ‖x m.2.2‖) := mul_le_mul_of_nonneg_left big2 (by positivity)
      _ = _ := by ring
end Shapes.Bend
#print axioms Shapes.Bend.theorem10
