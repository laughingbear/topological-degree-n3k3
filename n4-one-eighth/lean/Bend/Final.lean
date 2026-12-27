import Bend.Sum

/-!
# P1062: Theorem 4, Corollary 2 (a), (b), and the Theorem of P1050
-/
open Finset Filter Topology
namespace Shapes.Bend

/-- the linear form `w ↦ e(w) + c s` on `(w, s)` -/
def form (e : P3 →ₗ[ℝ] ℝ) (c : ℝ) : V4 →ₗ[ℝ] ℝ where
  toFun z := e (z.1, z.2.1, z.2.2.1) + c * z.2.2.2
  map_add' z z' := by
    have : ((z + z').1, (z + z').2.1, (z + z').2.2.1) = (z.1, z.2.1, z.2.2.1) + (z'.1, z'.2.1, z'.2.2.1) := rfl
    rw [this, map_add]; simp only [Prod.snd_add]; ring
  map_smul' r z := by
    have : ((r • z).1, (r • z).2.1, (r • z).2.2.1) = r • (z.1, z.2.1, z.2.2.1) := rfl
    rw [this, map_smul]; simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- the point `r (w, s)` -/
def pt4 (r : ℝ) (w : P3) (s : ℝ) : V4 := r • at4 w s
lemma form_pt (e : P3 →ₗ[ℝ] ℝ) (c r s : ℝ) (w : P3) : form e c (pt4 r w s) = r * (e w + c * s) := by
  unfold pt4; rw [map_smul]; rfl

/-- **Theorem 4 of P1062** -/
theorem theorem4 : Theorem4 := by
  classical
  refine ⟨2000, fun A B X _ _ _ S F e c hM fam hE => ?_⟩
  let a : A → V4 := fun i => pt4 (1 / S.ta i) (S.wa i) 1
  let b : B → V4 := fun j => pt4 (1 / -S.tb j) (S.wb j) 1
  let x : X → V4 := fun k => pt4 1 (S.wx k) 1
  have pa := S.above
  have pb : ∀ j, 0 < -S.tb j := fun j => by have := S.below j; linarith
  let Y : Finset X := F.image fun m => m.2.2
  have h : ∀ m ∈ F, ∃ u κ, SMem Y a b x m u κ := by
    intro m hm
    obtain ⟨y, k, h1, h2, h3, h4, h5, h6⟩ := hM m hm
    let e' : P3 →ₗ[ℝ] ℝ := y ∘ₗ (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ ℝ ℝ)))
    have ye : ∀ w t, y (at4 w t) = e' w + t * y (0, 0, 0, 1) := fun w t => by
      have : at4 w t = at4 w 0 + t • ((0, 0, 0, 1) : V4) := by simp [at4]
      rw [this, map_add, map_smul, smul_eq_mul]; rfl
    simp only [ye] at h1 h2 h3 h4 h5 h6
    have ua : ∀ i, form e' k (a i) + y (0, 0, 0, 1) = 1 / S.ta i * (e' (S.wa i) + S.ta i * y (0, 0, 0, 1) + k) := fun i => by
      simp only [a, form_pt]; have := (pa i).ne'; field_simp; ring
    have ub : ∀ j, form e' k (b j) - y (0, 0, 0, 1) = 1 / -S.tb j * (e' (S.wb j) + S.tb j * y (0, 0, 0, 1) + k) := fun j => by
      simp only [b, form_pt]; have := (pb j).ne'; have := (S.below j).ne; field_simp; ring
    have ux : ∀ l, form e' k (x l) = e' (S.wx l) + 0 * y (0, 0, 0, 1) + k := fun l => by simp only [x, form_pt]; ring
    exact ⟨form e' k, y (0, 0, 0, 1), by rw [ua, h1, mul_zero], by rw [ub, h2, mul_zero], by rw [ux, h3],
      fun i hi => by rw [ua]; exact mul_pos (one_div_pos.mpr (pa i)) (h4 i hi), fun j hj => by rw [ub]; exact mul_pos (one_div_pos.mpr (pb j)) (h5 j hj),
      mem_image_of_mem _ hm, fun l _ hl => by rw [ux]; exact h6 l hl⟩
  have := sum_form Y a b x F fam h (form e c) (form 0 1)
    (fun m hm => by
      have q := hE m hm
      have p1 := pa m.1; have p2 := pb m.2.1
      have p3 : 0 < S.ta m.1 - S.tb m.2.1 := by linarith
      have hh : form e c (a m.1 + b m.2.1) = (1 / S.ta m.1 + 1 / -S.tb m.2.1) * (e (S.hit m.1 m.2.1) + c) := by
        rw [map_add]; simp only [a, b, form_pt, Shape.hit, map_smul, map_add, smul_eq_mul]
        have := p1.ne'; have := p2.ne'; have := p3.ne'; have := (S.below m.2.1).ne; field_simp; ring
      have hx : form e c (x m.2.2) = e (S.wx m.2.2) + c := by simp only [x, form_pt]; ring
      rw [hh, hx]
      have := mul_neg_of_pos_of_neg (add_pos (one_div_pos.mpr p1) (one_div_pos.mpr p2)) q
      linarith)
    (fun m hm => by
      constructor
      · simp [x, form_pt]
      · rw [map_add]; simp only [a, b, form_pt, LinearMap.zero_apply, zero_add, one_mul, mul_one]
        exact add_pos (one_div_pos.mpr (pa _)) (one_div_pos.mpr (pb _)))
  push_cast at this
  exact this

namespace Bent
variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X] (K : Bent A B X)

/-- one ratio: at most `2000 (|A| + |B|) |X_ρ|^(1/2)` members, `X_ρ` = the hubs with this ratio -/
lemma one_ratio [DecidableEq X] (hB : K.Bends) (F : Finset (A × B × X)) (hF : ∀ m ∈ F, K.Member m) (fam : NoShare F) {ρ : ℝ} (hU : K.Uphill ρ)
    (hr : ∀ m ∈ F, K.c2 m.2.2 = ρ * K.c1 m.2.2) :
    (F.card : ℝ) ≤ 2000 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt (F.image fun m => m.2.2).card := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨m0, hm0⟩
  · simp
  obtain ⟨ha, hb, e, he⟩ := hU
  obtain ⟨hB, hc⟩ := hB
  have ρ0 : 0 < ρ := by
    have h1 := hc m0.2.2; have h2 := hr m0 hm0
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h h1.1.le; linarith [h1.2]
  have pa : ∀ i, 0 < ρ - K.a2 i := fun i => sub_pos.mpr (ha i)
  have pb : ∀ j, 0 < 1 - ρ * K.b1 j := fun j => by have := hb j; rw [lt_div_iff₀ ρ0] at this; linarith
  have pp : ∀ i j, 0 < 1 - K.a2 i * K.b1 j := fun i j => sub_pos.mpr (hB i j)
  let Y : Finset X := univ.filter fun k => K.c2 k = ρ * K.c1 k
  let a : A → V4 := fun i => pt4 (1 / (ρ - K.a2 i)) (K.p i) 1
  let b : B → V4 := fun j => pt4 (1 / (1 - ρ * K.b1 j)) (K.q j) (K.b1 j)
  let x : X → V4 := fun k => pt4 1 (K.w k) (K.c1 k)
  have h : ∀ m ∈ F, ∃ u κ, SMem Y a b x m u κ := by
    intro m hm
    obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := hF m hm
    let e' : P3 →ₗ[ℝ] ℝ := y ∘ₗ LinearMap.inr ℝ ℝ (ℝ × P3) ∘ₗ LinearMap.inr ℝ ℝ P3
    set y1 := y (1, 0, 0) with hy1
    set y2 := y (0, 1, 0) with hy2
    have ye : ∀ s t w, y (s, t, w) = s * y1 + t * y2 + e' w := fun s t w => by
      have : ((s, t, w) : R5) = s • ((1, 0, 0) : R5) + t • ((0, 1, 0) : R5) + (0, 0, w) := by simp
      rw [this, map_add, map_add, map_smul, map_smul]; rfl
    simp only [va, vb, vx, ye] at h1 h2 h3 h4 h5 h6
    have ua : ∀ i, form e' (y1 + ρ * y2) (a i) + -y2 = 1 / (ρ - K.a2 i) * (1 * y1 + K.a2 i * y2 + e' (K.p i)) := fun i => by
      simp only [a, form_pt]; have := (pa i).ne'; field_simp; ring
    have ub : ∀ j, form e' (y1 + ρ * y2) (b j) - -y2 = 1 / (1 - ρ * K.b1 j) * (K.b1 j * y1 + 1 * y2 + e' (K.q j)) := fun j => by
      simp only [b, form_pt]; have := (pb j).ne'; field_simp; ring
    have ux : ∀ l ∈ Y, form e' (y1 + ρ * y2) (x l) = K.c1 l * y1 + K.c2 l * y2 + e' (K.w l) := fun l hl => by
      simp only [x, form_pt]; rw [(mem_filter.mp hl).2]; ring
    have mY : m.2.2 ∈ Y := mem_filter.mpr ⟨mem_univ _, hr m hm⟩
    exact ⟨form e' (y1 + ρ * y2), -y2, by rw [ua, h1, mul_zero], by rw [ub, h2, mul_zero], by rw [ux _ mY, h3],
      fun i hi => by rw [ua]; exact mul_pos (one_div_pos.mpr (pa i)) (h4 i hi), fun j hj => by rw [ub]; exact mul_pos (one_div_pos.mpr (pb j)) (h5 j hj),
      mY, fun l hY hl => by rw [ux l hY]; exact h6 l hl⟩
  -- a number between the heights of the pairs and those of the hubs
  obtain ⟨c, c1, c2⟩ : ∃ c : ℝ, (∀ i j, e (K.height ρ i j) < c) ∧ ∀ k, K.c2 k = ρ * K.c1 k → c < e ((1 / K.c1 k) • K.w k) := by
    have lt : ∀ i j k, K.c2 k = ρ * K.c1 k → e (K.height ρ i j) < e ((1 / K.c1 k) • K.w k) := fun i j k hk => by
      have := he i j k hk; rw [map_sub] at this; linarith
    obtain ⟨w, _, hw⟩ := exists_max_image (univ : Finset (A × B)) (fun w => e (K.height ρ w.1 w.2)) ⟨(m0.1, m0.2.1), mem_univ _⟩
    obtain ⟨k, hk, hk'⟩ := exists_min_image Y (fun k => e ((1 / K.c1 k) • K.w k)) ⟨m0.2.2, mem_filter.mpr ⟨mem_univ _, hr m0 hm0⟩⟩
    obtain ⟨c, h1, h2⟩ := exists_between (lt w.1 w.2 k (mem_filter.mp hk).2)
    exact ⟨c, fun i j => lt_of_le_of_lt (hw (i, j) (mem_univ _)) h1, fun k' h => lt_of_lt_of_le h2 (hk' k' (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
  have ab : ∀ i j (e : P3 →ₗ[ℝ] ℝ) (c : ℝ), form e c (a i + b j) = (1 - K.a2 i * K.b1 j) / ((ρ - K.a2 i) * (1 - ρ * K.b1 j)) * (e (K.height ρ i j) + c) := fun i j e c => by
    rw [map_add]; simp only [a, b, form_pt, height, map_add, map_smul, smul_eq_mul]
    have := (pa i).ne'; have := (pb j).ne'; have := (pp i j).ne'; field_simp; ring
  have abp : ∀ i j, 0 < (1 - K.a2 i * K.b1 j) / ((ρ - K.a2 i) * (1 - ρ * K.b1 j)) := fun i j => div_pos (pp i j) (mul_pos (pa i) (pb j))
  refine sum_form Y a b x F fam h (form e (-c)) (form 0 1) (fun m hm => ?_) fun m hm => ⟨?_, ?_⟩
  · have q1 := c1 m.1 m.2.1
    have q2 := c2 m.2.2 (hr m hm)
    have k1 := (hc m.2.2).1
    rw [ab]
    refine mul_neg_of_pos_of_neg ?_ (mul_neg_of_pos_of_neg (abp _ _) (by linarith))
    simp only [x, form_pt]
    rw [map_smul, smul_eq_mul, one_div, ← div_eq_inv_mul, lt_div_iff₀ k1] at q2
    linarith
  · simp only [x, form_pt]; simpa using (hc m.2.2).1
  · rw [ab]; simpa using abp m.1 m.2.1
end Bent

/-- **Corollary 2 (b)** -/
theorem corollary2b : Corollary2b := by
  classical
  refine ⟨4000, fun n A B X _ _ _ K F Rat hA hBn hX hB hR hU hF fam => ?_⟩
  let G : ℝ → Finset (A × B × X) := fun ρ => F.filter fun m => K.c2 m.2.2 / K.c1 m.2.2 = ρ
  let D : ℝ → Finset X := fun ρ => (G ρ).image fun m => m.2.2
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have N : ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : Fintype.card A + Fintype.card B ≤ 2 * n)
  have s1 : F.card = ∑ ρ ∈ Rat, (G ρ).card := card_eq_sum_card_fiberwise fun m _ => hR m.2.2
  have s2 : ∀ ρ ∈ Rat, ((G ρ).card : ℝ) ≤ 4000 * n * Real.sqrt (D ρ).card := fun ρ _ => by
    rcases (G ρ).eq_empty_or_nonempty with h | ⟨m, hm⟩
    · rw [h]; simp; positivity
    have e := (mem_filter.mp hm).2
    have := K.one_ratio hB (G ρ) (fun m hm => hF m (mem_filter.mp hm).1) (fam.mono (filter_subset _ _)) (ρ := ρ) (by rw [← e]; exact hU _)
      fun m hm => by have := (mem_filter.mp hm).2; rw [div_eq_iff (hB.2 _).1.ne'] at this; exact this
    refine this.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have s3 : ∑ ρ ∈ Rat, ((D ρ).card : ℝ) ≤ n := by
    have : ∑ ρ ∈ Rat, (D ρ).card ≤ n := by
      rw [← card_biUnion]
      · exact (card_le_univ _).trans hX
      · intro ρ _ ρ' _ hne
        refine disjoint_left.mpr fun k h h' => hne ?_
        obtain ⟨m, hm, rfl⟩ := mem_image.mp h
        obtain ⟨m', hm', e⟩ := mem_image.mp h'
        rw [← (mem_filter.mp hm).2, ← (mem_filter.mp hm').2, e]
    exact_mod_cast this
  have s4 : ∑ ρ ∈ Rat, Real.sqrt (D ρ).card ≤ Real.sqrt Rat.card * Real.sqrt n := by
    have := Real.sum_sqrt_mul_sqrt_le Rat (f := fun _ => (1 : ℝ)) (g := fun ρ => ((D ρ).card : ℝ)) (fun _ => by norm_num) fun _ => Nat.cast_nonneg _
    simp only [Real.sqrt_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt s3) (Real.sqrt_nonneg _))
  have e32 : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg n0 (by norm_num) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [s1, e32, ← Real.sqrt_eq_rpow]
  push_cast
  calc ∑ ρ ∈ Rat, ((G ρ).card : ℝ) ≤ ∑ ρ ∈ Rat, 4000 * n * Real.sqrt (D ρ).card := sum_le_sum s2
    _ = 4000 * n * ∑ ρ ∈ Rat, Real.sqrt (D ρ).card := (mul_sum _ _ _).symm
    _ ≤ 4000 * n * (Real.sqrt Rat.card * Real.sqrt n) := mul_le_mul_of_nonneg_left s4 (by positivity)
    _ = _ := by ring

/-- **Corollary 2 (a)** -/
theorem corollary2a : Corollary2a := by
  obtain ⟨C, h⟩ := corollary2b
  refine ⟨C, fun n A B X _ _ _ K F hA hBn hX hB h1 hU hF fam => ?_⟩
  have := h n A B X K F {1} hA hBn hX hB (fun k => by rw [(h1 k).1, (h1 k).2]; simp) (fun k => by rw [(h1 k).1, (h1 k).2, div_one]; exact hU) hF fam
  simpa using this

/-- **the Theorem of P1050** -/
theorem theoremP1050 : TheoremP1050 := by
  obtain ⟨C, h⟩ := corollary2a
  intro δ hδ
  obtain ⟨n0, hn⟩ := exists_nat_gt ((|C| / δ) ^ 2)
  refine ⟨max n0 1, fun n hn' A B X _ _ _ K F hA hBn hX hB h1 hU hF fam => (h n A B X K F hA hBn hX hB h1 hU hF fam).trans ?_⟩
  have n1 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn')
  have n2 : (|C| / δ) ^ 2 < n := lt_of_lt_of_le hn (by exact_mod_cast (le_max_left _ _).trans hn')
  have e32 : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg n1.le (by norm_num) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have s : |C| / δ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le n2.le
  rw [div_le_iff₀ hδ] at s
  have ss := Real.mul_self_sqrt n1.le
  have s0 := Real.sqrt_nonneg (n : ℝ)
  rw [e32]
  calc C * (n * Real.sqrt n) ≤ |C| * (n * Real.sqrt n) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ (Real.sqrt n * δ) * (n * Real.sqrt n) := mul_le_mul_of_nonneg_right s (by positivity)
    _ = δ * n * (Real.sqrt n * Real.sqrt n) := by ring
    _ = _ := by rw [ss]; ring
end Shapes.Bend
#print axioms Shapes.Bend.theorem4
#print axioms Shapes.Bend.corollary2a
#print axioms Shapes.Bend.corollary2b
#print axioms Shapes.Bend.theoremP1050
