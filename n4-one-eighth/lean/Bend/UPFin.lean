import Bend.UPUp
import Bend.MainM
import LeanShapes.Lower

/-!
# P1128, section 5 and the end: `LOWstar` and `cstar = 1/8`
-/
open Finset Filter Topology Asymptotics
namespace Shapes
open Shapes.Bend (E5 Vec AtMost)

/-- **setting S**: both sides bent, any ratios, no direction asked: `o(n²)` members -/
theorem settingS (ε : ℝ) (hε : 0 < ε) : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (F : Finset (A × B × X)),
    AtMost n A B X → C.Both → C.Family F → (F.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  obtain ⟨f, h1, h2⟩ := Bend.upBoth_small
  exact Bend.theorem26 f h1 h2 ε hε

/-- a vector of 5-space as a vector of `E5` -/
noncomputable def toE : V5 ≃ₗ[ℝ] E5 := (WithLp.linearEquiv 2 ℝ V5).symm
lemma toE_apply (v : V5) (i : Fin 5) : toE v i = v i := rfl

set_option maxHeartbeats 1000000 in
/-- **three groups in a row**: `z/f < m1` on `P`, between `m1` and `m2` on `Q`, `> m2` on `R` -/
lemma three_groups {β : ℝ} {q : ℕ}
    (hS : ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (F : Finset (A × B × X)), AtMost q A B X → C.Both → C.Family F → (F.card : ℝ) ≤ β)
    {X P Q R : Finset V5} {T : Finset (Finset V5)} (hT : LinFam X T) (hP : P ⊆ X) (hQ : Q ⊆ X) (hR : R ⊆ X) (cP : P.card ≤ q) (cQ : Q.card ≤ q) (cR : R.card ≤ q)
    {f z : V5 →ₗ[ℝ] ℝ} (hf : ∀ x ∈ X, 0 < f x) {m1 m2 : ℝ} (hp : ∀ x ∈ P, z x < m1 * f x) (hq1 : ∀ x ∈ Q, m1 * f x < z x) (hq2 : ∀ x ∈ Q, z x < m2 * f x)
    (hr : ∀ x ∈ R, m2 * f x < z x) (hβ : 0 ≤ β) (hm : ∀ t ∈ T, ∃ x ∈ P, ∃ y ∈ Q, ∃ w ∈ R, t = {x, y, w}) : (T.card : ℝ) ≤ β := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
  · simpa using hβ
  obtain ⟨x0, hx0, y0, hy0, w0, hw0, _⟩ := hm t0 ht0
  have m12 : m1 < m2 := by
    have := hq1 y0 hy0; have := hq2 y0 hy0; have := hf y0 (hQ hy0)
    by_contra h; push Not at h; nlinarith
  let z1 : V5 →ₗ[ℝ] ℝ := m2 • f - z
  let z2 : V5 →ₗ[ℝ] ℝ := z - m1 • f
  have E1 : ∀ v, z1 v = m2 * f v - z v := fun v => by simp [z1]
  have E2 : ∀ v, z2 v = z v - m1 * f v := fun v => by simp [z2]
  have P1 : ∀ x ∈ P, 0 < z1 x ∧ z2 x < 0 := fun x hx => by
    have := hp x hx; have := mul_lt_mul_of_pos_right m12 (hf x (hP hx)); rw [E1, E2]; constructor <;> linarith
  have R1 : ∀ x ∈ R, z1 x < 0 ∧ 0 < z2 x := fun x hx => by
    have := hr x hx; have := mul_lt_mul_of_pos_right m12 (hf x (hR hx)); rw [E1, E2]; constructor <;> linarith
  have Q1 : ∀ x ∈ Q, 0 < z1 x ∧ 0 < z2 x := fun x hx => by
    have := hq1 x hx; have := hq2 x hx; rw [E1, E2]; constructor <;> linarith
  have det : ∀ x ∈ X, ∀ y ∈ X, z1 x * z2 y - z2 x * z1 y = (m2 - m1) * (f x * z y - z x * f y) := fun x _ y _ => by rw [E1, E1, E2, E2]; ring
  have li : LinearIndependent ℝ ![z1, z2] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h1 := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l x0) h
    have h2 := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l y0) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h1 h2
    obtain ⟨p1, p2⟩ := P1 x0 hx0
    obtain ⟨q1, q2⟩ := Q1 y0 hy0
    have D : 0 < z1 x0 * z2 y0 - z2 x0 * z1 y0 := by have := mul_pos p1 q2; have := mul_pos (neg_pos.mpr p2) q1; linarith
    constructor
    · have : a * (z1 x0 * z2 y0 - z2 x0 * z1 y0) = 0 := by linear_combination z2 y0 * h1 - z2 x0 * h2
      exact (mul_eq_zero.mp this).resolve_right D.ne'
    · have : b * (z1 x0 * z2 y0 - z2 x0 * z1 y0) = 0 := by linear_combination z1 x0 * h2 - z1 y0 * h1
      exact (mul_eq_zero.mp this).resolve_right D.ne'
  obtain ⟨g, hg⟩ := exists_equiv_of_pair li
  let Φ : V5 ≃ₗ[ℝ] E5 := g.trans toE
  have g0 : ∀ v, Φ v 0 = z1 v := fun v => (hg v).1
  have g1 : ∀ v, Φ v 1 = z2 v := fun v => (hg v).2
  let C : Vec P R Q := ⟨fun i => (z1 i.1)⁻¹ • Φ i.1, fun j => (z2 j.1)⁻¹ • Φ j.1, fun k => Φ k.1⟩
  have both : C.Both := by
    refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
    · show ((z1 i.1)⁻¹ • Φ i.1) 0 = 1
      rw [PiLp.smul_apply, g0, smul_eq_mul, inv_mul_cancel₀ (P1 _ i.2).1.ne']
    · show ((z2 j.1)⁻¹ • Φ j.1) 1 = 1
      rw [PiLp.smul_apply, g1, smul_eq_mul, inv_mul_cancel₀ (R1 _ j.2).2.ne']
    · show 0 < 1 - ((z1 i.1)⁻¹ • Φ i.1) 1 * ((z2 j.1)⁻¹ • Φ j.1) 0
      rw [PiLp.smul_apply, PiLp.smul_apply, g1, g0, smul_eq_mul, smul_eq_mul]
      obtain ⟨p1, p2⟩ := P1 _ i.2
      obtain ⟨r1, r2⟩ := R1 _ j.2
      have hi := hf _ (hP i.2); have hj := hf _ (hR j.2)
      have D : 0 < z1 i.1 * z2 j.1 - z2 i.1 * z1 j.1 := by
        rw [det _ (hP i.2) _ (hR j.2)]
        have a1 := mul_lt_mul_of_pos_left (hr _ j.2) hi
        have a2 := mul_lt_mul_of_pos_right (hp _ i.2) hj
        have a3 := mul_lt_mul_of_pos_right m12 (mul_pos hi hj)
        exact mul_pos (by linarith) (by linarith)
      have : 1 - (z1 i.1)⁻¹ * z2 i.1 * ((z2 j.1)⁻¹ * z1 j.1) = (z1 i.1 * z2 j.1 - z2 i.1 * z1 j.1) / (z1 i.1 * z2 j.1) := by
        have := p1.ne'; have := r2.ne'; field_simp
      rw [this]; exact div_pos D (mul_pos p1 r2)
    · show 0 < Φ k.1 1 - ((z1 i.1)⁻¹ • Φ i.1) 1 * Φ k.1 0
      rw [PiLp.smul_apply, g1, g1, g0, smul_eq_mul]
      obtain ⟨p1, p2⟩ := P1 _ i.2
      obtain ⟨q1, q2⟩ := Q1 _ k.2
      have := mul_pos (mul_pos (inv_pos.mpr p1) (neg_pos.mpr p2)) q1
      linarith
    · show 0 < Φ k.1 0 - ((z2 j.1)⁻¹ • Φ j.1) 0 * Φ k.1 1
      rw [PiLp.smul_apply, g1, g0, g0, smul_eq_mul]
      obtain ⟨p1, p2⟩ := R1 _ j.2
      obtain ⟨q1, q2⟩ := Q1 _ k.2
      have := mul_pos (mul_pos (inv_pos.mpr p2) (neg_pos.mpr p1)) q2
      linarith
  -- the three groups have no common vector
  have dPQ : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := fun x hx y hy e => by have := (P1 x hx).2; have := (Q1 y hy).2; rw [e] at *; linarith
  have dPR : ∀ x ∈ P, ∀ y ∈ R, x ≠ y := fun x hx y hy e => by have := (P1 x hx).2; have := (R1 y hy).2; rw [e] at *; linarith
  have dQR : ∀ x ∈ Q, ∀ y ∈ R, x ≠ y := fun x hx y hy e => by have := (Q1 x hx).1; have := (R1 y hy).1; rw [e] at *; linarith
  choose! a ha b hb c hc eT using hm
  let F : Finset (P × R × Q) := univ.filter fun m => ({m.1.1, m.2.2.1, m.2.1.1} : Finset V5) ∈ T
  have cd : T.card ≤ F.card := by
    refine card_le_card_of_surjOn (fun m : P × R × Q => ({m.1.1, m.2.2.1, m.2.1.1} : Finset V5)) fun t ht => ?_
    have ht := mem_coe.mp ht
    exact ⟨(⟨a t, ha t ht⟩, ⟨c t, hc t ht⟩, ⟨b t, hb t ht⟩), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by rw [← eT t ht]; exact ht⟩), (eT t ht).symm⟩
  have fam : C.Family F := by
    constructor
    · rintro ⟨i, j, k⟩ hm
      obtain ⟨_, _, y, y1, y2⟩ := hT.face _ (mem_filter.mp hm).2
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, not_or] at y1 y2
      have ev : ∀ (s : ℝ) v, (y ∘ₗ Φ.symm.toLinearMap) (s • Φ v) = s * y v := fun s v => by simp
      have ev' : ∀ v, (y ∘ₗ Φ.symm.toLinearMap) (Φ v) = y v := fun v => by simp
      refine ⟨y ∘ₗ Φ.symm.toLinearMap, ?_, ?_, ?_, fun i' n => ?_, fun j' n => ?_, fun k' n => ?_⟩
      · show (y ∘ₗ Φ.symm.toLinearMap) ((z1 i.1)⁻¹ • Φ i.1) = 0
        rw [ev, y1.1, mul_zero]
      · show (y ∘ₗ Φ.symm.toLinearMap) ((z2 j.1)⁻¹ • Φ j.1) = 0
        rw [ev, y1.2.2, mul_zero]
      · show (y ∘ₗ Φ.symm.toLinearMap) (Φ k.1) = 0
        rw [ev', y1.2.1]
      · show 0 < (y ∘ₗ Φ.symm.toLinearMap) ((z1 i'.1)⁻¹ • Φ i'.1)
        rw [ev]; exact mul_pos (inv_pos.mpr (P1 _ i'.2).1) (y2 _ (hP i'.2) ⟨fun e => n (Subtype.ext e), dPQ _ i'.2 _ k.2, dPR _ i'.2 _ j.2⟩)
      · show 0 < (y ∘ₗ Φ.symm.toLinearMap) ((z2 j'.1)⁻¹ • Φ j'.1)
        rw [ev]; exact mul_pos (inv_pos.mpr (R1 _ j'.2).2) (y2 _ (hR j'.2) ⟨(dPR _ i.2 _ j'.2).symm, (dQR _ k.2 _ j'.2).symm, fun e => n (Subtype.ext e)⟩)
      · show 0 < (y ∘ₗ Φ.symm.toLinearMap) (Φ k'.1)
        rw [ev']; exact y2 _ (hQ k'.2) ⟨(dPQ _ i.2 _ k'.2).symm, fun e => n (Subtype.ext e), dQR _ k'.2 _ j.2⟩
    · intro m hm m' hm' ne
      have key : ∀ u v : V5, u ≠ v → u ∈ ({m.1.1, m.2.2.1, m.2.1.1} : Finset V5) → v ∈ ({m.1.1, m.2.2.1, m.2.1.1} : Finset V5) → u ∈ ({m'.1.1, m'.2.2.1, m'.2.1.1} : Finset V5) →
          v ∈ ({m'.1.1, m'.2.2.1, m'.2.1.1} : Finset V5) → False := by
        intro u v uv h1 h2 h3 h4
        by_cases e : ({m.1.1, m.2.2.1, m.2.1.1} : Finset V5) = {m'.1.1, m'.2.2.1, m'.2.1.1}
        · refine ne (Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
          · have : m.1.1 ∈ ({m'.1.1, m'.2.2.1, m'.2.1.1} : Finset V5) := by rw [← e]; simp
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h | h
            exacts [h, absurd h (dPQ _ m.1.2 _ m'.2.2.2), absurd h (dPR _ m.1.2 _ m'.2.1.2)]
          · have : m.2.1.1 ∈ ({m'.1.1, m'.2.2.1, m'.2.1.1} : Finset V5) := by rw [← e]; simp
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h | h
            exacts [absurd h.symm (dPR _ m'.1.2 _ m.2.1.2), absurd h.symm (dQR _ m'.2.2.2 _ m.2.1.2), h]
          · have : m.2.2.1 ∈ ({m'.1.1, m'.2.2.1, m'.2.1.1} : Finset V5) := by rw [← e]; simp
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h | h
            exacts [absurd h.symm (dPQ _ m'.1.2 _ m.2.2.2), h, absurd h (dQR _ m.2.2.2 _ m'.2.1.2)]
        · have h5 := hT.lin _ (mem_filter.mp hm).2 _ (mem_filter.mp hm').2 e
          exact absurd h5 (not_le.mpr (one_lt_card.mpr ⟨u, mem_inter.mpr ⟨h1, h3⟩, v, mem_inter.mpr ⟨h2, h4⟩, uv⟩))
      refine ⟨fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩
      · exact key m.1.1 m.2.1.1 (dPR _ m.1.2 _ m.2.1.2) (by simp) (by simp) (by rw [e1]; simp) (by rw [e2]; simp)
      · exact key m.1.1 m.2.2.1 (dPQ _ m.1.2 _ m.2.2.2) (by simp) (by simp) (by rw [e1]; simp) (by rw [e2]; simp)
      · exact key m.2.1.1 m.2.2.1 (dQR _ m.2.2.2 _ m.2.1.2).symm (by simp) (by simp) (by rw [e1]; simp) (by rw [e2]; simp)
  have := hS P R Q C F ⟨by simpa using cP, by simpa using cR, by simpa using cQ⟩ both fam
  exact (Nat.cast_le.mpr cd).trans this
set_option maxHeartbeats 1000000 in
/-- **the count by blocks**: `K` blocks of at most `q` corners -/
lemma card_by_blocks {β : ℝ} {n K q : ℕ} (hβ : 0 ≤ β)
    (hS : ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (F : Finset (A × B × X)), AtMost q A B X → C.Both → C.Family F → (F.card : ℝ) ≤ β)
    (hq : 0 < q) (hnq : n < K * q) {X : Finset V5} {T : Finset (Finset V5)} (hX : Config X) (hn : X.card ≤ n) (hT : LinFam X T) :
    (T.card : ℝ) ≤ K * (q : ℝ) ^ 2 / 2 + (K : ℝ) ^ 3 * β := by
  classical
  obtain ⟨f, hf⟩ := hX.half
  obtain ⟨z, hz⟩ := exists_generic_ratio hX hf
  set t : V5 → ℝ := fun x => z x / f x with ht
  -- rank of a vector on the line, and its block
  let rk : V5 → ℕ := fun x => (X.filter fun y => t y < t x).card
  let ix : V5 → ℕ := fun x => rk x / q
  have rk_lt : ∀ x ∈ X, rk x < n := fun x hx =>
    lt_of_lt_of_le (card_lt_card ((filter_ssubset).mpr ⟨x, hx, lt_irrefl _⟩)) hn
  have rk_mono : ∀ x y, t x ≤ t y → rk x ≤ rk y := fun x y h =>
    card_le_card fun w hw => by
      rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans_le h⟩
  have rk_strict : ∀ x ∈ X, ∀ y, t x < t y → rk x < rk y := fun x hx y h =>
    card_lt_card ((ssubset_iff_of_subset fun w hw => by
      rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans h⟩).mpr
        ⟨x, mem_filter.mpr ⟨hx, h⟩, fun h => lt_irrefl _ (mem_filter.mp h).2⟩)
  have rk_inj : Set.InjOn rk (X : Set V5) := fun x hx y hy e => by
    by_contra hne
    rcases lt_or_gt_of_ne (hz x hx y hy hne) with h | h
    · exact (rk_strict x hx y h).ne e
    · exact (rk_strict y hy x h).ne e.symm
  have ix_lt : ∀ x ∈ X, ix x < K := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul hq]; exact (rk_lt x hx).trans hnq
  have ix_t : ∀ x y, ix x < ix y → t x < t y := fun x y h => by
    by_contra! h'
    exact absurd (Nat.div_le_div_right (c := q) (rk_mono y x h')) (not_le.mpr h)
  let bl : ℕ → Finset V5 := fun i => X.filter fun x => ix x = i
  have mem_bl : ∀ {x i}, x ∈ bl i ↔ x ∈ X ∧ ix x = i := fun {x i} => mem_filter
  have bl_sub : ∀ i, bl i ⊆ X := fun i => filter_subset _ _
  have bl_card : ∀ i, (bl i).card ≤ q := fun i => by
    have : (bl i).card ≤ (Ico (i * q) (i * q + q)).card := by
      refine card_le_card_of_injOn rk (fun x hx => ?_) (rk_inj.mono (bl_sub i))
      have hx := (mem_bl.mp hx).2
      have h1 := Nat.div_add_mod (rk x) q
      have h2 := Nat.mod_lt (rk x) hq
      change rk x / q = i at hx
      rw [hx, mul_comm] at h1
      rw [mem_coe, mem_Ico]; omega
    simpa using this
  have in_bl : ∀ x ∈ X, x ∈ bl (ix x) := fun x hx => mem_bl.mpr ⟨hx, rfl⟩
  let P1 : Finset (Finset V5) := (range K).biUnion fun i => (bl i).powersetCard 2
  have P1_card : P1.card ≤ K * q.choose 2 := calc
    P1.card ≤ ∑ i ∈ range K, ((bl i).powersetCard 2).card := card_biUnion_le
    _ ≤ ∑ i ∈ range K, q.choose 2 := sum_le_sum fun i _ => by
      rw [card_powersetCard]; exact Nat.choose_le_choose 2 (bl_card i)
    _ = K * q.choose 2 := by rw [sum_const, smul_eq_mul, card_range]
  let T1 := T.filter fun s => ∃ p ∈ P1, p ⊆ s ∧ p.card = 2
  have T1_card : T1.card ≤ K * q.choose 2 := (hT.card_le_pairs (filter_subset _ _) P1 fun s hs => (mem_filter.mp hs).2).trans P1_card
  let T3 : ℕ × ℕ × ℕ → Finset (Finset V5) := fun p => T.filter fun s => (∃ x ∈ bl p.1, ∃ y ∈ bl p.2.1, ∃ w ∈ bl p.2.2, s = {x, y, w}) ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2
  have T3_card : ∀ p, ((T3 p).card : ℝ) ≤ β := by
    rintro ⟨i, j, k⟩
    rcases (T3 (i, j, k)).eq_empty_or_nonempty with he | ⟨s0, hs0⟩
    · rw [he]; simpa using hβ
    obtain ⟨_, _, ij, jk⟩ := mem_filter.mp hs0
    have lt_t : ∀ {i j}, i < j → ∀ x ∈ bl i, ∀ y ∈ bl j, t x < t y := fun h x hx y hy => ix_t x y (by rw [(mem_bl.mp hx).2, (mem_bl.mp hy).2]; exact h)
    obtain ⟨m1, a1, a2⟩ := Finset.exists_between' ((bl i).image t) ((bl j).image t) (by
      simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact fun x hx y hy => lt_t ij x hx y hy)
    obtain ⟨m2, a3, a4⟩ := Finset.exists_between' ((bl j).image t) ((bl k).image t) (by
      simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; exact fun x hx y hy => lt_t jk x hx y hy)
    refine three_groups (P := bl i) (Q := bl j) (R := bl k) hS (hT.mono (Subset.refl X) (filter_subset _ _) fun s hs => (hT.face s (mem_filter.mp hs).1).1)
      (bl_sub i) (bl_sub j) (bl_sub k) (bl_card i) (bl_card j) (bl_card k) hf (m1 := m1) (m2 := m2) (z := z) ?_ ?_ ?_ ?_ hβ fun s hs => (mem_filter.mp hs).2.1
    · exact fun x hx => (div_lt_iff₀ (hf x (bl_sub _ hx))).mp (a1 _ (mem_image_of_mem t hx))
    · exact fun x hx => (lt_div_iff₀ (hf x (bl_sub _ hx))).mp (a2 _ (mem_image_of_mem t hx))
    · exact fun x hx => (div_lt_iff₀ (hf x (bl_sub _ hx))).mp (a3 _ (mem_image_of_mem t hx))
    · exact fun x hx => (lt_div_iff₀ (hf x (bl_sub _ hx))).mp (a4 _ (mem_image_of_mem t hx))
  have cover : T ⊆ T1 ∪ (range K ×ˢ range K ×ˢ range K).biUnion T3 := by
    intro s hs
    obtain ⟨sX, s3, _⟩ := hT.face s hs
    by_cases h : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ix x = ix y
    · obtain ⟨x, hx, y, hy, ne, e⟩ := h
      refine mem_union_left _ (mem_filter.mpr ⟨hs, {x, y}, mem_biUnion.mpr ⟨ix x, mem_range.mpr (ix_lt x (sX hx)), mem_powersetCard.mpr ⟨?_, card_pair ne⟩⟩, ?_, card_pair ne⟩)
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact in_bl _ (sX hx)
        · rw [mem_singleton.mp hw, e]; exact in_bl _ (sX hy)
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hx
        · rw [mem_singleton.mp hw]; exact hy
    push Not at h
    obtain ⟨x, y, w, xy, xw, yw, rfl⟩ := card_eq_three.mp s3
    have hx : x ∈ X := sX (by simp)
    have hy : y ∈ X := sX (by simp)
    have hw : w ∈ X := sX (by simp)
    have n1 := h x (by simp) y (by simp) xy
    have n2 := h x (by simp) w (by simp) xw
    have n3 := h y (by simp) w (by simp) yw
    refine mem_union_right _ (mem_biUnion.mpr ?_)
    have mk : ∀ u v r : V5, u ∈ X → v ∈ X → r ∈ X → ({x, y, w} : Finset V5) = {u, v, r} → ix u < ix v → ix v < ix r → ∃ a ∈ range K ×ˢ range K ×ˢ range K, ({x, y, w} : Finset V5) ∈ T3 a :=
      fun u v r hu hv hr e l1 l2 => ⟨(ix u, ix v, ix r), mem_product.mpr ⟨mem_range.mpr (ix_lt u hu), mem_product.mpr ⟨mem_range.mpr (ix_lt v hv), mem_range.mpr (ix_lt r hr)⟩⟩,
        mem_filter.mpr ⟨hs, ⟨u, in_bl u hu, v, in_bl v hv, r, in_bl r hr, e⟩, l1, l2⟩⟩
    rcases lt_or_gt_of_ne n1 with l1 | l1 <;> rcases lt_or_gt_of_ne n2 with l2 | l2 <;> rcases lt_or_gt_of_ne n3 with l3 | l3
    · exact mk x y w hx hy hw rfl l1 l3
    · exact mk x w y hx hw hy (by ext c; simp; tauto) l2 l3
    · omega
    · exact mk w x y hw hx hy (by ext c; simp; tauto) l2 l1
    · exact mk y x w hy hx hw (by ext c; simp; tauto) l1 l2
    · omega
    · exact mk y w x hy hw hx (by ext c; simp; tauto) l3 l2
    · exact mk w y x hw hy hx (by ext c; simp; tauto) l3 l1
  have s1 : T.card ≤ T1.card + ∑ p ∈ range K ×ˢ range K ×ˢ range K, (T3 p).card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have s2 : (T.card : ℝ) ≤ T1.card + ∑ p ∈ range K ×ˢ range K ×ˢ range K, ((T3 p).card : ℝ) := by exact_mod_cast s1
  have s3 : ∑ p ∈ range K ×ˢ range K ×ˢ range K, ((T3 p).card : ℝ) ≤ (K : ℝ) ^ 3 * β := by
    refine (sum_le_sum fun p _ => T3_card p).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_product, card_range, nsmul_eq_mul]; push_cast; ring
  have s4 : (T1.card : ℝ) ≤ K * (q : ℝ) ^ 2 / 2 := by
    have h1 : (T1.card : ℝ) ≤ K * (q.choose 2 : ℕ) := by exact_mod_cast T1_card
    have h2 : ((q.choose 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by have := Nat.choose_le_pow_div (α := ℝ) 2 q; simpa using this
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) K)
    linarith
  linarith

/-- **(LOW\*)** holds: `L n = o(n²)` -/
theorem lowstar : LOWstar := by
  rw [LOWstar, isLittleO_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hK0
  obtain ⟨n0, h0⟩ := settingS (ε / (8 * K)) (by positivity)
  filter_upwards [eventually_ge_atTop (K * (n0 + 1))] with n hn
  have hnK : (K : ℝ) ≤ n := by exact_mod_cast (Nat.le_mul_of_pos_right K (Nat.succ_pos n0)).trans hn
  have q0 : n0 ≤ n / K + 1 := by
    have : n0 + 1 ≤ n / K := (Nat.le_div_iff_mul_le hK1).mpr (by rw [mul_comm]; exact hn)
    omega
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  obtain ⟨X, T, hX, hc, hT, hTL⟩ := L_mem n
  have h := card_by_blocks (n := n) (K := K) (q := n / K + 1) (β := ε / (8 * K) * ((n / K + 1 : ℕ) : ℝ) ^ 2) (by positivity)
    (fun A B X _ _ _ C F h1 h2 h3 => h0 _ q0 A B X C F h1 h2 h3) (Nat.succ_pos _)
    (by rw [mul_add, mul_one]; have := Nat.div_add_mod n K; have := Nat.mod_lt n hK1; omega) hX hc hT
  rw [hTL] at h
  have hq : ((n / K + 1 : ℕ) : ℝ) ≤ 2 * (n / K) := by
    have h1 : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / K := Nat.cast_div_le
    have : 1 ≤ (n : ℝ) / K := (one_le_div hK0).mpr hnK
    push_cast; linarith
  have hq2 : ((n / K + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n ^ 2 / K ^ 2) := by
    calc ((n / K + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (n / K)) ^ 2 := by gcongr
      _ = _ := by ring
  have p1 : (K : ℝ) * ((n / K + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ ε / 2 * n ^ 2 := by
    calc (K : ℝ) * ((n / K + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ (K : ℝ) * (4 * ((n : ℝ) ^ 2 / (K : ℝ) ^ 2)) / 2 := by gcongr
      _ = 2 / (K : ℝ) * (n : ℝ) ^ 2 := by field_simp; ring
      _ ≤ ε / 2 * (n : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hK0]
        have : 4 < K * ε := by rwa [div_lt_iff₀ hε] at hK
        linarith
  have p2 : (K : ℝ) ^ 3 * (ε / (8 * K) * ((n / K + 1 : ℕ) : ℝ) ^ 2) ≤ ε / 2 * n ^ 2 := by
    calc (K : ℝ) ^ 3 * (ε / (8 * K) * ((n / K + 1 : ℕ) : ℝ) ^ 2) ≤ (K : ℝ) ^ 3 * (ε / (8 * K) * (4 * (n ^ 2 / K ^ 2))) := by gcongr
      _ = _ := by field_simp; ring
  linarith

/-- **(2C)** holds -/
theorem twoC : TwoC := twoC_iff_lowstar.mpr lowstar

/-- **`c* = 1/8`** -/
theorem cstar_eq : cstar = 1 / 8 := cstar_eq_of_twoC twoC
end Shapes
#print axioms Shapes.lowstar
#print axioms Shapes.twoC
#print axioms Shapes.cstar_eq
