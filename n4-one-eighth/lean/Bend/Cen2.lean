import Bend.Hub2

/-!
# P1088, P1099: null classes, near members lie at the hub, separation of two members (Lemmas 2 to 5 of P1099)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

lemma le_of_s {x y : K} (h : s x ≤ s y) : ∃ n : ℕ, |y| ≤ n * |x| := by
  by_contra hc; push Not at hc
  exact absurd (s_lt.mpr hc) (not_lt.mpr h)

lemma st_gap {z : K} (hz : Fi z) {q : ℝ} (h : q < st z) : 0 < z - cK q ∧ s (z - cK q) = 0 := by
  have h1 : 0 < z - cK q := sub_pos.mpr (lt_of_st hz h)
  refine ⟨h1, le_antisymm ?_ (hz.sub (Fi.cK q))⟩
  by_contra hc
  have h2 : Sm (z - cK q) := not_le.mp hc
  have := h2.st; rw [st_sub hz (Fi.cK q), st_cK] at this; linarith

namespace Two
variable {Y : Two} {v : Fin 5 → K} {Λ : Subfield K} {x : Pt Y.X} {k l : K}

lemma R.z1' {m : Pt Y.M} (h : m ∈ Y.R v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) {σ c d : K} (hσ : σ = 1 ∨ σ = -1) (hc : c ∈ Λ) (hd : d ∈ Λ) (c0 : 0 < c) (d0 : 0 ≤ d)
    (hB : 2 * c ≤ σ * Y.eB v k l (Y.pB m)) (hA : -d ≤ σ * Y.eA v k l (Y.pA m)) (h1 : 8 * d ≤ c * Y.t x) (h2 : 4 * |Y.eX v k l x| < c * Y.t x) : False := by
  have t0 : 0 < Y.t x := Y.tp x
  have e : Y.swap.eX v l k x = Y.eX v k l x / Y.t x := Y.swX v k l x
  have e' : Y.swap.t x = 1 / Y.t x := Y.swap_t x
  refine R.z1 (Y := Y.swap) (R.sw h) hΛ.swap hl hk hσ hc hd c0 d0 hB hA ?_ ?_
  · rw [e', mul_one_div, ← mul_div_assoc, div_le_iff₀ t0]; exact h1
  · rw [e, abs_div, abs_of_pos t0, ← mul_div_assoc, div_lt_iff₀ t0]; exact h2

/-- a size of `t b` from the numbers cannot carry many members -/
lemma At.nob (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) {c : K} (hc : c ∈ Λ) (c0 : c ≠ 0) : Y.kx x (Y.G ∩ {m | s (Y.t x * Y.eB v k l (Y.pB m)) = s c}) = 0 := by
  by_contra h0
  obtain ⟨d, hd, r⟩ := quB hΛ hk hl x
  have t0 : Y.t x ≠ 0 := (Y.tp x).ne'
  have e : ∀ m, s (Y.t x * Y.eB v k l (Y.pB m)) = s c → s (Y.eB v k l (Y.pB m)) = s (c / Y.t x) := fun m hm => by
    rw [← s_mul_eq t0, div_mul_cancel₀ _ t0, mul_comm]; exact hm
  have c1 : c / Y.t x ≠ 0 := div_ne_zero c0 t0
  obtain ⟨j, hj⟩ := r.cl (σ := s (c / Y.t x)) (fun h => c1 (s_top.mp h)) fun hz => h0 (measure_mono_null (fun m hm => e m hm.2) hz)
  have d0 : d j ≠ 0 := fun h => c1 (s_top.mp (by rw [← hj, h]; exact s_top.mpr rfl))
  refine h.gen (fun hz => h0 (measure_mono_null Set.inter_subset_left hz)) (c / d j) (div_mem hc (hd j)) ?_
  rw [← s_mul_eq d0, div_mul_cancel₀ _ d0, mul_comm, s_mul, hj, ← s_mul, div_mul_cancel₀ _ t0]
lemma At.noa (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) {c : K} (hc : c ∈ Λ) (c0 : c ≠ 0) : Y.kx x (Y.G ∩ {m | s (Y.eA v k l (Y.pA m)) = s (Y.t x * c)}) = 0 := by
  refine measure_mono_null ?_ (h.swap.nob hΛ.swap hl hk hc c0)
  rintro m ⟨h1, h2⟩
  have t0 : Y.t x ≠ 0 := (Y.tp x).ne'
  refine ⟨h1, ?_⟩
  have e' : Y.swap.t x = 1 / Y.t x := Y.swap_t x
  show s (Y.swap.t x * Y.eA v k l (Y.pA m)) = s c
  rw [e', s_mul, show s (Y.eA v k l (Y.pA m)) = s (Y.t x * c) from h2, ← s_mul, ← mul_assoc, one_div_mul_cancel t0, one_mul]

/-- **far members lie in null classes** -/
lemma At.cls (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) :
    ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) → ∀ c ∈ Λ, s (Y.eA v k l (Y.pA m)) ≠ s c := by
  haveI := hΛ.ct.to_subtype
  have key : ∀ c : Λ, ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) → s (Y.eA v k l (Y.pA m)) ≠ s (c : K) := fun ⟨c, hc⟩ => by
    refine h.by ?_
    by_contra h0
    set S := {m | m ∈ Y.R v Λ x ∧ ¬ (s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) → s (Y.eA v k l (Y.pA m)) ≠ s c)} with hS
    have mS : ∀ m ∈ S, m ∈ Y.R v Λ x ∧ s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) ∧ s (Y.eA v k l (Y.pA m)) = s c := fun m hm => by
      have := hm.2; push Not at this; exact ⟨hm.1, this.1, this.2⟩
    have t0 : 0 < Y.t x := Y.tp x
    obtain ⟨m0, hm0⟩ := ex_of h0
    have cX : s c < s (Y.eX v k l x) := by rw [← (mS m0 hm0).2.2]; exact (mS m0 hm0).2.1
    have c0 : c ≠ 0 := ntop cX
    have D0 : 0 < |c| := abs_pos.mpr c0
    have Dm : |c| ∈ Λ := by rcases abs_choice c with e | e <;> rw [e]; exacts [hc, neg_mem hc]
    obtain ⟨d, hd, r⟩ := quB hΛ hk hl x
    have two : (2 : K) ∈ Λ := by exact_mod_cast natCast_mem Λ 2
    -- `b` not small
    have n1 : Y.kx x (S ∩ {m | s c < s (Y.t x * Y.eB v k l (Y.pB m))}) = 0 := by
      by_contra h1
      obtain ⟨j, g1, m2, hm2, g2⟩ := r.lo h1
      obtain ⟨m, hm, g3⟩ := ex_of g1
      have g3 : |Y.eB v k l (Y.pB m)| ≤ d j := g3
      have d0 : 0 ≤ d j := (abs_nonneg _).trans g3
      obtain ⟨n, hn⟩ := le_of_s (mS m hm.1).2.2.le
      have g4 : s c < s (Y.t x * d j) := lt_of_lt_of_le hm2.2 (s_le_of_abs (by
        rw [abs_mul, abs_mul, abs_of_nonneg d0]; exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _)))
      have q1 := s_lt1 g4 (16 * (n + 1))
      have q2 := s_lt1 cX (8 * (n + 1))
      rw [abs_of_nonneg (mul_nonneg t0.le d0)] at q1
      have np : (0 : K) < n + 1 := by positivity
      have nm : (n + 1 : K) ∈ Λ := by exact_mod_cast natCast_mem Λ (n + 1)
      push_cast at q1 q2
      obtain ⟨σ, hσ, e⟩ := sgn_ex (Y.eA v k l (Y.pA m))
      refine R.z1 (mS m hm.1).1 hΛ hk hl hσ (c := |c| / (n + 1) / 2) (half_mem (div_mem Dm nm)) (hd j) (by positivity) d0 ?_ ((neg_le_neg g3).trans (sgn_ge hσ _)) ?_ ?_
      · rw [e, mul_div_cancel₀ _ (two_ne_zero), div_le_iff₀ np]
        nlinarith [abs_nonneg (Y.eA v k l (Y.pA m))]
      · rw [div_div, le_div_iff₀ (by positivity)]; linarith
      · rw [div_div, lt_div_iff₀ (by positivity)]; linarith
    -- `b` not large
    have n2 : Y.kx x (S ∩ {m | s (Y.t x * Y.eB v k l (Y.pB m)) < s c}) = 0 := by
      by_contra h1
      obtain ⟨j, g1, m1, hm1, g2⟩ := r.hi h1
      obtain ⟨m, hm, g3⟩ := ex_of g1
      have g3 : d j ≤ |Y.eB v k l (Y.pB m)| := g3
      have m1b := hm1.2
      have b0 : Y.eB v k l (Y.pB m1) ≠ 0 := fun e => ntop m1b (by rw [e, mul_zero])
      have d0 : 0 < d j := (abs_pos.mpr b0).trans_le g2
      obtain ⟨n, hn⟩ := le_of_s (mS m hm.1).2.2.ge
      have g4 : s (Y.t x * d j) < s c := lt_of_le_of_lt (s_le_of_abs (by
        rw [abs_mul, abs_mul, abs_of_pos d0]; exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _))) m1b
      have q1 := s_lt1 g4 (16 * n)
      have q2 := s_lt1 (g4.trans cX) 8
      rw [abs_of_pos (mul_pos t0 d0)] at q1 q2
      push_cast at q1 q2
      obtain ⟨σ, hσ, e⟩ := sgn_ex (Y.eB v k l (Y.pB m))
      refine R.z1' (mS m hm.1).1 hΛ hk hl hσ (c := d j / 2) (half_mem (hd j)) (d := n * |c|) (mul_mem (natCast_mem Λ n) Dm) (half_pos d0) (by positivity) ?_ ((neg_le_neg hn).trans (sgn_ge hσ _)) ?_ ?_
      · rw [e]; linarith
      · nlinarith
      · nlinarith
    refine h0 (measure_mono_null (fun m hm => ?_) (measure_union_null (measure_union_null n1 n2) (h.nob hΛ hk hl hc c0)))
    rcases lt_trichotomy (s c) (s (Y.t x * Y.eB v k l (Y.pB m))) with h1 | h1 | h1
    · exact Or.inl (Or.inl ⟨hm, h1⟩)
    · exact Or.inr ⟨hm.1.1, h1.symm⟩
    · exact Or.inl (Or.inr ⟨hm, h1⟩)
  filter_upwards [ae_all_iff.mpr key] with m hm hG h1 c hc using hm ⟨c, hc⟩ hG h1

/-- **near members lie at the hub**, first kind -/
lemma At.flat_a (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) (x0 : Y.eX v k l x ≠ 0) (hn : Y.kx x (Y.G ∩ {m | s (Y.eA v k l (Y.pA m)) = s (Y.eX v k l x)}) ≠ 0) :
    ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eX v k l x) ≤ s (Y.eA v k l (Y.pA m)) → s (Y.eX v k l x) < s (Y.t x * Y.eB v k l (Y.pB m)) ∧ s (Y.eX v k l x) < s (Y.eA v k l (Y.pA m) - Y.eX v k l x) := by
  obtain ⟨c, hc, q⟩ := quA hΛ hk hl x
  obtain ⟨i, hi⟩ := q.cl (σ := s (Y.eX v k l x)) (fun e => x0 (s_top.mp e)) fun hz => hn (measure_mono_null Set.inter_subset_right hz)
  have ci0 : c i ≠ 0 := fun e => x0 (s_top.mp (by rw [← hi, e]; exact s_top.mpr rfl))
  set D := |c i| with hD
  have D0 : 0 < D := abs_pos.mpr ci0
  have Dm : D ∈ Λ := by rw [hD]; rcases abs_choice (c i) with e | e <;> rw [e]; exacts [hc i, neg_mem (hc i)]
  have sD : s D = s (Y.eX v k l x) := by rw [hD, ← hi]; exact ArchimedeanClass.mk_abs _
  have t0 : 0 < Y.t x := Y.tp x
  -- first part
  have a1 : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eX v k l x) ≤ s (Y.eA v k l (Y.pA m)) → s (Y.eX v k l x) < s (Y.t x * Y.eB v k l (Y.pB m)) := by
    filter_upwards [h.out_a hΛ hk hl, measure_eq_zero_iff_ae_notMem.mp (h.nob hΛ hk hl (hc i) ci0)] with m h1 h2 hG h3
    refine lt_of_le_of_ne (not_lt.mp fun h4 => absurd (h1 hG h4) (not_lt.mpr h3)) fun h4 => h2 ⟨hG, ?_⟩
    show _ = s (c i); rw [hi]; exact h4.symm
  suffices H : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eX v k l x) ≤ s (Y.eA v k l (Y.pA m)) → s (Y.eX v k l x) < s (Y.t x * Y.eB v k l (Y.pB m)) → s (Y.eX v k l x) < s (Y.eA v k l (Y.pA m) - Y.eX v k l x) by
    filter_upwards [a1, H] with m h1 h2 hG h3 using ⟨h1 hG h3, h2 hG h3 (h1 hG h3)⟩
  refine h.by ?_
  by_contra h0
  obtain ⟨d, hd, r⟩ := quB hΛ hk hl x
  obtain ⟨j, g1, m2, hm2, g2⟩ := r.lo h0
  obtain ⟨m, hm, g3⟩ := ex_of g1
  have g3 : |Y.eB v k l (Y.pB m)| ≤ d j := g3
  have d0 : 0 ≤ d j := (abs_nonneg _).trans g3
  have hm22 := hm2.2; have hm12 := hm.2; push Not at hm22 hm12
  obtain ⟨u1, u2, u3⟩ := hm12
  have g4 : s D < s (d j * Y.t x) := by
    rw [sD]; refine lt_of_lt_of_le hm22.2.1 (s_le_of_abs ?_)
    rw [mul_comm (d j), abs_mul, abs_mul, abs_of_nonneg d0]; exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _)
  obtain ⟨p1, p2, p3, p4, p5⟩ := R.bd hm.1
  -- standard parts
  have Dn : D ≠ 0 := D0.ne'
  have fin : ∀ {z : K}, s D ≤ s z → Fi (z / D) := fun {z} hz => by
    have := (s_mul_le (x := 1) (y := z / D) Dn).mp (by rwa [one_mul, div_mul_cancel₀ _ Dn])
    rwa [s_one] at this
  have fA := fin (z := Y.eA v k l (Y.pA m)) (by rw [sD]; exact u1)
  have fX := fin (z := Y.eX v k l x) sD.le
  have ne : st (Y.eA v k l (Y.pA m) / D) ≠ st (Y.eX v k l x / D) := fun e => by
    have : Sm (Y.eA v k l (Y.pA m) / D - Y.eX v k l x / D) := (sm_iff (fA.sub fX)).mpr (by rw [st_sub fA fX, e, sub_self])
    rw [← sub_div] at this
    have := (s_mul_lt (x := 1) (y := (Y.eA v k l (Y.pA m) - Y.eX v k l x) / D) Dn).mpr (by rw [s_one]; exact this)
    rw [one_mul, div_mul_cancel₀ _ Dn, sD] at this
    exact absurd this (not_lt.mpr u3)
  -- the cut
  obtain ⟨σ, q, hσ, q1, q2⟩ : ∃ σ : K, ∃ q : ℚ, (σ = 1 ∨ σ = -1) ∧ (0 < σ * (Y.eA v k l (Y.pA m) - q * D) ∧ s (σ * (Y.eA v k l (Y.pA m) - q * D)) = s D) ∧
      (σ * (Y.eX v k l x - q * D) < 0 ∧ s (σ * (Y.eX v k l x - q * D)) = s D) := by
    have cq : ∀ q : ℚ, cK (q : ℝ) = (q : K) := fun q => map_ratCast cK q
    have pos : ∀ {z : K} {q : ℚ}, Fi (z / D) → (q : ℝ) < st (z / D) → 0 < z - q * D ∧ s (z - q * D) = s D := fun {z q} f1 h1 => by
      obtain ⟨h2, h3⟩ := st_gap f1 h1
      rw [cq] at h2 h3
      have e : z - q * D = (z / D - q) * D := by rw [sub_mul, div_mul_cancel₀ _ Dn]
      rw [e]; exact ⟨mul_pos h2 D0, by rw [s_mul, h3, zero_add]⟩
    have neg : ∀ {z : K} {q : ℚ}, Fi (z / D) → st (z / D) < (q : ℝ) → z - q * D < 0 ∧ s (z - q * D) = s D := fun {z q} f1 h1 => by
      obtain ⟨h2, h3⟩ := pos (z := -z) (q := -q) (by rw [neg_div]; exact f1.neg) (by rw [neg_div, st_neg]; push_cast; linarith)
      have e : z - q * D = -(-z - ((-q : ℚ) : K) * D) := by push_cast; ring
      rw [e]; exact ⟨neg_lt_zero.mpr h2, by rw [s_neg]; exact h3⟩
    rcases lt_or_gt_of_ne ne with h1 | h1
    · obtain ⟨q, h2, h3⟩ := exists_rat_btwn h1
      obtain ⟨a1, a2⟩ := neg fA h2; obtain ⟨b1, b2⟩ := pos fX h3
      exact ⟨-1, q, Or.inr rfl, ⟨by rw [neg_one_mul]; linarith, by rw [neg_one_mul, s_neg]; exact a2⟩, by rw [neg_one_mul]; linarith, by rw [neg_one_mul, s_neg]; exact b2⟩
    · obtain ⟨q, h2, h3⟩ := exists_rat_btwn h1
      obtain ⟨a1, a2⟩ := pos fA h3; obtain ⟨b1, b2⟩ := neg fX h2
      exact ⟨1, q, Or.inl rfl, by rw [one_mul]; exact ⟨a1, a2⟩, by rw [one_mul]; exact ⟨b1, b2⟩⟩
  have qm : (q : K) ∈ Λ := SubfieldClass.ratCast_mem Λ q
  have aq : (|q| : K) ∈ Λ := by rcases abs_choice (q : K) with e | e <;> rw [e]; exacts [qm, neg_mem qm]
  have two : (2 : K) ∈ Λ := by exact_mod_cast natCast_mem Λ 2
  have hσ' : σ ∈ Λ := by rcases hσ with rfl | rfl; exacts [one_mem _, neg_mem (one_mem _)]
  obtain ⟨w, hw⟩ : ∃ w : K, w = 2 * d j + 2 * (Y.ε * ((|(q : K)| + 1) * D)) := ⟨_, rfl⟩
  have wm : w ∈ Λ := by rw [hw]; exact add_mem (mul_mem two (hd j)) (mul_mem two (mul_mem hΛ.ε (mul_mem (add_mem aq (one_mem _)) Dm)))
  have e1 : 0 < Y.ε * ((|(q : K)| + 1) * D) := mul_pos Y.ε0 (by positivity)
  have w0 : 0 < w := by rw [hw]; linarith
  -- `w t` is small
  have wt : s D < s (w * Y.t x) := by
    have e : w * Y.t x = 2 * (d j * Y.t x) + (2 * (|(q : K)| + 1)) * (Y.ε * Y.t x * D) := by rw [hw]; ring
    have fi : ∀ z : ℚ, (0 : ArchimedeanClass K) ≤ s (z : K) := fun z => by
      have := Fi.cK (z : ℝ); rwa [show cK (z : ℝ) = (z : K) from map_ratCast cK z] at this
    have f2 : (0 : ArchimedeanClass K) ≤ s (2 : K) := by have := fi 2; push_cast at this; exact this
    have f3 : (0 : ArchimedeanClass K) ≤ s (2 * (|(q : K)| + 1)) := by have := fi (2 * (|q| + 1)); push_cast at this; exact this
    have te : s (1 : K) < s (Y.ε * Y.t x) := by
      have := Y.tε m hm.1.1
      have e : Y.t (Y.pX m) = Y.t x := hm.1.2.1.ev (Y.ix _)
      change _ < s (Y.ε * Y.t (Y.pX m)) at this; rwa [e] at this
    rw [e]
    refine s_add' (g4.trans_le ?_) (lt_of_lt_of_le ?_ (le_add_of_nonneg_left f3 |>.trans_eq (s_mul _ _).symm))
    · rw [s_mul 2]; exact le_add_of_nonneg_left f2
    · have := (s_mul_lt (x := 1) (y := Y.ε * Y.t x) Dn).mpr te; rwa [one_mul] at this
  have e2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have wa : |w * Y.a2 (Y.pA m)| ≤ w * Y.t x := by
    rw [abs_mul, abs_of_pos w0]; exact mul_le_mul_of_nonneg_left (p4.trans (by linarith [Y.τ0])) w0.le
  have key := hm.1.2.2 k hk l hl (-(σ * w)) (neg_mem (mul_mem hσ' wm)) (q * D) (mul_mem qm Dm) σ hσ (by
      have e : σ * (Y.eA v k l (Y.pA m) - q * D - -(σ * w) * Y.a2 (Y.pA m)) = σ * (Y.eA v k l (Y.pA m) - q * D) + (σ * σ) * (w * Y.a2 (Y.pA m)) := by ring
      rw [e, e2, one_mul]
      have := s_lt1 (q1.2.trans_lt wt) 1
      rw [Nat.cast_one, one_mul, abs_of_pos q1.1, abs_of_pos (mul_pos w0 t0)] at this
      linarith [(abs_le.mp wa).1]) (by
      have e : σ * (Y.eB v k l (Y.pB m) - -(σ * w) - q * D * Y.b1 (Y.pB m)) = σ * Y.eB v k l (Y.pB m) + (σ * σ) * w - σ * (q * D * Y.b1 (Y.pB m)) := by ring
      rw [e, e2, one_mul]
      have h1 := (neg_le_neg g3).trans (sgn_ge hσ (Y.eB v k l (Y.pB m)))
      have h2 : σ * (q * D * Y.b1 (Y.pB m)) ≤ |(q : K)| * D * Y.ε := by
        calc _ ≤ |q * D * Y.b1 (Y.pB m)| := by rcases hσ with rfl | rfl; · rw [one_mul]; exact le_abs_self _
                                               · rw [neg_one_mul]; exact neg_le_abs _
          _ = |(q : K)| * D * |Y.b1 (Y.pB m)| := by rw [abs_mul, abs_mul, abs_of_pos D0]
          _ ≤ _ := mul_le_mul_of_nonneg_left p5 (by positivity)
      have : w = 2 * d j + 2 * (|(q : K)| * D * Y.ε) + 2 * (Y.ε * D) := by rw [hw]; ring
      have := mul_pos Y.ε0 D0
      have : 0 ≤ |(q : K)| * D * Y.ε := by have := Y.ε0; positivity
      linarith)
  have e : σ * (Y.eX v k l x - q * D - -(σ * w) * Y.t x) = σ * (Y.eX v k l x - q * D) + (σ * σ) * (w * Y.t x) := by ring
  rw [e, e2, one_mul] at key
  have := s_lt1 (q2.2.trans_lt wt) 1
  rw [Nat.cast_one, one_mul, abs_of_neg q2.1, abs_of_pos (mul_pos w0 t0)] at this
  linarith

/-- **near members lie at the hub** -/
lemma At.flat (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) (x0 : Y.eX v k l x ≠ 0) :
    (∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eX v k l x) ≤ s (Y.eA v k l (Y.pA m)) → s (Y.eX v k l x) < s (Y.t x * Y.eB v k l (Y.pB m)) ∧ s (Y.eX v k l x) < s (Y.eA v k l (Y.pA m) - Y.eX v k l x)) ∨
    (∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eX v k l x) ≤ s (Y.eA v k l (Y.pA m)) → s (Y.eX v k l x) < s (Y.eA v k l (Y.pA m)) ∧ s (Y.eX v k l x) < s (Y.t x * Y.eB v k l (Y.pB m) - Y.eX v k l x)) := by
  have t0 : Y.t x ≠ 0 := (Y.tp x).ne'
  by_cases h1 : Y.kx x (Y.G ∩ {m | s (Y.eA v k l (Y.pA m)) = s (Y.eX v k l x)}) = 0
  swap
  · exact Or.inl (h.flat_a hΛ hk hl x0 h1)
  have e : Y.swap.eX v l k x = Y.eX v k l x / Y.t x := Y.swX v k l x
  have e' : Y.swap.t x = 1 / Y.t x := Y.swap_t x
  right
  by_cases h2 : Y.kx x (Y.G ∩ {m | s (Y.t x * Y.eB v k l (Y.pB m)) = s (Y.eX v k l x)}) = 0
  · filter_upwards [h.out_a hΛ hk hl, h.f1 hΛ hk hl, measure_eq_zero_iff_ae_notMem.mp h1, measure_eq_zero_iff_ae_notMem.mp h2] with m g1 g2 g3 g4 hG g5
    rcases min_le_iff.mp (g2 hG) with g6 | g6
    · exact absurd ⟨hG, le_antisymm g6 g5⟩ g3
    · exact absurd ⟨hG, le_antisymm g6 (not_lt.mp fun g7 => absurd (g1 hG g7) (not_lt.mpr g5))⟩ g4
  · have key := h.swap.flat_a hΛ.swap hl hk (by rw [e]; exact div_ne_zero x0 t0) (fun hz => h2 (measure_mono_null (t := Y.G ∩ {m | s (Y.eB v k l (Y.pB m)) = s (Y.swap.eX v l k x)}) (fun m hm => ⟨hm.1, by
      show s (Y.eB v k l (Y.pB m)) = s (Y.swap.eX v l k x)
      rw [e, ← s_mul_eq t0, div_mul_cancel₀ _ t0, mul_comm]; exact hm.2⟩) hz))
    filter_upwards [key, h.out_a hΛ hk hl] with m g1 g2 hG g3
    have g4 : s (Y.eX v k l x) ≤ s (Y.t x * Y.eB v k l (Y.pB m)) := not_lt.mp fun g7 => absurd (g2 hG g7) (not_lt.mpr g3)
    obtain ⟨g5, g6⟩ := g1 hG (by
      show s (Y.swap.eX v l k x) ≤ s (Y.eB v k l (Y.pB m))
      rw [e, ← s_mul_le t0, div_mul_cancel₀ _ t0, mul_comm]; exact g4)
    change s (Y.swap.eX v l k x) < s (Y.swap.t x * Y.eA v k l (Y.pA m)) at g5
    change s (Y.swap.eX v l k x) < s (Y.eB v k l (Y.pB m) - Y.swap.eX v l k x) at g6
    rw [e, e', ← s_mul_lt t0, div_mul_cancel₀ _ t0, mul_comm (1 / Y.t x), mul_assoc, one_div_mul_cancel t0, mul_one] at g5
    rw [e, ← s_mul_lt t0, div_mul_cancel₀ _ t0, sub_mul, div_mul_cancel₀ _ t0, mul_comm] at g6
    exact ⟨g5, g6⟩

/-- a number of `Λ` between two sizes -/
lemma At.betw (h : Y.At v Λ x) (hΛ : Y.Nums v Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) (z : K) :
    ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) → s (Y.eA v k l (Y.pA m)) ≠ s z ∧ (s (Y.eA v k l (Y.pA m)) < s z → ∃ c ∈ Λ, s c < s z ∧ s (Y.eA v k l (Y.pA m)) < s c) := by
  obtain ⟨c, hc, q⟩ := quA hΛ hk hl x
  have h1 := h.cls hΛ hk hl
  have a1 : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) → s (Y.eA v k l (Y.pA m)) ≠ s z := by
    by_cases h2 : Y.kx x {m | s (Y.eA v k l (Y.pA m)) = s z} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with m hm _ _ using hm
    · by_cases z0 : z = 0
      · refine ae_of_all _ fun m _ h3 h4 => ntop h3 (s_top.mp (by rw [h4, z0]; exact s_top.mpr rfl))
      obtain ⟨i, hi⟩ := q.cl (σ := s z) (fun e => z0 (s_top.mp e)) h2
      filter_upwards [h1] with m h3 hG h4
      rw [← hi]; exact h3 hG h4 _ (hc i)
  have a2 : ∀ᵐ m ∂Y.kx x, m ∈ Y.G → s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) → s (Y.eA v k l (Y.pA m)) < s z → ∃ c ∈ Λ, s c < s z ∧ s (Y.eA v k l (Y.pA m)) < s c := by
    have : Y.kx x {m | (m ∈ Y.G ∧ s (Y.eA v k l (Y.pA m)) < s (Y.eX v k l x) ∧ s (Y.eA v k l (Y.pA m)) < s z) ∧ ¬ ∃ c ∈ Λ, s c < s z ∧ s (Y.eA v k l (Y.pA m)) < s c} = 0 := by
      by_contra h0
      obtain ⟨i, g1, m1, hm1, g2⟩ := q.hi h0
      refine g1 (null_ae h1 fun m hm h2 => hm.1.2 ⟨c i, hc i, ?_, ?_⟩)
      · refine (s_le_of_abs ?_).trans_lt hm1.1.2.2
        rw [abs_of_nonneg ((abs_nonneg _).trans g2)]; exact g2
      · refine lt_of_le_of_ne (s_le_of_abs ?_) (h2 hm.1.1.1 hm.1.1.2.1 _ (hc i))
        rw [abs_of_nonneg ((abs_nonneg _).trans g2)]; exact hm.2
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with m hm hG h2 h3
    by_contra hc'; exact hm ⟨⟨hG, h2, h3⟩, hc'⟩
  filter_upwards [a1, a2] with m g1 g2 hG g3 using ⟨g1 hG g3, g2 hG g3⟩
end Two
end Shapes.Loeb
