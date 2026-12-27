import Bend.NS

/-!
# P1080, section 5, step 5: four hubs (the eight cases), in place of Ramsey's theorem a choice along an ultrafilter
-/
open Filter Topology Finset
namespace Shapes.Loeb

lemma four_inc {t1 t2 t3 t4 a b c d : K} (e1 e2 e3 : Bool) (t0 : t1 ≠ 0)
    (R1 : d - c + b - a = 0) (R2 : t1 * d - t2 * c + t3 * b - t4 * a = 0)
    (h3 : if e3 then ap (b / t4) (a / t3) else ap b a) (h2 : if e2 then ap (c / t3) (b / t2) else ap c b) (h1 : if e1 then ap (d / t2) (c / t1) else ap d c)
    (s1 : s t2 < s t1) (s2 : s t3 < s t2) (s3 : s t4 < s t3) (a0 : a ≠ 0) : False := by
  have nt : ∀ {x y : K}, s x < s y → x ≠ 0 := fun h e => by rw [e, s_top.mpr rfl] at h; exact not_top_lt h
  have t20 := nt s1; have t30 := nt s2; have t40 := nt s3
  -- the ratios as products
  have mv : ∀ {x y p q : K}, p ≠ 0 → q ≠ 0 → ap (x / p) (y / q) → ap (x * q) (y * p) := fun {x y p q} hp hq h => by
    have := h.mulr (mul_ne_zero hp hq)
    rwa [show x / p * (p * q) = x * q by field_simp, show y / q * (p * q) = y * p by field_simp] at this
  have sz : ∀ {x y p q : K}, p ≠ 0 → q ≠ 0 → s p < s q → ap (x / p) (y / q) → s x < s y := fun {x y p q} hp hq hs h => by
    have h' := (mv hp hq h).size
    have y0 : y ≠ 0 := fun e => (mv hp hq h).ne (by rw [e, zero_mul])
    by_contra hc
    rw [not_lt] at hc
    have h4 : s (y * p) ≤ s (x * p) := (s_mul_le hp).mpr hc
    have x0 : x ≠ 0 := fun e => (mv hp hq h).ne' (by rw [e, zero_mul])
    have h5 : s (x * p) < s (x * q) := by rw [mul_comm x p, mul_comm x q]; exact (s_mul_lt x0).mpr hs
    exact absurd (h4.trans_lt h5) (by rw [h']; exact lt_irrefl _)
  have b_a : s b ≤ s a := by
    cases e3
    · exact (show ap b a from h3).size.le
    · exact (sz t40 t30 s3 h3).le
  have c_b : s c ≤ s b := by
    cases e2
    · exact (show ap c b from h2).size.le
    · exact (sz t30 t20 s2 h2).le
  have b0 : b ≠ 0 := fun e => a0 (s_top.mp (top_le_iff.mp (by rw [← s_top.mpr e]; exact b_a)))
  have c0 : c ≠ 0 := fun e => b0 (s_top.mp (top_le_iff.mp (by rw [← s_top.mpr e]; exact c_b)))
  cases e1
  swap
  · -- `d` is the largest
    have h := sz t20 t0 s1 h1
    have : s d < s d := by
      conv_rhs => rw [show d = c - b + a by linear_combination R1]
      exact s_add' (s_sub' h (h.trans_le c_b)) (h.trans_le (c_b.trans b_a))
    exact lt_irrefl _ this
  have dc : ap d c := h1
  have M : ∀ {p q x y : K}, y ≠ 0 → p ≠ 0 → s p < s q → s x ≤ s y → s (p * x) < s (q * y) := fun {p q x y} hy hp h h' => by
    calc s (p * x) ≤ s (p * y) := by rw [mul_comm p x, mul_comm p y]; exact (s_mul_le hp).mpr h'
      _ < _ := (s_mul_lt hy).mpr h
  have d0 := dc.ne'
  cases e3
  · -- `t4 a` is the largest in the second relation
    have ba : ap b a := h3
    have k1 : s (t4 * a) < s (t3 * b) := M b0 t40 s3 ba.size.ge
    have k2 : s (t4 * a) < s (t2 * c) := by
      cases e2
      · exact M c0 t40 (s3.trans s2) (((show ap c b from h2).size.trans ba.size).ge)
      · have := (mv t30 t20 h2).size
        rw [show t2 * c = c * t2 by ring, this, show b * t3 = t3 * b by ring]; exact k1
    have k3 : s (t4 * a) < s (t1 * d) := by
      have : s (t2 * c) < s (t1 * d) := M d0 t20 s1 dc.size.ge
      exact k2.trans this
    have : s (t4 * a) < s (t4 * a) := by
      conv_rhs => rw [show t4 * a = t1 * d - t2 * c + t3 * b by linear_combination -R2]
      exact s_add' (s_sub' k3 k2) k1
    exact lt_irrefl _ this
  have a_b := sz t40 t30 s3 h3
  cases e2
  · have cb : ap c b := h2
    have k1 : s b < s (d - c) := by have : s c < s (d - c) := dc; rwa [cb.size] at this
    have : s b < s b := by
      conv_rhs => rw [show b = a - (d - c) by linear_combination R1]
      exact s_sub' a_b k1
    exact lt_irrefl _ this
  · have k1 : s (b * t3) < s (c * t2 - b * t3) := mv t30 t20 h2
    have k2 : s (b * t3) < s (a * t4 - b * t3) := (mv t40 t30 h3).symm
    have k3 : s (b * t3) < s (t1 * d) := by
      rw [← (mv t30 t20 h2).size, mul_comm c t2]; exact M d0 t20 s1 dc.size.ge
    have : s (b * t3) < s (b * t3) := by
      conv_rhs => rw [show b * t3 = t1 * d - (c * t2 - b * t3) - (a * t4 - b * t3) by linear_combination -R2]
      exact s_sub' (s_sub' k3 k1) k2
    exact lt_irrefl _ this

lemma four {t1 t2 t3 t4 a b c d : K} (e1 e2 e3 : Bool) (t1' : t1 ≠ 0) (t4' : t4 ≠ 0) (a0 : a ≠ 0) (d0 : d ≠ 0)
    (R1 : d - c + b - a = 0) (R2 : t1 * d - t2 * c + t3 * b - t4 * a = 0)
    (h3 : if e3 then ap (b / t4) (a / t3) else ap b a) (h2 : if e2 then ap (c / t3) (b / t2) else ap c b) (h1 : if e1 then ap (d / t2) (c / t1) else ap d c)
    (hs : (s t2 < s t1 ∧ s t3 < s t2 ∧ s t4 < s t3) ∨ (s t1 < s t2 ∧ s t2 < s t3 ∧ s t3 < s t4)) : False := by
  rcases hs with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
  · exact four_inc e1 e2 e3 t1' R1 R2 h3 h2 h1 s1 s2 s3 a0
  · refine four_inc (a := d) (b := c) (c := b) (d := a) e3 e2 e1 t4' (by linear_combination -R1) (by linear_combination -R2) ?_ ?_ ?_ s3 s2 s1 d0
    · split_ifs at h1 ⊢; exacts [ap.symm h1, ap.symm h1]
    · split_ifs at h2 ⊢; exacts [ap.symm h2, ap.symm h2]
    · split_ifs at h3 ⊢; exacts [ap.symm h3, ap.symm h3]

/-- in place of Ramsey's theorem: every colouring of the triples of whole numbers with finitely many colours has four numbers with all four triples of one colour -/
lemma ramsey {C : Type} [Fintype C] (f : ℕ → ℕ → ℕ → C) : ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ f i j k = f i j l ∧ f i j l = f i k l ∧ f i k l = f j k l := by
  classical
  let V : Ultrafilter ℕ := hyperfilter ℕ
  have lim : ∀ g : ℕ → C, ∃ c, ∀ᶠ n in (V : Filter ℕ), g n = c := fun g => by
    by_contra hc
    push Not at hc
    have hc : ∀ c, ∀ᶠ n in (V : Filter ℕ), g n ≠ c := fun c => Ultrafilter.eventually_not.mpr (by simpa using hc c)
    have : ∀ c ∈ (univ : Finset C), ∀ᶠ n in (V : Filter ℕ), g n ≠ c := fun c _ => hc c
    obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).mpr this).exists
    exact hn _ (mem_univ _) rfl
  choose g hg using fun i j => lim (f i j)
  choose h hh using fun i => lim (g i)
  obtain ⟨c, hc⟩ := lim h
  have gt : ∀ i, ∀ᶠ n in (V : Filter ℕ), i < n := fun i => Nat.hyperfilter_le_atTop (eventually_gt_atTop i)
  obtain ⟨i, hi⟩ := hc.exists
  obtain ⟨j, j1, j2, j3⟩ := ((hh i).and (hc.and (gt i))).exists
  obtain ⟨k, k1, k2, k3, k4⟩ := ((hg i j).and ((hh i).and ((hh j).and (gt j)))).exists
  obtain ⟨l, l1, l2, l3, l4⟩ := ((hg i j).and ((hg i k).and ((hg j k).and (gt k)))).exists
  refine ⟨i, j, k, l, j3, k4, l4, by rw [k1, l1], ?_, ?_⟩
  · rw [l1, l2, j1, k2]
  · rw [l2, l3, k2, k3, hi, j2]
end Shapes.Loeb
#print axioms Shapes.Loeb.four
#print axioms Shapes.Loeb.ramsey
