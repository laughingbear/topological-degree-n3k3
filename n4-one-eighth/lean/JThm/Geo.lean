import JThm.Curves

/-!
# Theorem J: the return rule and the three-level lemma
-/
open Finset
namespace Shapes.JThm
open Shapes.Curve
variable {P Q X : Type} [Fintype Q] [Nonempty Q] {K : Conf P Q X}

/-- the cell of `q_j`: the points where `q_j` is a smallest one -/
def Cell (K : Conf P Q X) (j : Q) (u : ℝ × ℝ) : Prop := ev (K.q j) u = fm K.q u

lemma At.cell {m : P × Q × X} {z : ℝ × ℝ} (h : At K m z) : Cell K m.2.1 z := h.g

omit [Fintype Q] [Nonempty Q] in
lemma line {r u : ℝ} (h : r < u) (a d : ℝ) : ∃ α β : ℝ, pt α β r = (a, r) ∧ pt α β u = (d, u) ∧ ∀ s, (pt α β s).1 * (u - r) = (u - s) * a + (s - r) * d := by
  have : u - r ≠ 0 := by linarith
  refine ⟨(d - a) / (u - r), a - (d - a) / (u - r) * r, Prod.ext ?_ rfl, Prod.ext ?_ rfl, fun s => ?_⟩ <;> simp only [pt] <;> field_simp <;> ring

/-- cells are convex -/
lemma Cell.conv {j : Q} {α β r s u : ℝ} (h1 : r < s) (h2 : s < u) (a : Cell K j (pt α β r)) (b : Cell K j (pt α β u)) : Cell K j (pt α β s) := by
  refine le_antisymm ?_ (fm_le _ _ _)
  have := fm_conc K.q α β h1.le h2.le
  rw [← a, ← b] at this
  simp only [ev_pt] at this ⊢
  have p : 0 < u - r := by linarith
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this) p
  ring

/-- **Fact 0**: a member with a higher (or equally high) `q` lies strictly uphill of a point of the cell of another `q_j` at the same height -/
lemma At.up0 {m : P × Q × X} {z : ℝ × ℝ} (h : At K m z) {j : Q} {y : ℝ} (hj : j ≠ m.2.1) (c : Cell K j (y, z.2)) (s : (K.q m.2.1).1 ≤ (K.q j).1) : y < z.1 := by
  have a := h.2.1 j hj
  have b : ev (K.q j) (y, z.2) ≤ ev (K.q m.2.1) (y, z.2) := c.trans_le (fm_le _ _ _)
  simp only [ev] at a b
  by_contra hh; push Not at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr hh)]

lemma At.down0 {m : P × Q × X} {z : ℝ × ℝ} (h : At K m z) {j : Q} {y : ℝ} (hj : j ≠ m.2.1) (c : Cell K j (y, z.2)) (s : (K.q j).1 ≤ (K.q m.2.1).1) : z.1 < y := by
  have a := h.2.1 j hj
  have b : ev (K.q j) (y, z.2) ≤ ev (K.q m.2.1) (y, z.2) := c.trans_le (fm_le _ _ _)
  simp only [ev] at a b
  by_contra hh; push Not at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr hh)]

/-- **return rule**: between two members with a common hub no member has a `q` higher than both -/
theorem ret (S : Up K) {b z c : P × Q × X} {vb vz vc : ℝ × ℝ} (hb : At K b vb) (hz : At K z vz) (hc : At K c vc) (e : b.2.2 = c.2.2) (o1 : vb.2 < vz.2) (o2 : vz.2 < vc.2)
    (s1 : (K.q z.2.1).1 < (K.q b.2.1).1) (s2 : (K.q z.2.1).1 < (K.q c.2.1).1) (rb : ∃ y, Cell K b.2.1 (y, vc.2)) (rc : ∃ y, Cell K c.2.1 (y, vb.2)) : False := by
  have o := o1.trans o2
  obtain ⟨α, β, l1, l2, l3⟩ := line o vb.1 vc.1
  have key : (pt α β vz.2).1 < vz.1 := by
    have p : 0 < vc.2 - vb.2 := by linarith
    rcases le_total (K.q c.2.1).1 (K.q b.2.1).1 with s | s
    · obtain ⟨y, hy⟩ := rc
      have w : ∃ y', Cell K c.2.1 (y', vb.2) ∧ vb.1 ≤ y' := by
        by_cases h : c.2.1 = b.2.1
        · exact ⟨vb.1, by rw [h]; exact hb.cell, le_rfl⟩
        · exact ⟨y, hy, (hb.down0 h hy s).le⟩
      obtain ⟨y', c1, c2⟩ := w
      obtain ⟨α', β', k1, k2, k3⟩ := line o y' vc.1
      have := Cell.conv o1 o2 (by rw [k1]; exact c1) (by rw [k2]; exact hc.cell : Cell K c.2.1 (pt α' β' vc.2))
      have lt : (pt α' β' vz.2).1 < vz.1 := hz.up0 (fun h => by rw [h] at s2; exact lt_irrefl _ s2) this s2.le
      have a1 := l3 vz.2; have a2 := k3 vz.2
      have : (pt α β vz.2).1 * (vc.2 - vb.2) ≤ (pt α' β' vz.2).1 * (vc.2 - vb.2) := by rw [a1, a2]; nlinarith
      exact (le_of_mul_le_mul_right this p).trans_lt lt
    · obtain ⟨y, hy⟩ := rb
      have w : ∃ y', Cell K b.2.1 (y', vc.2) ∧ vc.1 ≤ y' := by
        by_cases h : b.2.1 = c.2.1
        · exact ⟨vc.1, by rw [h]; exact hc.cell, le_rfl⟩
        · exact ⟨y, hy, (hc.down0 h hy s).le⟩
      obtain ⟨y', c1, c2⟩ := w
      obtain ⟨α', β', k1, k2, k3⟩ := line o vb.1 y'
      have := Cell.conv o1 o2 (by rw [k1]; exact hb.cell) (by rw [k2]; exact c1 : Cell K b.2.1 (pt α' β' vc.2))
      have lt : (pt α' β' vz.2).1 < vz.1 := hz.up0 (fun h => by rw [h] at s1; exact lt_irrefl _ s1) this s1.le
      have a1 := l3 vz.2; have a2 := k3 vz.2
      have : (pt α β vz.2).1 * (vc.2 - vb.2) ≤ (pt α' β' vz.2).1 * (vc.2 - vb.2) := by rw [a1, a2]; nlinarith
      exact (le_of_mul_le_mul_right this p).trans_lt lt
  have cc := E_conc S z.1 b.2.2 α β o1.le o2.le
  rw [l1, l2] at cc
  have g1 : 0 ≤ E K z.1 b.2.2 (vb.1, vb.2) := hb.ge z.1
  have g2 : 0 ≤ E K z.1 b.2.2 (vc.1, vc.2) := by rw [e]; exact hc.ge z.1
  have g3 : E K z.1 b.2.2 (vz.1, vz.2) ≤ 0 := hz.le b.2.2
  have g4 : E K z.1 b.2.2 (pt α β vz.2) < E K z.1 b.2.2 (vz.1, vz.2) := E_strict S z.1 b.2.2 (s := vz.2) key
  have := mul_nonneg (sub_nonneg.mpr o2.le) g1
  have := mul_nonneg (sub_nonneg.mpr o1.le) g2
  have := mul_pos (sub_pos.mpr o) (sub_pos.mpr (g4.trans_le g3))
  linarith

/-- **three-level lemma** -/
theorem lev (S : Up K) {z1 u z2 : P × Q × X} {v1 vu v2 : ℝ × ℝ} (h1 : At K z1 v1) (hu : At K u vu) (h2 : At K z2 v2) (e : z1.1 = z2.1) (o1 : v1.2 < vu.2) (o2 : vu.2 < v2.2) {j : Q}
    (s1 : (K.q z1.2.1).1 < (K.q j).1) (s2 : (K.q z2.2.1).1 < (K.q j).1) (su : (K.q j).1 < (K.q u.2.1).1) (r1 : ∃ y, Cell K j (y, v1.2)) (r2 : ∃ y, Cell K j (y, v2.2)) : False := by
  obtain ⟨y1, c1⟩ := r1
  obtain ⟨y2, c2⟩ := r2
  have t1 : y1 < v1.1 := h1.up0 (fun h => by rw [h] at s1; exact lt_irrefl _ s1) c1 s1.le
  have t2 : y2 < v2.1 := h2.up0 (fun h => by rw [h] at s2; exact lt_irrefl _ s2) c2 s2.le
  obtain ⟨α, β, k1, k2, _⟩ := line (o1.trans o2) y1 y2
  have cu := Cell.conv o1 o2 (by rw [k1]; exact c1) (by rw [k2]; exact c2 : Cell K j (pt α β v2.2))
  have tu : vu.1 < (pt α β vu.2).1 := hu.down0 (fun h => by rw [h] at su; exact lt_irrefl _ su) cu su.le
  have n1 : E K z1.1 u.2.2 (y1, v1.2) < 0 := (E_strict S z1.1 u.2.2 (s := v1.2) t1).trans_le (h1.le u.2.2)
  have n2 : E K z1.1 u.2.2 (y2, v2.2) < 0 := (E_strict S z1.1 u.2.2 (s := v2.2) t2).trans_le (by rw [e]; exact h2.le u.2.2)
  -- the affine function `p + s q_j - w_y` on the segment
  have aff : ∀ {w}, Cell K j w → E K z1.1 u.2.2 w = ev (K.p z1.1) w + (K.t u.2.2 - K.a2 z1.1) * ev (K.q j) w - ev (K.w u.2.2) w := fun {w} c => by
    unfold E; rw [← c]
  rw [aff c1, ← k1] at n1
  rw [aff c2, ← k2] at n2
  have nu : ev (K.p z1.1) (pt α β vu.2) + (K.t u.2.2 - K.a2 z1.1) * ev (K.q j) (pt α β vu.2) - ev (K.w u.2.2) (pt α β vu.2) < 0 := by
    simp only [ev_pt] at n1 n2 ⊢
    have a := mul_neg_of_pos_of_neg (sub_pos.mpr o2) n1
    have b := mul_neg_of_pos_of_neg (sub_pos.mpr o1) n2
    have p : 0 < v2.2 - v1.2 := by linarith
    by_contra hh; push Not at hh
    have := mul_nonneg p.le hh
    linarith
  rw [← aff cu] at nu
  have g := hu.ge z1.1
  have : E K z1.1 u.2.2 (vu.1, vu.2) < E K z1.1 u.2.2 (pt α β vu.2) := E_strict S z1.1 u.2.2 (s := vu.2) tu
  have g' : 0 ≤ E K z1.1 u.2.2 (vu.1, vu.2) := g
  linarith
end Shapes.JThm
#print axioms Shapes.JThm.lev
#print axioms Shapes.JThm.ret
