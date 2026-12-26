import Curve.Statement

/-!
# A map with `n` cells (smallest of `n` affine functions) has at most `3n` walls
Direct proof: every wall is charged to the lowest or highest point of a cell.
-/
open Finset
namespace Shapes.Curve

variable {P : Type}

/-- `i` and `j` meet along a wall: at some point both are smallest and all others are larger; `i` has the smaller first coefficient -/
def Wall (p : P → Aff) (w : P × P) : Prop := (p w.1).1 < (p w.2).1 ∧ ∃ v, ev (p w.1) v = ev (p w.2) v ∧ ∀ k, k ≠ w.1 → k ≠ w.2 → ev (p w.1) v < ev (p k) v

/-- `v` lies in the closed cell of `k` -/
def Cell (p : P → Aff) (k : P) (v : ℝ × ℝ) : Prop := ∀ i, ev (p k) v ≤ ev (p i) v

/-- three functions meeting at `z`, `m` in the middle: the cell of `m` lies on one side of the height of `z`; `σ` = the bend -/
lemma mid {l m h : Aff} (h1 : l.1 < m.1) (h2 : m.1 < h.1) {z v : ℝ × ℝ} (e1 : ev m z = ev l z) (e2 : ev m z = ev h z)
    (c1 : ev m v ≤ ev l v) (c2 : ev m v ≤ ev h v) :
    ((h.1 - l.1) * m.2.1 - (h.1 - m.1) * l.2.1 - (m.1 - l.1) * h.2.1) * (v.2 - z.2) ≤ 0 ∧ (v.2 = z.2 → v = z) := by
  unfold ev at *
  have a : 0 < h.1 - m.1 := by linarith
  have b : 0 < m.1 - l.1 := by linarith
  have k1 := mul_le_mul_of_nonneg_left c1 a.le
  have k2 := mul_le_mul_of_nonneg_left c2 b.le
  constructor
  · nlinarith
  · intro hv
    rw [hv] at c1 c2
    have d1 : (m.1 - l.1) * (v.1 - z.1) ≤ 0 := by linarith
    have d2 : (h.1 - m.1) * (v.1 - z.1) ≥ 0 := by linarith
    have : v.1 = z.1 := by
      apply le_antisymm
      · by_contra hh; push Not at hh; nlinarith
      · by_contra hh; push Not at hh; nlinarith
    exact Prod.ext this hv

section
variable [Fintype P] {p : P → Aff}

/-- no four of the functions meet in a point -/
def NoFour (p : P → Aff) : Prop := ∀ (i j k l : P) (v : ℝ × ℝ), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
  ¬ (ev (p i) v = ev (p j) v ∧ ev (p i) v = ev (p k) v ∧ ev (p i) v = ev (p l) v)

/-- a corner: exactly `i, j, k` meet at `z`, all others are larger -/
def Vert (p : P → Aff) (i j k : P) (z : ℝ × ℝ) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ev (p i) z = ev (p j) z ∧ ev (p i) z = ev (p k) z ∧
  ∀ l, l ≠ i → l ≠ j → l ≠ k → ev (p i) z < ev (p l) z

/-- going down along a wall: it ends at a corner, or it goes on for ever -/
lemma wall_down (h4 : NoFour p) {i j : P} (hw : Wall p (i, j)) :
    (∃ k z, Vert p i j k z ∧ 0 < ((p k).1 - (p i).1) * ((p i).2.1 - (p j).2.1) + ((p k).2.1 - (p i).2.1) * ((p j).1 - (p i).1)) ∨
    ∃ s0, ∀ s ≤ s0, ∃ v : ℝ × ℝ, v.2 = s ∧ ev (p i) v = ev (p j) v ∧ ∀ k, k ≠ i → k ≠ j → ev (p i) v < ev (p k) v := by
  classical
  obtain ⟨ha, v, e, st⟩ := hw
  dsimp only at ha e st
  have hij : i ≠ j := fun h => by rw [h] at ha; exact lt_irrefl _ ha
  -- points of the wall line
  let β := ((p i).2.1 - (p j).2.1) / ((p j).1 - (p i).1)
  have hd : (p j).1 - (p i).1 ≠ 0 := by linarith
  have hd' : 0 < (p j).1 - (p i).1 := by linarith
  have hβ : β * ((p j).1 - (p i).1) = (p i).2.1 - (p j).2.1 := div_mul_cancel₀ _ hd
  let w : ℝ → ℝ × ℝ := fun r => (v.1 + r * β, v.2 + r)
  let m : P → ℝ := fun k => ((p k).1 - (p i).1) * β + ((p k).2.1 - (p i).2.1)
  have ek : ∀ k r, ev (p k) (w r) - ev (p i) (w r) = (ev (p k) v - ev (p i) v) + m k * r := fun k r => by simp only [ev, w, m]; ring
  have mj : m j = 0 := by simp only [m]; linarith
  have ej : ∀ r, ev (p i) (w r) = ev (p j) (w r) := fun r => by have := ek j r; rw [mj] at this; linarith
  have sm : ∀ k, m k * ((p j).1 - (p i).1) = ((p k).1 - (p i).1) * ((p i).2.1 - (p j).2.1) + ((p k).2.1 - (p i).2.1) * ((p j).1 - (p i).1) := fun k => by
    simp only [m]; rw [← hβ]; ring
  let S := univ.filter fun k => 0 < m k
  have nS : ∀ k ∈ S, k ≠ i ∧ k ≠ j := fun k hk => by
    have hk := (mem_filter.mp hk).2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hk; simp [m] at hk
    · rw [h, mj] at hk; exact lt_irrefl _ hk
  by_cases hS : S.Nonempty
  · left
    -- the last function that becomes smaller
    obtain ⟨k, hk, hmax⟩ := S.exists_max_image (fun k => - (ev (p k) v - ev (p i) v) / m k) hS
    have mk := (mem_filter.mp hk).2
    obtain ⟨ki, kj⟩ := nS k hk
    set r := - (ev (p k) v - ev (p i) v) / m k with hr
    have rk : m k * r = - (ev (p k) v - ev (p i) v) := by rw [hr]; field_simp
    have r0 : r < 0 := by
      have := st k ki kj
      rw [hr]; exact div_neg_of_neg_of_pos (by linarith) mk
    have k0 : ev (p k) (w r) = ev (p i) (w r) := by have := ek k r; rw [rk] at this; linarith
    have ge : ∀ l, l ≠ i → l ≠ j → ev (p i) (w r) ≤ ev (p l) (w r) := fun l li lj => by
      have h0 := st l li lj
      have := ek l r
      by_cases hl : 0 < m l
      · have h1 := hmax l (mem_filter.mpr ⟨mem_univ _, hl⟩)
        rw [div_le_iff₀ hl] at h1
        nlinarith
      · push Not at hl
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hl r0.le]
    refine ⟨k, w r, ⟨hij, ki.symm, kj.symm, ej r, k0.symm, fun l li lj lk => lt_of_le_of_ne (ge l li lj) fun h => ?_⟩, by rw [← sm]; exact mul_pos mk hd'⟩
    exact h4 i j k l (w r) hij ki.symm li.symm kj.symm lj.symm lk.symm ⟨ej r, k0.symm, h⟩
  · right
    rw [not_nonempty_iff_eq_empty] at hS
    refine ⟨v.2, fun s hs => ⟨w (s - v.2), by simp [w], ej _, fun k ki kj => ?_⟩⟩
    have : ¬ 0 < m k := fun h => by have : k ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩; rw [hS] at this; exact notMem_empty _ this
    push Not at this
    have h0 := st k ki kj
    have := ek k (s - v.2)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ‹m k ≤ 0› (sub_nonpos.mpr hs)]

lemma Vert.cell {i j k : P} {z : ℝ × ℝ} (h : Vert p i j k z) : Cell p i z ∧ Cell p j z ∧ Cell p k z := by
  obtain ⟨_, _, _, e1, e2, st⟩ := h
  have : ∀ l, ev (p i) z ≤ ev (p l) z := fun l => by
    by_cases li : l = i
    · rw [li]
    by_cases lj : l = j
    · rw [lj, e1]
    by_cases lk : l = k
    · rw [lk, e2]
    exact (st l li lj lk).le
  exact ⟨this, fun l => e1 ▸ this l, fun l => e2 ▸ this l⟩

/-- what a wall is charged to: a cell and one of three tags -/
def Ch (p : P → Aff) (w : P × P) (c : P × Fin 3) : Prop :=
  (c.2 = 0 ∧ ∃ z, Vert p w.1 w.2 c.1 z ∧ (p w.1).1 < (p c.1).1 ∧ (p c.1).1 < (p w.2).1 ∧ ∀ v, Cell p c.1 v → v.2 ≤ z.2 ∧ (v.2 = z.2 → v = z)) ∨
  (c.2 = 1 ∧ c.1 = w.1 ∧ ((∃ k z, Vert p w.1 w.2 k z ∧ (p k).1 < (p w.1).1 ∧ ∀ v, Cell p w.1 v → z.2 ≤ v.2 ∧ (v.2 = z.2 → v = z)) ∨
    ∃ s0, ∀ s ≤ s0, ∃ v : ℝ × ℝ, v.2 = s ∧ ev (p w.1) v = ev (p w.2) v ∧ ∀ k, k ≠ w.1 → k ≠ w.2 → ev (p w.1) v < ev (p k) v)) ∨
  (c.2 = 2 ∧ c.1 = w.2 ∧ ∃ k z, Vert p w.1 w.2 k z ∧ (p w.2).1 < (p k).1 ∧ ∀ v, Cell p w.2 v → z.2 ≤ v.2 ∧ (v.2 = z.2 → v = z))

lemma charge (h4 : NoFour p) (inj : Function.Injective fun i => (p i).1) {w : P × P} (hw : Wall p w) : ∃ c, Ch p w c := by
  obtain ⟨i, j⟩ := w
  have ha : (p i).1 < (p j).1 := hw.1
  rcases wall_down h4 hw with ⟨k, z, V, σ⟩ | h
  · have V' := V
    obtain ⟨hij, hik, hjk, e1, e2, _⟩ := V'
    have n1 : (p k).1 ≠ (p i).1 := fun h => hik (inj h).symm
    have n2 : (p k).1 ≠ (p j).1 := fun h => hjk (inj h).symm
    rcases lt_or_gt_of_ne n1 with l1 | l1
    · refine ⟨(i, 1), Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨k, z, V, l1, fun v hv => ?_⟩⟩)⟩
      obtain ⟨g1, g2⟩ := mid l1 ha e2 e1 (hv k) (hv j)
      refine ⟨?_, g2⟩
      by_contra hh; push Not at hh
      nlinarith
    · rcases lt_or_gt_of_ne n2 with l2 | l2
      · refine ⟨(k, 0), Or.inl ⟨rfl, z, V, l1, l2, fun v hv => ?_⟩⟩
        obtain ⟨g1, g2⟩ := mid l1 l2 e2.symm (e2.symm.trans e1) (hv i) (hv j)
        refine ⟨?_, g2⟩
        by_contra hh; push Not at hh
        nlinarith
      · refine ⟨(j, 2), Or.inr (Or.inr ⟨rfl, rfl, k, z, V, l2, fun v hv => ?_⟩)⟩
        obtain ⟨g1, g2⟩ := mid ha l2 e1.symm (e1.symm.trans e2) (hv i) (hv k)
        refine ⟨?_, g2⟩
        by_contra hh; push Not at hh
        nlinarith
  · exact ⟨(i, 1), Or.inr (Or.inl ⟨rfl, rfl, Or.inr h⟩)⟩

lemma charge_inj {w w' : P × P} {c : P × Fin 3} (hw : Wall p w) (hw' : Wall p w') (h : Ch p w c) (h' : Ch p w' c) : w = w' := by
  obtain ⟨i, j⟩ := w
  obtain ⟨i', j'⟩ := w'
  obtain ⟨k, tag⟩ := c
  have ha : (p i).1 < (p j).1 := hw.1
  have ha' : (p i').1 < (p j').1 := hw'.1
  -- two corners at the same point have the same three functions
  have same : ∀ {i j k i' j' k' : P} {z : ℝ × ℝ}, Vert p i j k z → Vert p i' j' k' z → ∀ l, l = i' ∨ l = j' ∨ l = k' → l = i ∨ l = j ∨ l = k := by
    intro i j k i' j' k' z V V' l hl
    by_contra hn
    push Not at hn
    have h1 := V.2.2.2.2.2 l hn.1 hn.2.1 hn.2.2
    have h2 : ev (p l) z = ev (p i') z := by rcases hl with rfl | rfl | rfl; exacts [rfl, V'.2.2.2.1.symm, V'.2.2.2.2.1.symm]
    have := V'.cell.1 i
    linarith
  rcases h with ⟨t, z, V, a1, a2, C⟩ | ⟨t, rfl, h⟩ | ⟨t, rfl, k1, z, V, a1, C⟩
  · rcases h' with ⟨_, z', V', b1, b2, C'⟩ | ⟨t', _⟩ | ⟨t', _⟩
    · have g1 := C z' V'.cell.2.2
      have g2 := C' z V.cell.2.2
      have e := g1.2 (le_antisymm g1.1 g2.1)
      subst e
      have s1 := same V V' i' (Or.inl rfl)
      have s2 := same V V' j' (Or.inr (Or.inl rfl))
      dsimp only at *
      have : i' = i := by rcases s1 with h | h | h; exacts [h, by rw [h] at b1; linarith, by rw [h] at b1; linarith]
      have : j' = j := by rcases s2 with h | h | h; exacts [by rw [h] at b2; linarith, h, by rw [h] at b2; linarith]
      subst_vars; rfl
    · rw [t] at t'; exact absurd t' (by decide)
    · rw [t] at t'; exact absurd t' (by decide)
  · rcases h' with ⟨t', _⟩ | ⟨_, e, h'⟩ | ⟨t', _⟩
    · rw [t] at t'; exact absurd t' (by decide)
    · dsimp only at e
      subst e
      refine Prod.ext rfl ?_
      show j = j'
      rcases h with ⟨k1, z, V, a1, C⟩ | ⟨s0, h⟩ <;> rcases h' with ⟨k2, z', V', b1, C'⟩ | ⟨s1, h'⟩ <;> dsimp only at *
      · have g1 := C z' V'.cell.1
        have g2 := C' z V.cell.1
        have e := g1.2 (le_antisymm g2.1 g1.1)
        subst e
        rcases same V' V j (Or.inr (Or.inl rfl)) with h | h | h
        exacts [by rw [h] at ha; linarith, h, by rw [h] at ha; linarith]
      · exfalso
        obtain ⟨v, v1, v2, v3⟩ := h' (min s1 (z.2 - 1)) (min_le_left _ _)
        have : Cell p k v := fun l => by
          by_cases li : l = k
          · rw [li]
          by_cases lj : l = j'
          · rw [lj, v2]
          exact (v3 l li lj).le
        have := (C v this).1
        have := min_le_right s1 (z.2 - 1)
        linarith
      · exfalso
        obtain ⟨v, v1, v2, v3⟩ := h (min s0 (z'.2 - 1)) (min_le_left _ _)
        have : Cell p k v := fun l => by
          by_cases li : l = k
          · rw [li]
          by_cases lj : l = j
          · rw [lj, v2]
          exact (v3 l li lj).le
        have := (C' v this).1
        have := min_le_right s0 (z'.2 - 1)
        linarith
      · by_contra hne
        obtain ⟨v, v1, v2, v3⟩ := h (min s0 s1) (min_le_left _ _)
        obtain ⟨u, u1, u2, u3⟩ := h' (min s0 s1) (min_le_right _ _)
        have ji : j ≠ k := fun h => by rw [h] at ha; exact lt_irrefl _ ha
        have ji' : j' ≠ k := fun h => by rw [h] at ha'; exact lt_irrefl _ ha'
        have q1 := v3 j' ji' (Ne.symm hne)
        have q2 := u3 j ji hne
        have hs : v.2 = u.2 := v1.trans u1.symm
        unfold ev at *
        rw [hs] at v2 q1
        have r1 : ((p j).1 - (p k).1) * (u.1 - v.1) > 0 := by nlinarith
        have r2 : ((p j').1 - (p k).1) * (v.1 - u.1) > 0 := by nlinarith
        have := (pos_iff_pos_of_mul_pos r1).mp (by linarith)
        have := (pos_iff_pos_of_mul_pos r2).mp (by linarith)
        linarith
    · rw [t] at t'; exact absurd t' (by decide)
  · rcases h' with ⟨t', _⟩ | ⟨t', _⟩ | ⟨_, e, k2, z', V', b1, C'⟩
    · rw [t] at t'; exact absurd t' (by decide)
    · rw [t] at t'; exact absurd t' (by decide)
    · dsimp only at *
      subst e
      have g1 := C z' V'.cell.2.1
      have g2 := C' z V.cell.2.1
      have e := g1.2 (le_antisymm g2.1 g1.1)
      subst e
      refine Prod.ext ?_ rfl
      rcases same V' V i (Or.inl rfl) with h | h | h
      exacts [h, by rw [h] at ha; linarith, by rw [h] at ha; linarith]

/-- **at most `3n` walls** -/
theorem card_walls (h4 : NoFour p) (inj : Function.Injective fun i => (p i).1) (F : Finset (P × P)) (hF : ∀ w ∈ F, Wall p w) :
    F.card ≤ 3 * Fintype.card P := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨w0, _⟩
  · simp
  haveI : Nonempty (P × Fin 3) := ⟨(w0.1, 0)⟩
  choose! c hc using fun w (hw : w ∈ F) => charge h4 inj (hF w hw)
  have := card_le_card_of_injOn (s := F) (t := (univ : Finset (P × Fin 3))) c (fun _ _ => mem_coe.mpr (mem_univ _)) fun w hw w' hw' e =>
    charge_inj (hF w hw) (hF w' hw') (hc w hw) (by rw [e]; exact hc w' hw')
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at this
  omega

end
end Shapes.Curve
#print axioms Shapes.Curve.card_walls
