import Grid.Core

/-!
# The points of a free grid: different rays, common heights of any three members, general position
-/
open Finset
open TwoPolygons hiding sg
namespace Shapes.Grid

lemma SameRay.symm {u v : V4} (h : SameRay u v) : SameRay v u := by
  obtain ⟨c, h1, rfl⟩ := h
  exact ⟨c⁻¹, inv_pos.mpr h1, by rw [smul_smul, inv_mul_cancel₀ h1.ne', one_smul]⟩

lemma SameRay.rfl' (u : V4) : SameRay u u := ⟨1, one_pos, (one_smul _ _).symm⟩

lemma real_ne {T : Tri} (h : RealTri T) {i j : Fin 3} (hn : i ≠ j) : ¬ SameRay (T i) (T j) := by
  rintro ⟨c, _, e⟩
  have li : LinearIndependent ℝ T := h
  have inj : Function.Injective ![i, j] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp at hxy ⊢
    · exact hn hxy
    · exact hn hxy.symm
  have k := li.comp _ inj
  have e' : T ∘ ![i, j] = ![T i, T j] := by funext x; fin_cases x <;> rfl
  rw [e'] at k
  have := LinearIndependent.pair_iff.mp k 1 (-c) (by rw [one_smul, neg_smul, ← e, add_neg_cancel])
  exact one_ne_zero this.1

variable {m : ℕ} {a : ℤ → V4} {b c : ℕ → V4}

lemma FreeGrid.real {M : ℕ} (F : FreeGrid M a b c) {j k : ℕ} (hj : j < M) (hk : k < M) : RealTri (member a b c (j, k)) :=
  F.1 (j, k) (by simp [hj, hk])

lemma FreeGrid.edge {M : ℕ} (F : FreeGrid M a b c) {j k j' k' : ℕ} (hj : j < M) (hk : k < M) (hj' : j' < M) (hk' : k' < M) (hn : (j, k) ≠ (j', k'))
    (i i' : Fin 3) (hi : i ≠ i') (l l' : Fin 3) (h1 : SameRay (member a b c (j, k) i) (member a b c (j', k') l))
    (h2 : SameRay (member a b c (j, k) i') (member a b c (j', k') l')) : False :=
  (F.2.1 (j, k) (by simp [hj, hk]) (j', k') (by simp [hj', hk']) hn).1 ⟨i, i', hi, ⟨l, h1⟩, l', h2⟩

/-- one numbering for all points: `a_i` for `-m ≤ i < m`, then `b`, then `c` of the rows and columns `m, ..., 2m-1` -/
def pts (m : ℕ) (a : ℤ → V4) (b c : ℕ → V4) (i : ℕ) : V4 :=
  if i < 2 * m then a ((i : ℤ) - m) else if i < 3 * m then b (i - m) else c (i - 2 * m)

/-- the member of row `m + r`, column `m + s` -/
def mem (m r s : ℕ) : List ℕ := [r + m - s, 2 * m + r, 3 * m + s]

lemma pA {i : ℕ} (h : i < 2 * m) : pts m a b c i = a ((i : ℤ) - m) := by simp [pts, h]
lemma pB {i : ℕ} (h1 : 2 * m ≤ i) (h2 : i < 3 * m) : pts m a b c i = b (i - m) := by simp [pts, not_lt.mpr h1, h2]
lemma pC {i : ℕ} (h1 : 3 * m ≤ i) : pts m a b c i = c (i - 2 * m) := by
  simp [pts, not_lt.mpr h1]
  intro h; omega

lemma mem_pts {r s : ℕ} (hr : r < m) (hs : s < m) :
    (![pts m a b c (r + m - s), pts m a b c (2 * m + r), pts m a b c (3 * m + s)] : Tri) = member a b c (m + r, m + s) := by
  rw [pA (by omega), pB (by omega) (by omega), pC (by omega)]
  unfold member
  have e1 : ((r + m - s : ℕ) : ℤ) - m = ((m + r : ℕ) : ℤ) - ((m + s : ℕ) : ℤ) := by omega
  have e2 : 2 * m + r - m = m + r := by omega
  have e3 : 3 * m + s - 2 * m = m + s := by omega
  rw [e1, e2, e3]

/-- P926, section 2 (a): the points are different rays -/
lemma ray_ne (F : FreeGrid (3 * m) a b c) {p q : ℕ} (hp : p < 4 * m) (hq : q < 4 * m) (hpq : p < q) : ¬ SameRay (pts m a b c p) (pts m a b c q) := by
  intro h
  by_cases p1 : p < 2 * m
  · rw [pA p1] at h
    by_cases q1 : q < 2 * m
    · -- a, a
      rw [pA q1] at h
      refine F.edge (j := m) (k := 2 * m - p) (j' := m) (k' := 2 * m - q) (by omega) (by omega) (by omega) (by omega) (by simp; omega) 0 1 (by decide) 0 1 ?_ (SameRay.rfl' _)
      have e1 : ((m : ℕ) : ℤ) - ((2 * m - p : ℕ) : ℤ) = (p : ℤ) - m := by omega
      have e2 : ((m : ℕ) : ℤ) - ((2 * m - q : ℕ) : ℤ) = (q : ℤ) - m := by omega
      show SameRay (a _) (a _)
      dsimp only; rw [e1, e2]; exact h
    · by_cases q2 : q < 3 * m
      · -- a, b
        rw [pB (by omega) q2] at h
        have e1 : ((p : ℕ) : ℤ) - ((m : ℕ) : ℤ) = (p : ℤ) - m := rfl
        by_cases hh : p = q - m
        · refine real_ne (F.real (j := p) (k := m) (by omega) (by omega)) (i := 0) (j := 1) (by decide) ?_
          show SameRay (a _) (b _)
          dsimp only; rw [← hh] at h; exact h
        · exact F.edge (j := p) (k := m) (j' := q - m) (k' := m) (by omega) (by omega) (by omega) (by omega) (by simp; omega) 0 2 (by decide) 1 2 h (SameRay.rfl' _)
      · -- a, c
        rw [pC (by omega)] at h
        have e1 : ((m : ℕ) : ℤ) - ((2 * m - p : ℕ) : ℤ) = (p : ℤ) - m := by omega
        have h' : SameRay (a (((m : ℕ) : ℤ) - ((2 * m - p : ℕ) : ℤ))) (c (q - 2 * m)) := by rw [e1]; exact h
        by_cases hh : 2 * m - p = q - 2 * m
        · refine real_ne (F.real (j := m) (k := 2 * m - p) (by omega) (by omega)) (i := 0) (j := 2) (by decide) ?_
          show SameRay (a _) (c _)
          dsimp only; rw [← hh] at h'; exact h'
        · exact F.edge (j := m) (k := 2 * m - p) (j' := m) (k' := q - 2 * m) (by omega) (by omega) (by omega) (by omega) (by simp; omega) 0 1 (by decide) 2 1 h' (SameRay.rfl' _)
  · by_cases p2 : p < 3 * m
    · rw [pB (by omega) p2] at h
      by_cases q2 : q < 3 * m
      · -- b, b
        rw [pB (by omega) q2] at h
        refine F.edge (j := p - m) (k := p - m) (j' := q - m) (k' := q - m) (by omega) (by omega) (by omega) (by omega) (by simp; omega) 0 1 (by decide) 0 1 ?_ h
        show SameRay (a _) (a _)
        dsimp only; rw [sub_self, sub_self]; exact SameRay.rfl' _
      · -- b, c
        rw [pC (by omega)] at h
        exact real_ne (F.real (j := p - m) (k := q - 2 * m) (by omega) (by omega)) (i := 1) (j := 2) (by decide) h
    · -- c, c
      rw [pC (by omega), pC (by omega)] at h
      refine F.edge (j := p - 2 * m) (k := p - 2 * m) (j' := q - 2 * m) (k' := q - 2 * m) (by omega) (by omega) (by omega) (by omega) (by simp; omega) 0 2 (by decide) 0 2 ?_ h
      show SameRay (a _) (a _)
      dsimp only; rw [sub_self, sub_self]; exact SameRay.rfl' _

lemma ray_inj (F : FreeGrid (3 * m) a b c) {p q : ℕ} (hp : p < 4 * m) (hq : q < 4 * m) (h : SameRay (pts m a b c p) (pts m a b c q)) : p = q := by
  rcases lt_trichotomy p q with k | k | k
  · exact absurd h (ray_ne F hp hq k)
  · exact k
  · exact absurd h.symm (ray_ne F hq hp k)

/-- three different members have common heights -/
lemma heights3 (F : FreeGrid (3 * m) a b c) {v : Fin 3 → Fin m × Fin m} (hv : Function.Injective v) :
    ∃ h, Heights (pts m a b c) [mem m (v 0).1 (v 0).2, mem m (v 1).1 (v 1).2, mem m (v 2).1 (v 2).2] h := by
  let t : Fin 3 → Fin 3 → ℕ := fun i => ![(v i).1 + m - (v i).2, 2 * m + (v i).1, 3 * m + (v i).2]
  have lt : ∀ i k, t i k < 4 * m := fun i k => by
    have h1 := (v i).1.2
    have h2 := (v i).2.2
    fin_cases k <;> simp [t] <;> omega
  have of : ∀ i, List.ofFn (t i) = mem m (v i).1 (v i).2 := fun i => by simp [t, mem]
  have T : ∀ i, (fun k => pts m a b c (t i k)) = member a b c (m + (v i).1, m + (v i).2) := fun i => by
    rw [← mem_pts (v i).1.2 (v i).2.2]
    funext k; fin_cases k <;> rfl
  have := circle_lemma (P := pts m a b c) (t := t) (fun i x y hxy => ?_) (fun i j k k' h => ray_inj F (lt i k) (lt j k') h) ?_
  · simpa only [of] using this
  · have h1 := (v i).1.2
    have h2 := (v i).2.2
    fin_cases x <;> fin_cases y <;> simp [t] at hxy ⊢ <;> omega
  · rw [T, T, T]
    have ne : ∀ i j, i ≠ j → (m + ((v i).1 : ℕ), m + ((v i).2 : ℕ)) ≠ (m + ((v j).1 : ℕ), m + ((v j).2 : ℕ)) := fun i j hij e => by
      simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at e
      exact hij (hv (Prod.ext (Fin.ext e.1) (Fin.ext e.2)))
    have gr : ∀ i, (m + ((v i).1 : ℕ), m + ((v i).2 : ℕ)) ∈ range (3 * m) ×ˢ range (3 * m) := fun i => by
      have h1 := (v i).1.2
      have h2 := (v i).2.2
      simp only [mem_product, mem_range]; omega
    exact F.2.2 _ (gr 0) _ (gr 1) _ (gr 2) (ne 0 1 (by decide)) (ne 1 2 (by decide)) (ne 0 2 (by decide))

/-- any three members (also equal ones) are among three different ones -/
lemma three {α : Type*} [Fintype α] (h : 3 ≤ Fintype.card α) (x y z : α) : ∃ v : Fin 3 → α, Function.Injective v ∧ ∀ w ∈ [x, y, z], w = v 0 ∨ w = v 1 ∨ w = v 2 := by
  classical
  obtain ⟨T, hT, h3⟩ := Finset.exists_superset_card_eq (s := {x, y, z}) (n := 3) Finset.card_le_three h
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.mp h3
  refine ⟨![p, q, r], ?_, fun w hw => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first | exact pq hij | exact pr hij | exact qr hij | exact pq hij.symm | exact pr hij.symm | exact qr hij.symm
  · have := hT (by simpa using hw)
    simpa using this

theorem general (F : FreeGrid (3 * m) a b c) (hm : 2 ≤ m) : ∃ Q : ℕ → V4, Gen4 Q (4 * m) ∧
    ∀ x y z : Fin m × Fin m, ∃ h, Heights Q [mem m x.1 x.2, mem m y.1 y.2, mem m z.1 z.2] h ∧ Gen5 Q h (4 * m) := by
  have H : ∀ v : (Fin m × Fin m) × (Fin m × Fin m) × (Fin m × Fin m), ∃ h, Heights (pts m a b c) [mem m v.1.1 v.1.2, mem m v.2.1.1 v.2.1.2, mem m v.2.2.1 v.2.2.2] h := by
    intro v
    obtain ⟨u, u1, u2⟩ := three (α := Fin m × Fin m) (by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith) v.1 v.2.1 v.2.2
    obtain ⟨h, hh⟩ := heights3 F u1
    refine ⟨h, hh.sub fun t ht => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht u2 ⊢
    have key : ∀ w : Fin m × Fin m, (w = u 0 ∨ w = u 1 ∨ w = u 2) → t = mem m w.1 w.2 →
        t = mem m (u 0).1 (u 0).2 ∨ t = mem m (u 1).1 (u 1).2 ∨ t = mem m (u 2).1 (u 2).2 := by
      rintro w (rfl | rfl | rfl) e
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr e)]
    rcases ht with e | e | e
    exacts [key _ (u2 _ (Or.inl rfl)) e, key _ (u2 _ (Or.inr (Or.inl rfl))) e, key _ (u2 _ (Or.inr (Or.inr rfl))) e]
  have R : ∀ v : (Fin m × Fin m) × (Fin m × Fin m) × (Fin m × Fin m), ∀ t ∈ [mem m v.1.1 v.1.2, mem m v.2.1.1 v.2.1.2, mem m v.2.2.1 v.2.2.2], ∃ a' b' c', t = [a', b', c'] ∧
      LinearIndependent ℝ ![pts m a b c a', pts m a b c b', pts m a b c c'] := by
    intro v t ht
    have key : ∀ w : Fin m × Fin m, t = mem m w.1 w.2 → ∃ a' b' c', t = [a', b', c'] ∧ LinearIndependent ℝ ![pts m a b c a', pts m a b c b', pts m a b c c'] :=
      fun w e => ⟨_, _, _, e, by
        have h1 := w.1.2
        have h2 := w.2.2
        have := F.real (j := m + w.1) (k := m + w.2) (by omega) (by omega)
        rw [← mem_pts h1 h2] at this
        exact this⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with e | e | e
    exacts [key _ e, key _ e, key _ e]
  obtain ⟨Q, G4, hQ⟩ := move (pts m a b c) (4 * m) (fun v : (Fin m × Fin m) × (Fin m × Fin m) × (Fin m × Fin m) => [mem m v.1.1 v.1.2, mem m v.2.1.1 v.2.1.2, mem m v.2.2.1 v.2.2.2]) H R
  exact ⟨Q, G4, fun x y z => hQ (x, y, z)⟩

end Shapes.Grid
#print axioms Shapes.Grid.general
