import TwoPolygons.ZClosed
/-! # The two-polygon bound in general position -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace TwoPolygons
open Finset

/-- any four vectors of the family are independent -/
def Uni {ι : Type} (v : ι → V4) : Prop :=
  ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → D (v i) (v j) (v k) (v l) ≠ 0

lemma Uni.comp {ι κ : Type} {v : ι → V4} (h : Uni v) (f : κ → ι) (hf : Function.Injective f) : Uni (v ∘ f) := by
  intro i j k l h1 h2 h3 h4 h5 h6
  exact h _ _ _ _ (hf.ne h1) (hf.ne h2) (hf.ne h3) (hf.ne h4) (hf.ne h5) (hf.ne h6)

lemma D_sm {a b c d : V4} (h : D a b c d ≠ 0) (r s t u : Bool) : D (sm r a) (sm s b) (sm t c) (sm u d) ≠ 0 := by
  cases r <;> cases s <;> cases t <;> cases u <;>
  simpa only [sm, ite_true, ite_false, Bool.false_eq_true, D_neg1, D_neg2, D_neg3, D_neg4, neg_neg, ne_eq, neg_eq_zero] using h

lemma Gen6.sms {a b c d e f : V4} (h : Gen6 a b c d e f) (s1 s2 s3 s4 s5 s6 : Bool) :
    Gen6 (sm s1 a) (sm s2 b) (sm s3 c) (sm s4 d) (sm s5 e) (sm s6 f) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨D_sm h0 _ _ _ _, D_sm h1 _ _ _ _, D_sm h2 _ _ _ _, D_sm h3 _ _ _ _, D_sm h4 _ _ _ _, D_sm h5 _ _ _ _,
    D_sm h6 _ _ _ _, D_sm h7 _ _ _ _, D_sm h8 _ _ _ _, D_sm h9 _ _ _ _, D_sm h10 _ _ _ _, D_sm h11 _ _ _ _,
    D_sm h12 _ _ _ _, D_sm h13 _ _ _ _, D_sm h14 _ _ _ _⟩

lemma Uni.gen6 {ι : Type} {v : ι → V4} (h : Uni v) {a b c d e f : ι} (n : [a, b, c, d, e, f].Nodup) :
    Gen6 (v a) (v b) (v c) (v d) (v e) (v f) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at n
  obtain ⟨⟨ab, ac, ad, ae, af⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩, ⟨de, df⟩, ef⟩ := n
  exact ⟨h _ _ _ _ ab ac ad bc bd cd, h _ _ _ _ ab ac ae bc be ce, h _ _ _ _ ab ac af bc bf cf,
    h _ _ _ _ ab ad ae bd be de, h _ _ _ _ ab ad af bd bf df, h _ _ _ _ ab ae af be bf ef,
    h _ _ _ _ ac ad ae cd ce de, h _ _ _ _ ac ad af cd cf df, h _ _ _ _ ac ae af ce cf ef, h _ _ _ _ ad ae af de df ef,
    h _ _ _ _ bc bd be cd ce de, h _ _ _ _ bc bd bf cd cf df, h _ _ _ _ bc be bf ce cf ef, h _ _ _ _ bd be bf de df ef,
    h _ _ _ _ cd ce cf de df ef⟩

lemma cast_ne {N : ℕ} (k : ℕ) (h0 : 0 < k) (h : k < N) : (k : ZMod N) ≠ 0 := by
  intro H
  rw [ZMod.natCast_eq_zero_iff] at H
  exact absurd (Nat.le_of_dvd h0 H) (by omega)

variable {L L' : ℕ} [NeZero L] [NeZero L']

/-- the family consisting of the vertices of both polygons and two cone points -/
def fam (a : ZMod L → V4) (b : ZMod L' → V4) (z z' : V4) : ZMod L ⊕ ZMod L' ⊕ Bool → V4 :=
  Sum.elim a (Sum.elim b fun s => if s then z' else z)

/-- general position of two polygons and two cone points -/
structure GP2 (a : ZMod L → V4) (b : ZMod L' → V4) (z z' : V4) : Prop where
  hL : 5 ≤ L
  hL' : 5 ≤ L'
  uni : Uni (fam a b z z')

lemma GP2.symm {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') : GP2 b a z' z := by
  refine ⟨h.hL', h.hL, ?_⟩
  let f : ZMod L' ⊕ ZMod L ⊕ Bool → ZMod L ⊕ ZMod L' ⊕ Bool :=
    Sum.elim (fun j => Sum.inr (Sum.inl j)) (Sum.elim (fun i => Sum.inl i) fun s => Sum.inr (Sum.inr (!s)))
  have hf : Function.Injective f := by
    rintro (x | x | x) (y | y | y) hxy <;> simp [f] at hxy <;> simp [hxy]
  have := h.uni.comp f hf
  convert this using 1
  funext x
  rcases x with x | x | x
  · rfl
  · rfl
  · cases x <;> simp [f, fam]

lemma step_ne {N : ℕ} (hN : 5 ≤ N) (j : ZMod N) : j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 := by
  have h1 := cast_ne (N := N) 1 (by norm_num) (by omega)
  have h2 := cast_ne (N := N) 2 (by norm_num) (by omega)
  push_cast at h1 h2
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h1 ?_⟩ <;> linear_combination -h

lemma step_ne' {N : ℕ} (hN : 5 ≤ N) (j k : ZMod N) (hk : k = 1 ∨ k = 2) : j ≠ j + k := by
  rcases hk with rfl | rfl
  · exact (step_ne hN j).1
  · exact (step_ne hN j).2.1

section gens
variable {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z')
include h

/-- all the general-position statements that are needed -/
lemma GP2.six (i : ZMod L) (j : ZMod L') : Gen6 (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1)) (a (i + 2)) := by
  obtain ⟨p1, p2, p3⟩ := step_ne h.hL i
  obtain ⟨q1, q2, q3⟩ := step_ne h.hL' j
  exact h.uni.gen6 (a := .inr (.inl j)) (b := .inr (.inl (j + 1))) (c := .inr (.inl (j + 2))) (d := .inl i) (e := .inl (i + 1)) (f := .inl (i + 2))
    (by simp [p1, p2, p3, q1, q2, q3])

lemma GP2.tet (i : ZMod L) (j : ZMod L') {k : ZMod L} (hk : k = 1 ∨ k = 2) :
    Gen6 z (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + k)) := by
  have p := step_ne' h.hL i k hk
  obtain ⟨q1, q2, q3⟩ := step_ne h.hL' j
  exact h.uni.gen6 (a := .inr (.inr false)) (b := .inr (.inl j)) (c := .inr (.inl (j + 1))) (d := .inr (.inl (j + 2))) (e := .inl i) (f := .inl (i + k))
    (by simp [p, q1, q2, q3])

lemma GP2.apex (i : ZMod L) (j : ZMod L') {k : ZMod L} (hk : k = 1 ∨ k = 2) {m : ZMod L'} (hm : m = 1 ∨ m = 2) :
    Gen6 z z' (b j) (b (j + m)) (a i) (a (i + k)) := by
  have p := step_ne' h.hL i k hk
  have q := step_ne' h.hL' j m hm
  exact h.uni.gen6 (a := .inr (.inr false)) (b := .inr (.inr true)) (c := .inr (.inl j)) (d := .inr (.inl (j + m))) (e := .inl i) (f := .inl (i + k))
    (by simp [p, q])

lemma GP2.sy (i : ZMod L) (j : ZMod L') {k : ZMod L} (hk : k = 1 ∨ k = 2) {m : ZMod L'} (hm : m = 1 ∨ m = 2) :
    Gen6 z (b j) (b (j + m)) z' (a i) (a (i + k)) := by
  have p := step_ne' h.hL i k hk
  have q := step_ne' h.hL' j m hm
  exact h.uni.gen6 (a := .inr (.inr false)) (b := .inr (.inl j)) (c := .inr (.inl (j + m))) (d := .inr (.inr true)) (e := .inl i) (f := .inl (i + k))
    (by simp [p, q])
end gens

/-- shift of a cyclic sum -/
lemma sum_shift {N : ℕ} [NeZero N] (F : ZMod N → ℤ) (k : ZMod N) : ∑ i, F (i + k) = ∑ i, F i :=
  Equiv.sum_comp (Equiv.addRight k) F

lemma closed_shift {N : ℕ} [NeZero N] (a : ZMod N → V4) (k : ZMod N) : Closed a (fun i => a (i + k)) :=
  fun F => sum_shift (fun i => F (a i)) k

/-- number of crossings of the `k`-step polygon of `a` with the cone from `z` over the `m`-step polygon of `b` -/
noncomputable def NN (a : ZMod L → V4) (k : ZMod L) (b : ZMod L' → V4) (m : ZMod L') (z : V4) : ℤ :=
  ∑ j, ∑ i, g z (b j) (b (j + m)) (a i) (a (i + k))

lemma NN_G (a : ZMod L → V4) (k : ZMod L) (b : ZMod L' → V4) (m : ZMod L') (z : V4) :
    NN a k b m z = ∑ j, G a (fun i => a (i + k)) z (b j) (b (j + m)) := rfl

/-- symmetry of the linking number, once for each choice of the antipode -/
lemma NN_symm {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') {k : ZMod L} (hk : k = 1 ∨ k = 2)
    {m : ZMod L'} (hm : m = 1 ∨ m = 2) (s : Bool) :
    NN a k (fun j => sm s (b j)) m (sm s z) = NN (fun j => sm s (b j)) m a k z' := by
  have key : ∀ i j, g (sm s z) (sm s (b j)) (sm s (b (j + m))) (a i) (a (i + k))
      - g (sm s z) (sm s (b j)) (sm s (b (j + m))) z' (a (i + k)) + g (sm s z) (sm s (b j)) (sm s (b (j + m))) z' (a i)
      = g z' (a i) (a (i + k)) (sm s (b j)) (sm s (b (j + m)))
      - g z' (a i) (a (i + k)) (sm s z) (sm s (b (j + m))) + g z' (a i) (a (i + k)) (sm s z) (sm s (b j)) :=
    fun i j => symm_pair (by simpa [sm] using (h.sy i j hk hm).sms s s s false false false)
  have e1 : ∑ j, ∑ i, (g (sm s z) (sm s (b j)) (sm s (b (j + m))) (a i) (a (i + k))
      - g (sm s z) (sm s (b j)) (sm s (b (j + m))) z' (a (i + k)) + g (sm s z) (sm s (b j)) (sm s (b (j + m))) z' (a i))
      = NN a k (fun j => sm s (b j)) m (sm s z) := by
    unfold NN
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_shift (fun i => g (sm s z) (sm s (b j)) (sm s (b (j + m))) z' (a i)) k]
    ring
  have e2 : ∑ j, ∑ i, (g z' (a i) (a (i + k)) (sm s (b j)) (sm s (b (j + m)))
      - g z' (a i) (a (i + k)) (sm s z) (sm s (b (j + m))) + g z' (a i) (a (i + k)) (sm s z) (sm s (b j)))
      = NN (fun j => sm s (b j)) m a k z' := by
    unfold NN
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_shift (fun j => g z' (a i) (a (i + k)) (sm s z) (sm s (b j))) m]
    ring
  rw [← e1, ← e2]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => key i j

/-- `N⁺`, `N⁻` : crossings with the cone over `b`, and with the antipodal cone over `-b` -/
noncomputable def Np (a : ZMod L → V4) (k : ZMod L) (b : ZMod L' → V4) (m : ZMod L') (z : V4) : ℤ := NN a k b m z
noncomputable def Nm (a : ZMod L → V4) (k : ZMod L) (b : ZMod L' → V4) (m : ZMod L') (z : V4) : ℤ :=
  NN a k (fun j => - b j) m (-z)

lemma Np_symm {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') {k : ZMod L} (hk : k = 1 ∨ k = 2)
    {m : ZMod L'} (hm : m = 1 ∨ m = 2) : Np a k b m z = Np b m a k z' := by
  have := NN_symm h hk hm false
  simpa [sm, Np] using this

lemma Nm_symm {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') {k : ZMod L} (hk : k = 1 ∨ k = 2)
    {m : ZMod L'} (hm : m = 1 ∨ m = 2) : Nm a k b m z = Nm b m a k z' := by
  have := NN_symm h hk hm true
  simp only [sm, ite_true] at this
  unfold Nm
  rw [this]
  unfold NN
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← g_neg_all]; simp only [neg_neg]

/-- the cone point does not matter -/
lemma apex_change {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} {k : ZMod L} {m : ZMod L'}
    (h : ∀ i j, Gen6 z z' (b j) (b (j + m)) (a i) (a (i + k))) :
    NN a k b m z' = NN a k b m z := by
  rw [NN_G, NN_G]
  have e : ∀ j, G a (fun i => a (i + k)) z' (b j) (b (j + m)) = G a (fun i => a (i + k)) z (b j) (b (j + m))
      - G a (fun i => a (i + k)) z z' (b (j + m)) + G a (fun i => a (i + k)) z z' (b j) :=
    fun j => G_cocycle (closed_shift a k) fun i => h i j
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_shift (fun j => G a (fun i => a (i + k)) z z' (b j)) m]
  ring

lemma apex_neg {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') {k : ZMod L} (hk : k = 1 ∨ k = 2)
    {m : ZMod L'} (hm : m = 1 ∨ m = 2) : NN a k (fun j => - b j) m z = Nm a k b m z := by
  have h1 := apex_change (a := a) (b := fun j => - b j) (z := z) (z' := z') (k := k) (m := m)
    fun i j => by simpa [sm] using (h.apex i j hk hm).sms false false true true false false
  have h2 := apex_change (a := a) (b := fun j => - b j) (z := -z) (z' := z') (k := k) (m := m)
    fun i j => by simpa [sm] using (h.apex i j hk hm).sms true false true true false false
  unfold Nm; rw [← h1, h2]

/-- corner triangles -/
lemma sum_corner {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') {k : ZMod L} (hk : k = 1 ∨ k = 2) :
    ∑ j, Gt a (fun i => a (i + k)) (b j) (b (j + 1)) (b (j + 2)) =
      2 * (Np a k b 1 z + Nm a k b 1 z) - (Np a k b 2 z + Nm a k b 2 z) := by
  have e : ∀ m : ZMod L', Np a k b m z + Nm a k b m z = ∑ j, Gt a (fun i => a (i + k)) z (b j) (b (j + m)) := by
    intro m; unfold Np Nm; rw [NN_G, NN_G, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Gt_eq _ _ _ _ _).symm
  rw [e, e]
  have c : ∀ j, Gt a (fun i => a (i + k)) (b j) (b (j + 1)) (b (j + 2)) =
      Gt a (fun i => a (i + k)) z (b (j + 1)) (b (j + 1 + 1)) - Gt a (fun i => a (i + k)) z (b j) (b (j + 2))
      + Gt a (fun i => a (i + k)) z (b j) (b (j + 1)) := by
    intro j
    rw [show j + 1 + 1 = j + 2 by ring]
    exact Gt_cocycle (closed_shift a k) fun i => h.tet i j hk
  rw [Finset.sum_congr rfl fun j _ => c j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_shift (fun j => Gt a (fun i => a (i + k)) z (b j) (b (j + 1))) 1]
  ring

/-- lunes -/
lemma sum_lune {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') :
    ∑ j, ∑ i, lune (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1)) = 2 * (Nm a 1 b 1 z - Np a 1 b 1 z) := by
  rw [← apex_neg h (Or.inl rfl) (Or.inl rfl)]
  unfold Np
  rw [NN_G, NN_G]
  let Φ : V4 → V4 → ℤ := fun x y => G a (fun i => a (i + 1)) z x y
  have co : ∀ (s1 s2 s3 : Bool) j, G a (fun i => a (i + 1)) (sm s1 (b j)) (sm s2 (b (j + 1))) (sm s3 (b (j + 2)))
      = Φ (sm s2 (b (j + 1))) (sm s3 (b (j + 2))) - Φ (sm s1 (b j)) (sm s3 (b (j + 2))) + Φ (sm s1 (b j)) (sm s2 (b (j + 1))) := by
    intro s1 s2 s3 j
    exact G_cocycle (closed_shift a 1) fun i => by
      simpa [sm] using (h.tet i j (k := 1) (Or.inl rfl)).sms false s1 s2 s3 false false
  have e : ∀ j, ∑ i, lune (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1)) =
      (Φ (-b j) (-b (j + 1)) - Φ (b j) (b (j + 1))) + (Φ (-b (j + 1)) (-b (j + 1 + 1)) - Φ (b (j + 1)) (b (j + 1 + 1)))
      + (Φ (b j) (-b (j + 1)) - Φ (-b j) (b (j + 1))) - (Φ (b (j + 1)) (-b (j + 1 + 1)) - Φ (-b (j + 1)) (b (j + 1 + 1))) := by
    intro j
    rw [show j + 1 + 1 = j + 2 by ring]
    have c1 := co false false true j
    have c2 := co false true true j
    have c3 := co true true false j
    have c4 := co true false false j
    simp only [sm, ite_true, ite_false, Bool.false_eq_true] at c1 c2 c3 c4
    unfold G at c1 c2 c3 c4
    unfold lune
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith
  rw [Finset.sum_congr rfl fun j _ => e j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_shift (fun j => Φ (-b j) (-b (j + 1))) 1, sum_shift (fun j => Φ (b j) (b (j + 1))) 1,
    sum_shift (fun j => Φ (b j) (-b (j + 1))) 1, sum_shift (fun j => Φ (-b j) (b (j + 1))) 1]
  simp only [Φ]; ring

/-- total of the weights `z2` -/
noncomputable def ZZ (a : ZMod L → V4) (b : ZMod L' → V4) : ℤ :=
  ∑ j, ∑ i, z2 (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 2))

/-- sum of the local functions of Proposition 3 -/
lemma sum_FF {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') :
    ∑ j, ∑ i, FF (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1)) (a (i + 2)) =
      16 * Nm a 1 b 1 z - 4 * (Np a 1 b 2 z + Nm a 1 b 2 z) + 4 * (Np a 2 b 1 z + Nm a 2 b 1 z)
      - 2 * (Np a 2 b 2 z + Nm a 2 b 2 z) + ZZ a b := by
  have c1 := sum_corner h (k := 1) (Or.inl rfl)
  have c2 := sum_corner h (k := 2) (Or.inr rfl)
  have l := sum_lune h
  have e : ∀ j, ∑ i, FF (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1)) (a (i + 2)) =
      4 * ∑ i, lune (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1)) + 4 * Gt a (fun i => a (i + 1)) (b j) (b (j + 1)) (b (j + 2))
      + 2 * Gt a (fun i => a (i + 2)) (b j) (b (j + 1)) (b (j + 2)) + ∑ i, z2 (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 2)) := by
    intro j
    unfold FF Gt
    have s1 := sum_shift (fun i => t1 (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1))) 1
    have s2 := sum_shift (fun i => ph (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1))) 1
    simp only [show ∀ i : ZMod L, i + 1 + 1 = i + 2 from fun i => by ring] at s1 s2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2, ← Finset.mul_sum]
    unfold t1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [c1, c2, l]
  unfold ZZ; ring

lemma sum_zmod_range {N : ℕ} [NeZero N] (F : ZMod N → ℤ) : ∑ j, F j = ∑ i ∈ range N, F (i : ZMod N) := by
  refine Finset.sum_nbij' (fun j : ZMod N => j.val) (fun i : ℕ => (i : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (ZMod.val_lt j)
  · intro i _; exact Finset.mem_univ _
  · intro j _; exact ZMod.natCast_zmod_val j
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro j _; simp

lemma dep1 (a b c : V4) : D a b c a = 0 := by simp only [D_eq]; ring
lemma dep3 (a b c : V4) : D a b c c = 0 := by simp only [D_eq]; ring

/-- one run of the skip polygon -/
lemma Z_run {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') (M : ℕ) (s : ZMod L')
    (hM : 2 * ((M + 3 : ℕ) : ZMod L') = 0) (inj : ∀ i < M + 3, ∀ i' < M + 3, i ≠ i' → (2 * (i : ZMod L')) ≠ 2 * (i' : ZMod L')) :
    2 * ∑ i ∈ range (M + 3), Gt a (fun i => a (i + 2)) z (b (2 * (i : ZMod L') + s)) (b (2 * (i : ZMod L') + s + 2)) ≤
      ∑ i ∈ range (M + 3), ∑ k, z2 (b (2 * (i : ZMod L') + s)) (b (2 * (i : ZMod L') + s + 1)) (b (2 * (i : ZMod L') + s + 2)) (a k) (a (k + 2)) := by
  let y : ℕ → V4 := fun i => b (2 * (i : ZMod L') + s)
  let c : ℕ → V4 := fun i => b (2 * (i : ZMod L') + s + 1)
  have ys : ∀ i : ℕ, y (i + 1) = b (2 * (i : ZMod L') + s + 2) := by
    intro i; simp only [y]; congr 1; push_cast; ring
  have hy : y (M + 3) = y 0 := by
    simp only [y]; rw [hM]; simp
  have two : (2 : ZMod L) ≠ 0 := by
    have := cast_ne (N := L) 2 (by norm_num) (by have := h.hL; omega); exact_mod_cast this
  have T := Z_closed (M := M) (y := y) (c := c) hy (z := z) (w := a) (σ := Equiv.addRight (2 : ZMod L))
    (fun i => by simpa using two)
    (fun i _ j => by rw [ys]; exact (h.tet j _ (Or.inr rfl)).f124)
    (fun i _ j => by rw [ys]; exact (h.tet j _ (k := 2) (Or.inr rfl)).h10)
    (fun i hi i' hi' ne => by
      rw [ys, ys]
      set J : ZMod L' := 2 * (i : ZMod L') + s with hJ
      set J' : ZMod L' := 2 * (i' : ZMod L') + s with hJ'
      have nJ : J ≠ J' := fun e => inj i hi i' hi' ne (by rw [hJ, hJ'] at e; exact add_right_cancel e)
      have n1 := cast_ne (N := L') 1 (by norm_num) (by have := h.hL'; omega)
      have n2 := cast_ne (N := L') 2 (by norm_num) (by have := h.hL'; omega)
      have n3 := cast_ne (N := L') 3 (by norm_num) (by have := h.hL'; omega)
      have n4 := cast_ne (N := L') 4 (by norm_num) (by have := h.hL'; omega)
      push_cast at n1 n2 n3 n4
      obtain ⟨q1, q2, q3⟩ := step_ne h.hL' J'
      have ind : ∀ x : ZMod L', x ≠ J' → x ≠ J' + 1 → x ≠ J' + 2 → D (b J') (b (J' + 1)) (b (J' + 2)) (b x) ≠ 0 := by
        intro x h1 h2 h3
        exact h.uni (.inr (.inl J')) (.inr (.inl (J' + 1))) (.inr (.inl (J' + 2))) (.inr (.inl x))
          (by simpa using q1) (by simpa using q2) (by simpa using h1.symm) (by simpa using q3) (by simpa using h2.symm) (by simpa using h3.symm)
      by_cases c1 : J = J' + 1
      · refine ⟨b (J + 2), dep3 _ _ _, ind _ ?_ ?_ ?_⟩ <;> rw [c1] <;> intro e
        · exact n3 (by linear_combination e)
        · exact n2 (by linear_combination e)
        · exact n1 (by linear_combination e)
      · by_cases c2 : J = J' + 2
        · refine ⟨b (J + 2), dep3 _ _ _, ind _ ?_ ?_ ?_⟩ <;> rw [c2] <;> intro e
          · exact n4 (by linear_combination e)
          · exact n3 (by linear_combination e)
          · exact n2 (by linear_combination e)
        · exact ⟨b J, dep1 _ _ _, ind _ nJ c1 c2⟩)
  simp only [ys] at T
  exact T

lemma sum_even_odd (F : ℕ → ℤ) (n : ℕ) : ∑ i ∈ range (2 * n), F i = ∑ i ∈ range n, F (2 * i) + ∑ i ∈ range n, F (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Theorem Z for the skip polygons -/
theorem Z_skip {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') :
    2 * (Np a 2 b 2 z + Nm a 2 b 2 z) ≤ ZZ a b := by
  let F : ZMod L' → ℤ := fun j => Gt a (fun i => a (i + 2)) z (b j) (b (j + 2))
  let Z : ZMod L' → ℤ := fun j => ∑ k, z2 (b j) (b (j + 1)) (b (j + 2)) (a k) (a (k + 2))
  have e : Np a 2 b 2 z + Nm a 2 b 2 z = ∑ j, F j := by
    unfold Np Nm; rw [NN_G, NN_G, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Gt_eq _ _ _ _ _).symm
  rw [e]
  change 2 * ∑ j, F j ≤ ∑ j, Z j
  have hL' := h.hL'
  have cz : ((L' : ℕ) : ZMod L') = 0 := ZMod.natCast_self L'
  rcases Nat.even_or_odd' L' with ⟨r, hr | hr⟩
  · -- even length: two runs
    obtain ⟨M, hM⟩ : ∃ M, r = M + 3 := ⟨r - 3, by omega⟩
    have hz : 2 * ((M + 3 : ℕ) : ZMod L') = 0 := by
      have : ((2 * (M + 3) : ℕ) : ZMod L') = 0 := by rw [← hM, ← hr]; exact cz
      push_cast at this ⊢; exact this
    have inj : ∀ i < M + 3, ∀ i' < M + 3, i ≠ i' → (2 * (i : ZMod L')) ≠ 2 * (i' : ZMod L') := by
      intro i hi i' hi' ne e
      have e' : ((2 * i : ℕ) : ZMod L') = ((2 * i' : ℕ) : ZMod L') := by push_cast; exact e
      have := congrArg ZMod.val e'
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
      omega
    have R0 := Z_run h M 0 hz inj
    have R1 := Z_run h M 1 hz inj
    have sF : ∀ H : ZMod L' → ℤ, ∑ j, H j = ∑ i ∈ range (M + 3), H (2 * (i : ZMod L') + 0) + ∑ i ∈ range (M + 3), H (2 * (i : ZMod L') + 1) := by
      intro H
      rw [sum_zmod_range, show range L' = range (2 * (M + 3)) by rw [hr, hM], sum_even_odd (fun i => H (i : ZMod L'))]
      push_cast; simp only [add_zero]
    rw [sF F, sF Z]
    simp only [F, Z]
    linarith
  · -- odd length: one run
    obtain ⟨M, hM⟩ : ∃ M, L' = M + 3 := ⟨L' - 3, by omega⟩
    have inv2 : ((r : ZMod L') + 1) * 2 = 1 := by
      have : ((2 * r + 1 : ℕ) : ZMod L') = 0 := by rw [← hr]; exact cz
      push_cast at this; linear_combination this
    have inj2 : Function.Injective fun x : ZMod L' => 2 * x := by
      intro x y e
      have e : 2 * x = 2 * y := e
      calc x = ((r : ZMod L') + 1) * (2 * x) := by rw [← mul_assoc, inv2, one_mul]
        _ = ((r : ZMod L') + 1) * (2 * y) := by rw [e]
        _ = y := by rw [← mul_assoc, inv2, one_mul]
    have hz : 2 * ((M + 3 : ℕ) : ZMod L') = 0 := by rw [← hM, cz, mul_zero]
    have inj : ∀ i < M + 3, ∀ i' < M + 3, i ≠ i' → (2 * (i : ZMod L')) ≠ 2 * (i' : ZMod L') := by
      intro i hi i' hi' ne e
      have := congrArg ZMod.val (inj2 e)
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
      exact ne this
    have R0 := Z_run h M 0 hz inj
    have sF : ∀ H : ZMod L' → ℤ, ∑ j, H j = ∑ i ∈ range (M + 3), H (2 * (i : ZMod L') + 0) := by
      intro H
      have bij : Function.Bijective fun x : ZMod L' => 2 * x := Finite.injective_iff_bijective.mp inj2
      rw [← bij.sum_comp H, sum_zmod_range, show range L' = range (M + 3) by rw [← hM]]
      simp only [add_zero]
    rw [sF F, sF Z]
    simp only [F, Z]
    linarith

/-- **Theorem 1 in general position**: `4 * lk ≤ L * L'` -/
theorem main_generic {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') :
    4 * Nm a 1 b 1 z ≤ L * L' := by
  have h' := h.symm
  have F1 := sum_FF h
  have F2 := sum_FF h'
  have Z1 := Z_skip h
  have Z2 := Z_skip h'
  have o : (1 : ZMod L) = 1 ∨ (1 : ZMod L) = 2 := Or.inl rfl
  have o2 : (2 : ZMod L) = 1 ∨ (2 : ZMod L) = 2 := Or.inr rfl
  have p : (1 : ZMod L') = 1 ∨ (1 : ZMod L') = 2 := Or.inl rfl
  have p2 : (2 : ZMod L') = 1 ∨ (2 : ZMod L') = 2 := Or.inr rfl
  rw [← Np_symm h o p2, ← Np_symm h o2 p, ← Np_symm h o2 p2, ← Nm_symm h o p, ← Nm_symm h o p2, ← Nm_symm h o2 p, ← Nm_symm h o2 p2] at F2
  rw [← Np_symm h o2 p2, ← Nm_symm h o2 p2] at Z2
  have P : ∑ j, ∑ i, (FF (b j) (b (j + 1)) (b (j + 2)) (a i) (a (i + 1)) (a (i + 2)) + FF (a i) (a (i + 1)) (a (i + 2)) (b j) (b (j + 1)) (b (j + 2)))
      ≤ ∑ _j : ZMod L', ∑ _i : ZMod L, (8 : ℤ) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => two_triple (h.six i j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at P
  rw [Finset.sum_comm (f := fun j i => FF (a i) (a (i + 1)) (a (i + 2)) (b j) (b (j + 1)) (b (j + 2)))] at P
  rw [F1, F2] at P
  have : (L' : ℤ) * (L * 8) = 8 * (L * L') := by ring
  rw [this] at P
  linarith

end TwoPolygons
