import TwoPolygons.Main
/-!
# Final statements

* `linking_bound`: two closed polygons with `L, L' ≥ 3` edges.
* `degree_bound`: vertex maps on the boundary of the cyclic polytope `C(V,4)`.

No general position is assumed beyond what is needed for the counts to make sense.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace TwoPolygons
open Finset Topology Filter

/-- `z` is a positive combination of `a, b, c, d` -/
def Covers (a b c d z : V4) : Prop :=
  ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ z = α • a + β • b + γ • c + δ • d

open Classical in
/-- signed indicator of the open cone over `a, b, c, d`: the sign of the determinant if `z` lies in it, else 0 -/
noncomputable def cov (a b c d z : V4) : ℤ := if Covers a b c d z then (SignType.sign (D a b c d) : ℤ) else 0

lemma cramer (a b c d z : V4) : D a b c d • z = D z b c d • a + D a z c d • b + D a b z d • c + D a b c z • d := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D_eq]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

lemma covers_iff {a b c d z : V4} (h : D a b c d ≠ 0) : Covers a b c d z ↔
    0 < D z b c d / D a b c d ∧ 0 < D a z c d / D a b c d ∧ 0 < D a b z d / D a b c d ∧ 0 < D a b c z / D a b c d := by
  constructor
  · rintro ⟨α, β, γ, δ, h1, h2, h3, h4, rfl⟩
    have e1 : D (α • a + β • b + γ • c + δ • d) b c d = α * D a b c d := by
      simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : D a (α • a + β • b + γ • c + δ • d) c d = β * D a b c d := by
      simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e3 : D a b (α • a + β • b + γ • c + δ • d) d = γ * D a b c d := by
      simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e4 : D a b c (α • a + β • b + γ • c + δ • d) = δ * D a b c d := by
      simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e2, e3, e4, mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h]
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨_, _, _, _, h1, h2, h3, h4, ?_⟩
    have k := congrArg (fun x => (D a b c d)⁻¹ • x) (cramer a b c d z)
    simp only [smul_smul, inv_mul_cancel₀ h, one_smul, smul_add] at k
    simpa only [div_eq_inv_mul] using k

lemma div_pos_iff_sign {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : 0 < x / y ↔ decide (x < 0) = decide (y < 0) := by
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
  · simp [h, k, div_pos_of_neg_of_neg h k]
  · simp [h, not_lt.mpr k.le, (div_neg_of_neg_of_pos h k).le]
  · simp [k, not_lt.mpr h.le, (div_neg_of_pos_of_neg h k).le]
  · simp [not_lt.mpr h.le, not_lt.mpr k.le, div_pos h k]

/-- the five determinants that decide whether `z` lies in the cone -/
structure Reg (a b c d z : V4) : Prop where
  h0 : D a b c d ≠ 0
  h1 : D z b c d ≠ 0
  h2 : D a z c d ≠ 0
  h3 : D a b z d ≠ 0
  h4 : D a b c z ≠ 0

def covB (x0 x1 x2 x3 x4 : Bool) : ℤ := if x1 = x0 ∧ x2 = x0 ∧ x3 = x0 ∧ x4 = x0 then (if x0 then -1 else 1) else 0

lemma cov_eq {a b c d z : V4} (r : Reg a b c d z) :
    cov a b c d z = covB (nb a b c d) (nb z b c d) (nb a z c d) (nb a b z d) (nb a b c z) := by
  unfold cov covB nb
  have s : (SignType.sign (D a b c d) : ℤ) = if decide (D a b c d < 0) = true then -1 else 1 := by
    rcases lt_or_gt_of_ne r.h0 with h | h
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  rw [s]
  simp only [covers_iff r.h0, div_pos_iff_sign r.h1 r.h0, div_pos_iff_sign r.h2 r.h0, div_pos_iff_sign r.h3 r.h0, div_pos_iff_sign r.h4 r.h0]

/-- covering `z` by the cone over two edges = crossing of one edge with the triangle over the antipode of the other -/
lemma cov_eq_g {p q c d z : V4} (r : Reg p q c d z) : cov p q c d z = g z (-c) (-d) p q := by
  rw [cov_eq r]
  obtain ⟨h0, h1, h2, h3, h4⟩ := r
  have e1 : D z q c d = D z c d q := by simp only [D_eq]; ring
  have e2 : D p z c d = - D z c d p := by simp only [D_eq]; ring
  have e3 : D p q z d = D z d p q := by simp only [D_eq]; ring
  have e4 : D p q c z = - D z c p q := by simp only [D_eq]; ring
  have e0 : D p q c d = D c d p q := by simp only [D_eq]; ring
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  have h2 := neg_ne_zero.mp h2
  have h4 := neg_ne_zero.mp h4
  unfold g nb
  simp only [D_neg1, D_neg2, D_neg3, neg_neg]
  rw [e0, e1, e2, e3, e4, neg_flip h2, neg_flip h4, neg_flip h3]
  generalize decide (D c d p q < 0) = x0; generalize decide (D z c d q < 0) = x1; generalize decide (D z c d p < 0) = x2
  generalize decide (D z d p q < 0) = x3; generalize decide (D z c p q < 0) = x4
  revert x0 x1 x2 x3 x4; decide

/-! ## Choosing general position -/

section params
variable {L L' : ℕ} [NeZero L] [NeZero L']
abbrev Par2 (L L' : ℕ) := (ZMod L → V4) × (ZMod L' → V4) × V4 × V4

lemma bn1 (i : ZMod L) : An (fun θ : Par2 L L' => θ.1 i) := An.lin (by fun_prop) fun _ _ _ => rfl
lemma bn2 (i : ZMod L') : An (fun θ : Par2 L L' => θ.2.1 i) := An.lin (by fun_prop) fun _ _ _ => rfl
lemma bn3 : An (fun θ : Par2 L L' => θ.2.2.1) := An.lin (by fun_prop) fun _ _ _ => rfl
lemma bn4 : An (fun θ : Par2 L L' => θ.2.2.2) := An.lin (by fun_prop) fun _ _ _ => rfl

lemma an_fam (x : ZMod L ⊕ ZMod L' ⊕ Bool) : An (fun θ : Par2 L L' => fam θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 x) := by
  rcases x with x | x | x
  · exact bn1 x
  · exact bn2 x
  · cases x
    · exact bn3
    · exact bn4

lemma OD_uni : OD {θ : Par2 L L' | Uni (fam θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)} := by
  classical
  have key : ∀ i j k l : ZMod L ⊕ ZMod L' ⊕ Bool, OD {θ : Par2 L L' | i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      D (fam θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 i) (fam θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 j) (fam θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 k) (fam θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 l) ≠ 0} := by
    intro i j k l
    by_cases hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
      let f : ZMod L ⊕ ZMod L' ⊕ Bool → V4 := fun x => if x = i then e0 else if x = j then e1 else if x = k then e2 else e3
      have hf : fam (fun x => f (.inl x)) (fun x => f (.inr (.inl x))) (f (.inr (.inr false))) (f (.inr (.inr true))) = f := by
        funext x; rcases x with x | x | x
        · rfl
        · rfl
        · cases x <;> rfl
      refine (OD_D (an_fam i) (an_fam j) (an_fam k) (an_fam l)
        ⟨(fun x => f (.inl x), fun x => f (.inr (.inl x)), f (.inr (.inr false)), f (.inr (.inr true))), ?_⟩).congr fun θ => ?_
      · simp only [hf]
        simp only [f, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, ite_true, ite_false]
        simp [D_eq, e0, e1, e2, e3]
      · simp only [Set.mem_ofPred_eq]
        exact ⟨fun H => H h1 h2 h3 h4 h5 h6, fun H _ _ _ _ _ _ => H⟩
    · refine OD.univ.congr fun θ => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h1 h2 h3 h4 h5 h6
      exact absurd ⟨h1, h2, h3, h4, h5, h6⟩ hd
  have := OD.all fun i => OD.all fun j => OD.all fun k => OD.all fun l => key i j k l
  exact this

/-- every property that holds near given data holds for some data in general position -/
lemma exists_generic (hL : 5 ≤ L) (hL' : 5 ≤ L') (θ₀ : Par2 L L') {P : Par2 L L' → Prop} (hP : ∀ᶠ θ in 𝓝 θ₀, P θ) :
    ∃ θ, P θ ∧ GP2 θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 := by
  obtain ⟨θ, h1, h2⟩ := ((mem_closure_iff_frequently.mp ((OD_uni (L := L) (L' := L')).2 θ₀)).and_eventually hP).exists
  exact ⟨θ, h2, hL, hL', h1⟩

/-! ## Reflection -/
def refl (v : V4) : V4 := ![-(v 0), v 1, v 2, v 3]
lemma D_refl (a b c d : V4) : D (refl a) (refl b) (refl c) (refl d) = - D a b c d := by
  simp only [D_eq, refl, Matrix.cons_val]; ring
lemma refl_neg (v : V4) : refl (-v) = - refl v := by
  funext i; fin_cases i <;> simp [refl]
lemma g_refl {a b c p q : V4} (h : Gen5 a b c p q) : g (refl a) (refl b) (refl c) (refl p) (refl q) = - g a b c p q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold g nb
  simp only [D_refl]
  rw [neg_flip h1, neg_flip h2, neg_flip h3, neg_flip h4, neg_flip h5]
  generalize decide (D a b c p < 0) = x1; generalize decide (D a b c q < 0) = x2; generalize decide (D b c p q < 0) = x3
  generalize decide (D a c p q < 0) = x4; generalize decide (D a b p q < 0) = x5
  revert x1 x2 x3 x4 x5; decide

lemma GP2.refl {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') :
    GP2 (fun i => refl (a i)) (fun j => refl (b j)) (refl z) (refl z') := by
  refine ⟨h.hL, h.hL', ?_⟩
  have e : fam (fun i => TwoPolygons.refl (a i)) (fun j => TwoPolygons.refl (b j)) (TwoPolygons.refl z) (TwoPolygons.refl z') = fun x => TwoPolygons.refl (fam a b z z' x) := by
    funext x; rcases x with x | x | x
    · rfl
    · rfl
    · cases x <;> rfl
  rw [e]
  intro i j k l h1 h2 h3 h4 h5 h6
  rw [D_refl]; exact neg_ne_zero.mpr (h.uni i j k l h1 h2 h3 h4 h5 h6)

/-- two-sided bound in general position, with cone point `z` and the antipode of the second polygon -/
lemma generic_abs {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') :
    4 * |NN a 1 (fun j => - b j) 1 z| ≤ L * L' := by
  have o : (1 : ZMod L) = 1 ∨ (1 : ZMod L) = 2 := Or.inl rfl
  have p : (1 : ZMod L') = 1 ∨ (1 : ZMod L') = 2 := Or.inl rfl
  have B1 := main_generic h
  have B2 := main_generic h.refl
  rw [← apex_neg h o p] at B1
  rw [← apex_neg h.refl o p] at B2
  have e : NN (fun i => TwoPolygons.refl (a i)) 1 (fun j => - TwoPolygons.refl (b j)) 1 (TwoPolygons.refl z) = - NN a 1 (fun j => - b j) 1 z := by
    unfold NN
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change g (TwoPolygons.refl z) (- TwoPolygons.refl (b j)) (- TwoPolygons.refl (b (j + 1))) (TwoPolygons.refl (a i)) (TwoPolygons.refl (a (i + 1)))
      = - g z (-b j) (-b (j + 1)) (a i) (a (i + 1))
    rw [← refl_neg, ← refl_neg]
    have G : Gen6 z (b j) (b (j + 1)) z' (a i) (a (i + 1)) := h.sy i j o p
    have G' : Gen6 z (-b j) (-b (j + 1)) z' (a i) (a (i + 1)) := by simpa [sm] using G.sms false true true false false false
    exact g_refl G'.f123
  rw [e] at B2
  rcases abs_cases (NN a 1 (fun j => - b j) 1 z) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> linarith

/-- in general position the covering count is the crossing count -/
lemma cov_sum_generic {a : ZMod L → V4} {b : ZMod L' → V4} {z z' : V4} (h : GP2 a b z z') :
    ∑ i, ∑ j, cov (a i) (a (i + 1)) (b j) (b (j + 1)) z = NN a 1 (fun j => - b j) 1 z := by
  unfold NN
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => cov_eq_g ?_
  have G : Gen6 z (b j) (b (j + 1)) z' (a i) (a (i + 1)) := h.sy i j (Or.inl rfl) (Or.inl rfl)
  have q0 := G.h12
  have q1 := G.h2
  have q2 := G.h1
  have q3 := G.h8
  have q4 := G.h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show D (a i) (a (i + 1)) (b j) (b (j + 1)) = D (b j) (b (j + 1)) (a i) (a (i + 1)) by simp only [D_eq]; ring]; exact q0
  · rw [show D z (a (i + 1)) (b j) (b (j + 1)) = D z (b j) (b (j + 1)) (a (i + 1)) by simp only [D_eq]; ring]; exact q1
  · rw [show D (a i) z (b j) (b (j + 1)) = - D z (b j) (b (j + 1)) (a i) by simp only [D_eq]; ring]; exact neg_ne_zero.mpr q2
  · rw [show D (a i) (a (i + 1)) z (b (j + 1)) = D z (b (j + 1)) (a i) (a (i + 1)) by simp only [D_eq]; ring]; exact q3
  · rw [show D (a i) (a (i + 1)) (b j) z = - D z (b j) (a i) (a (i + 1)) by simp only [D_eq]; ring]; exact neg_ne_zero.mpr q4

/-- if the covering numbers do not change near the given data, the bound follows -/
lemma bound_of_stable (hL : 5 ≤ L) (hL' : 5 ≤ L') (a : ZMod L → V4) (b : ZMod L' → V4) (z : V4)
    (st : ∀ᶠ θ : Par2 L L' in 𝓝 (a, b, z, z), ∀ i j, cov (θ.1 i) (θ.1 (i + 1)) (θ.2.1 j) (θ.2.1 (j + 1)) θ.2.2.1
      = cov (a i) (a (i + 1)) (b j) (b (j + 1)) z) :
    4 * |∑ i, ∑ j, cov (a i) (a (i + 1)) (b j) (b (j + 1)) z| ≤ L * L' := by
  obtain ⟨θ, h1, h2⟩ := exists_generic hL hL' _ st
  have := generic_abs h2
  rw [← cov_sum_generic h2] at this
  simpa only [h1] using this

/-- covering numbers are locally constant where the five determinants do not vanish -/
lemma cov_stable {a : ZMod L → V4} {b : ZMod L' → V4} {z : V4} {i : ZMod L} {j : ZMod L'}
    (r : Reg (a i) (a (i + 1)) (b j) (b (j + 1)) z) :
    ∀ᶠ θ : Par2 L L' in 𝓝 (a, b, z, z), cov (θ.1 i) (θ.1 (i + 1)) (θ.2.1 j) (θ.2.1 (j + 1)) θ.2.2.1
      = cov (a i) (a (i + 1)) (b j) (b (j + 1)) z := by
  have n0 := nb_ev (bn1 i) (bn1 (i + 1)) (bn2 j) (bn2 (j + 1)) (x := ((a, b, z, z) : Par2 L L')) r.h0
  have n1 := nb_ev bn3 (bn1 (i + 1)) (bn2 j) (bn2 (j + 1)) (x := ((a, b, z, z) : Par2 L L')) r.h1
  have n2 := nb_ev (bn1 i) bn3 (bn2 j) (bn2 (j + 1)) (x := ((a, b, z, z) : Par2 L L')) r.h2
  have n3 := nb_ev (bn1 i) (bn1 (i + 1)) bn3 (bn2 (j + 1)) (x := ((a, b, z, z) : Par2 L L')) r.h3
  have n4 := nb_ev (bn1 i) (bn1 (i + 1)) (bn2 j) bn3 (x := ((a, b, z, z) : Par2 L L')) r.h4
  filter_upwards [n0, n1, n2, n3, n4] with θ m0 m1 m2 m3 m4
  rw [cov_eq ⟨m0.1, m1.1, m2.1, m3.1, m4.1⟩, cov_eq r, m0.2, m1.2, m2.2, m3.2, m4.2]
end params

/-! ## Two polygons -/

lemma sum_double {L : ℕ} [NeZero L] [NeZero (2 * L)] (F : ZMod L → ℤ) :
    ∑ i : ZMod (2 * L), F (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod L) i) = 2 * ∑ i, F i := by
  rw [sum_zmod_range, sum_zmod_range]
  simp only [map_natCast]
  rw [two_mul, Finset.sum_range_add]
  have : ∀ x, F ((L + x : ℕ) : ZMod L) = F (x : ZMod L) := by intro x; push_cast; simp
  simp only [this]; ring

/-- **Theorem 1.** Let `a 0, ..., a (L-1)` and `b 0, ..., b (L'-1)` be the vertices of two closed polygons,
`L, L' ≥ 3`, and let `z` be a point such that for all pairs of edges the five determinants below do not vanish.
The signed number of pairs of edges whose common cone contains `z` (it is the linking number of the first
polygon with the antipode of the second one) is at most `L * L' / 4` in absolute value. -/
theorem linking_bound {L L' : ℕ} [NeZero L] [NeZero L'] (hL : 3 ≤ L) (hL' : 3 ≤ L') (a : ZMod L → V4) (b : ZMod L' → V4) (z : V4)
    (H : ∀ i j, Reg (a i) (a (i + 1)) (b j) (b (j + 1)) z) :
    4 * |∑ i, ∑ j, cov (a i) (a (i + 1)) (b j) (b (j + 1)) z| ≤ L * L' := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have : NeZero (2 * L') := ⟨by omega⟩
  let c := ZMod.castHom (Dvd.intro_left 2 rfl : L ∣ 2 * L) (ZMod L)
  let c' := ZMod.castHom (Dvd.intro_left 2 rfl : L' ∣ 2 * L') (ZMod L')
  have c1 : ∀ i, c (i + 1) = c i + 1 := fun i => by rw [map_add, map_one]
  have c1' : ∀ i, c' (i + 1) = c' i + 1 := fun i => by rw [map_add, map_one]
  have B := bound_of_stable (L := 2 * L) (L' := 2 * L') (by omega) (by omega) (fun i => a (c i)) (fun j => b (c' j)) z
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => cov_stable (by
      simp only [c1, c1']; exact H _ _))
  simp only [c1, c1'] at B
  have e : ∑ i : ZMod (2 * L), ∑ j : ZMod (2 * L'), cov (a (c i)) (a (c i + 1)) (b (c' j)) (b (c' j + 1)) z
      = 4 * ∑ i, ∑ j, cov (a i) (a (i + 1)) (b j) (b (j + 1)) z := by
    have s1 : ∀ i, ∑ j : ZMod (2 * L'), cov (a (c i)) (a (c i + 1)) (b (c' j)) (b (c' j + 1)) z
        = 2 * ∑ j, cov (a (c i)) (a (c i + 1)) (b j) (b (j + 1)) z :=
      fun i => sum_double fun j => cov (a (c i)) (a (c i + 1)) (b j) (b (j + 1)) z
    simp only [s1]
    rw [← Finset.mul_sum, sum_double fun i => ∑ j, cov (a i) (a (i + 1)) (b j) (b (j + 1)) z]
    ring
  rw [e, abs_mul] at B
  push_cast at B
  norm_num at B
  linarith

/-! ## Vertex maps on cyclic polytopes -/

lemma sep {x y w z : V4} (h : D x y w z ≠ 0) : ∃ n : V4, dot n x < 0 ∧ dot n y < 0 ∧ dot n w < 0 ∧ 0 < dot n z := by
  refine ⟨(D x y w z)⁻¹ • (cr3 x y w + cr3 y w z - cr3 x w z + cr3 x y z), ?_, ?_, ?_, ?_⟩
  all_goals
    have lin : ∀ (r : ℝ) (p q s t v : V4), dot (r • (p + q - s + t)) v = r * (dot p v + dot q v - dot s v + dot t v) := by
      intro r p q s t v; simp only [dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [lin]; simp only [dot_cr3]
  · rw [show D x y w x + D y w z x - D x w z x + D x y z x = - D x y w z by simp only [D_eq]; ring, mul_neg, inv_mul_cancel₀ h]; norm_num
  · rw [show D x y w y + D y w z y - D x w z y + D x y z y = - D x y w z by simp only [D_eq]; ring, mul_neg, inv_mul_cancel₀ h]; norm_num
  · rw [show D x y w w + D y w z w - D x w z w + D x y z w = - D x y w z by simp only [D_eq]; ring, mul_neg, inv_mul_cancel₀ h]; norm_num
  · rw [show D x y w z + D y w z z - D x w z z + D x y z z = D x y w z by simp only [D_eq]; ring, inv_mul_cancel₀ h]; norm_num

lemma cov_zero_of_sep {a b c d z n : V4} (ha : dot n a < 0) (hb : dot n b < 0) (hc : dot n c < 0) (hd : dot n d < 0)
    (hz : 0 < dot n z) : cov a b c d z = 0 := by
  unfold cov
  rw [ite_eq_right]
  rintro ⟨α, β, γ, δ, h1, h2, h3, h4, rfl⟩
  have e : dot n (α • a + β • b + γ • c + δ • d) = α * dot n a + β * dot n b + γ * dot n c + δ * dot n d := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e] at hz
  nlinarith [mul_neg_of_pos_of_neg h1 ha, mul_neg_of_pos_of_neg h2 hb, mul_neg_of_pos_of_neg h3 hc, mul_neg_of_pos_of_neg h4 hd]

/-- `{i, i+1, j, j+1}` is a facet of the cyclic polytope (Gale's evenness condition) -/
def Facet {V : ℕ} (i j : ZMod V) : Prop := j ≠ i ∧ j ≠ i + 1 ∧ j + 1 ≠ i

/-- **Corollary 2.** `V ≥ 5`, `C` a vertex map on the boundary of the cyclic polytope `C(V,4)` with nonzero facet minors,
`z` a point that is not in the span of three vertices of a facet.  The signed number of facets whose image cone contains `z`
is the degree; the sum over ordered pairs `(i,j)` counts every facet twice. So `|deg| ≤ V²/8`. -/
theorem degree_bound {V : ℕ} [NeZero V] (hV : 5 ≤ V) (C : ZMod V → V4) (z : V4)
    (hC : ∀ i j, Facet i j → D (C i) (C (i + 1)) (C j) (C (j + 1)) ≠ 0)
    (hz : ∀ i j, Facet i j → D (C i) (C (i + 1)) (C j) z ≠ 0 ∧ D (C i) (C (i + 1)) (C (j + 1)) z ≠ 0) :
    4 * |∑ i, ∑ j, cov (C i) (C (i + 1)) (C j) (C (j + 1)) z| ≤ (V : ℤ) ^ 2 := by
  have n1 := cast_ne (N := V) 1 (by norm_num) (by omega)
  have n2 := cast_ne (N := V) 2 (by norm_num) (by omega)
  have n3 := cast_ne (N := V) 3 (by norm_num) (by omega)
  push_cast at n1 n2 n3
  have fsymm : ∀ i j : ZMod V, Facet i j → Facet j i := by
    rintro i j ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3.symm, h2.symm⟩
  have cons : ∀ k : ZMod V, D (C k) (C (k + 1)) (C (k + 2)) z ≠ 0 := by
    intro k
    refine (hz k (k + 2) ⟨fun e => n2 ?_, fun e => n1 ?_, fun e => n3 ?_⟩).1 <;> linear_combination e
  -- degenerate pairs do not cover `z`, also after a small motion
  have deg : ∀ (i j k : ZMod V), (i = k ∨ i = k + 1 ∨ i = k + 2) → (i + 1 = k ∨ i + 1 = k + 1 ∨ i + 1 = k + 2) →
      (j = k ∨ j = k + 1 ∨ j = k + 2) → (j + 1 = k ∨ j + 1 = k + 1 ∨ j + 1 = k + 2) →
      ∀ᶠ θ : Par2 V V in 𝓝 (C, C, z, z), cov (θ.1 i) (θ.1 (i + 1)) (θ.2.1 j) (θ.2.1 (j + 1)) θ.2.2.1
        = cov (C i) (C (i + 1)) (C j) (C (j + 1)) z := by
    intro i j k h1 h2 h3 h4
    obtain ⟨n, s1, s2, s3, s4⟩ := sep (cons k)
    have neg : ∀ x : ZMod V, (x = k ∨ x = k + 1 ∨ x = k + 2) → dot n (C x) < 0 := by
      rintro x (rfl | rfl | rfl) <;> assumption
    have b0 : cov (C i) (C (i + 1)) (C j) (C (j + 1)) z = 0 := cov_zero_of_sep (neg _ h1) (neg _ h2) (neg _ h3) (neg _ h4) s4
    rw [b0]
    have ca : ∀ x : ZMod V, Continuous fun θ : Par2 V V => dot n (θ.1 x) := by intro x; unfold dot; fun_prop
    have cb : ∀ x : ZMod V, Continuous fun θ : Par2 V V => dot n (θ.2.1 x) := by intro x; unfold dot; fun_prop
    have cz : Continuous fun θ : Par2 V V => dot n θ.2.2.1 := by unfold dot; fun_prop
    have t1 := (ca i).continuousAt.eventually_lt (x₀ := ((C, C, z, z) : Par2 V V)) continuousAt_const (neg _ h1)
    have t2 := (ca (i + 1)).continuousAt.eventually_lt (x₀ := ((C, C, z, z) : Par2 V V)) continuousAt_const (neg _ h2)
    have t3 := (cb j).continuousAt.eventually_lt (x₀ := ((C, C, z, z) : Par2 V V)) continuousAt_const (neg _ h3)
    have t4 := (cb (j + 1)).continuousAt.eventually_lt (x₀ := ((C, C, z, z) : Par2 V V)) continuousAt_const (neg _ h4)
    have t5 := (continuousAt_const (x := ((C, C, z, z) : Par2 V V))).eventually_lt cz.continuousAt s4
    filter_upwards [t1, t2, t3, t4, t5] with θ m1 m2 m3 m4 m5
    exact cov_zero_of_sep m1 m2 m3 m4 m5
  have B := bound_of_stable hV hV C C z (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => by
    by_cases f : Facet i j
    · have f' := fsymm _ _ f
      refine cov_stable ⟨hC i j f, ?_, ?_, ?_, (hz i j f).1⟩
      · rw [show D z (C (i + 1)) (C j) (C (j + 1)) = - D (C j) (C (j + 1)) (C (i + 1)) z by simp only [D_eq]; ring]
        exact neg_ne_zero.mpr (hz j i f').2
      · rw [show D (C i) z (C j) (C (j + 1)) = D (C j) (C (j + 1)) (C i) z by simp only [D_eq]; ring]
        exact (hz j i f').1
      · rw [show D (C i) (C (i + 1)) z (C (j + 1)) = - D (C i) (C (i + 1)) (C (j + 1)) z by simp only [D_eq]; ring]
        exact neg_ne_zero.mpr (hz i j f).2
    · by_cases e1 : j = i
      · subst e1; exact deg j j j (by simp) (by simp) (by simp) (by simp)
      · by_cases e2 : j = i + 1
        · subst e2
          exact deg i (i + 1) i (by simp) (by simp) (by simp) (Or.inr (Or.inr (by ring)))
        · have e3 : j + 1 = i := by by_contra h; exact f ⟨e1, e2, h⟩
          subst e3
          exact deg (j + 1) j j (by simp) (Or.inr (Or.inr (by ring))) (by simp) (by simp))
  rw [pow_two]; exact B

/-- The same with every facet counted once: `8 |deg| ≤ V²`. The facets are the pairs `j < i` (as numbers below `V`);
pairs that are not facets contribute 0. -/
theorem degree_bound_once {V : ℕ} [NeZero V] (hV : 5 ≤ V) (C : ZMod V → V4) (z : V4)
    (hC : ∀ i j, Facet i j → D (C i) (C (i + 1)) (C j) (C (j + 1)) ≠ 0)
    (hz : ∀ i j, Facet i j → D (C i) (C (i + 1)) (C j) z ≠ 0 ∧ D (C i) (C (i + 1)) (C (j + 1)) z ≠ 0) :
    8 * |∑ i : ZMod V, ∑ j ∈ univ.filter (fun j : ZMod V => j.val < i.val), cov (C i) (C (i + 1)) (C j) (C (j + 1)) z| ≤ (V : ℤ) ^ 2 := by
  have B := degree_bound hV C z hC hz
  have sy : ∀ i j, cov (C i) (C (i + 1)) (C j) (C (j + 1)) z = cov (C j) (C (j + 1)) (C i) (C (i + 1)) z := by
    intro i j
    have cc : Covers (C i) (C (i + 1)) (C j) (C (j + 1)) z ↔ Covers (C j) (C (j + 1)) (C i) (C (i + 1)) z := by
      constructor <;> rintro ⟨α, β, γ, δ, h1, h2, h3, h4, rfl⟩ <;> exact ⟨γ, δ, α, β, h3, h4, h1, h2, by abel⟩
    unfold cov
    rw [show D (C j) (C (j + 1)) (C i) (C (i + 1)) = D (C i) (C (i + 1)) (C j) (C (j + 1)) by simp only [D_eq]; ring]
    by_cases h : Covers (C i) (C (i + 1)) (C j) (C (j + 1)) z
    · simp only [h, cc.mp h, ite_true]
    · have h' : ¬ Covers (C j) (C (j + 1)) (C i) (C (i + 1)) z := fun k => h (cc.mpr k)
      simp only [h, h', ite_false]
  have dg : ∀ i, cov (C i) (C (i + 1)) (C i) (C (i + 1)) z = 0 := by
    intro i; unfold cov
    rw [show D (C i) (C (i + 1)) (C i) (C (i + 1)) = 0 by simp only [D_eq]; ring]; simp
  set S := ∑ i : ZMod V, ∑ j ∈ univ.filter (fun j : ZMod V => j.val < i.val), cov (C i) (C (i + 1)) (C j) (C (j + 1)) z with hS
  have e : ∑ i, ∑ j, cov (C i) (C (i + 1)) (C j) (C (j + 1)) z = 2 * S := by
    have split : ∀ i j : ZMod V, cov (C i) (C (i + 1)) (C j) (C (j + 1)) z =
        (if j.val < i.val then cov (C i) (C (i + 1)) (C j) (C (j + 1)) z else 0)
        + (if i.val < j.val then cov (C j) (C (j + 1)) (C i) (C (i + 1)) z else 0) := by
      intro i j
      rcases lt_trichotomy i.val j.val with h | h | h
      · simp [h, not_lt.mpr h.le, sy i j]
      · have : i = j := ZMod.val_injective V h
        subst this; simp [dg]
      · simp [h, not_lt.mpr h.le]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j : ZMod V => if i.val < j.val then cov (C j) (C (j + 1)) (C i) (C (i + 1)) z else 0)]
    simp only [hS, Finset.sum_filter]; ring
  rw [e, abs_mul] at B
  norm_num at B
  linarith

end TwoPolygons
