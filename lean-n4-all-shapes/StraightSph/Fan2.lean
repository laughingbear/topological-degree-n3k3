import StraightSph.Fan

/-!
# General position, and counts that do not change
-/
open Finset TwoPolygons Filter Topology

namespace Straight

/-- open and dense -/
def OD (A : Set V4) : Prop := IsOpen A ∧ Dense A

lemma OD.inter {A B : Set V4} (h : OD A) (k : OD B) : OD (A ∩ B) := ⟨h.1.inter k.1, h.2.inter_of_isOpen_left k.2 h.1⟩
lemma OD.univ : OD Set.univ := ⟨isOpen_univ, dense_univ⟩

lemma OD.ball {ι : Type*} (s : Finset ι) (P : ι → V4 → Prop) (h : ∀ i ∈ s, OD {u | P i u}) : OD {u | ∀ i ∈ s, P i u} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OD.univ
  | insert a s _ ih =>
    have := (h a (mem_insert_self _ _)).inter (ih fun i hi => h i (mem_insert_of_mem hi))
    convert this using 1
    ext u; simp [Set.mem_inter_iff]

lemma OD.sub {W : Submodule ℝ V4} (h : W ≠ ⊤) : OD {u | u ∉ W} := by
  refine ⟨(Submodule.closed_of_finiteDimensional W).isOpen_compl, ?_⟩
  change Dense (W : Set V4)ᶜ
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  exact h (Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.mpr hne))

/-- `D` as a linear function of its first entry -/
noncomputable def lin1 (a b c : V4) : V4 →ₗ[ℝ] ℝ where
  toFun u := D u a b c
  map_add' u v := by simp only [D_eq, Pi.add_apply]; ring
  map_smul' r u := by simp only [D_eq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma OD_D {a b c d : V4} (h : D d a b c ≠ 0) : OD {u | D u a b c ≠ 0} := by
  have : LinearMap.ker (lin1 a b c) ≠ ⊤ := fun e => h (by
    have : d ∈ LinearMap.ker (lin1 a b c) := e ▸ Submodule.mem_top
    exact this)
  exact OD.sub this

lemma OD_span3 (v a b : V4) : OD {u | u ∉ Submodule.span ℝ ({v, a, b} : Set V4)} := by
  refine OD.sub fun e => ?_
  have h1 := finrank_span_finset_le_card (R := ℝ) ({v, a, b} : Finset V4)
  have h2 : (({v, a, b} : Finset V4) : Set V4) = {v, a, b} := by simp
  unfold Set.finrank at h1
  rw [h2, e, finrank_top] at h1
  have : Module.finrank ℝ V4 = 4 := by simp
  have h3 : ({v, a, b} : Finset V4).card ≤ 3 := card_le_three
  omega

/-! ## General position with respect to a tetrahedron -/

/-- `x` lies in no hyperplane through three corners -/
def G1 (t : T4) (x : V4) : Prop := D x t.2.1 t.2.2.1 t.2.2.2 ≠ 0 ∧ D x t.1 t.2.2.1 t.2.2.2 ≠ 0 ∧ D x t.1 t.2.1 t.2.2.2 ≠ 0 ∧ D x t.1 t.2.1 t.2.2.1 ≠ 0
/-- no hyperplane through two corners contains `x` and `u` -/
def G2 (t : T4) (x u : V4) : Prop := D x u t.1 t.2.1 ≠ 0 ∧ D x u t.1 t.2.2.1 ≠ 0 ∧ D x u t.1 t.2.2.2 ≠ 0 ∧ D x u t.2.1 t.2.2.1 ≠ 0 ∧
  D x u t.2.1 t.2.2.2 ≠ 0 ∧ D x u t.2.2.1 t.2.2.2 ≠ 0

variable {t : T4}

lemma OD_G1 (h : t.dt ≠ 0) : OD {x | G1 t x} := by
  obtain ⟨a, b, c, d⟩ := t
  change D a b c d ≠ 0 at h
  have h1 : D b a c d ≠ 0 := by rw [D_swap12]; exact neg_ne_zero.mpr h
  have h2 : D c a b d ≠ 0 := by rw [D_swap12, D_swap23]; simpa using h
  have h3 : D d a b c ≠ 0 := by rw [D_swap12, D_swap23, D_swap34]; simpa using h
  exact (OD_D h).inter ((OD_D h1).inter ((OD_D h2).inter (OD_D h3)))

lemma OD_D2 {a b c x : V4} (h : D x a b c ≠ 0) : OD {u | D x u a b ≠ 0} := by
  have : D c x a b ≠ 0 := by rw [D_swap12, D_swap23, D_swap34]; simpa using h
  have k := OD_D this
  convert k using 1
  ext u
  change D x u a b ≠ 0 ↔ D u x a b ≠ 0
  rw [D_swap12]; exact neg_ne_zero

lemma OD_G2 {x : V4} (h : G1 t x) : OD {u | G2 t x u} := by
  obtain ⟨a, b, c, d⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  have k1 : D x a c b ≠ 0 := by rw [D_swap34]; exact neg_ne_zero.mpr h4
  have k2 : D x a d b ≠ 0 := by rw [D_swap34]; exact neg_ne_zero.mpr h3
  have k3 : D x b d c ≠ 0 := by rw [D_swap34]; exact neg_ne_zero.mpr h1
  have k4 : D x c d b ≠ 0 := by rw [D_swap34, D_swap23]; simpa using h1
  exact (OD_D2 h4).inter ((OD_D2 k1).inter ((OD_D2 k2).inter ((OD_D2 h1).inter ((OD_D2 k3).inter (OD_D2 k4)))))

/-- the signed indicator as a border term -/
lemma cov_bd (h : t.dt ≠ 0) {x u u' : V4} (hx : G1 t x) (hu : G1 t u) (hu' : G1 t u') (k : G2 t x u) (k' : G2 t x u') :
    cov t.1 t.2.1 t.2.2.1 t.2.2.2 u - cov t.1 t.2.1 t.2.2.1 t.2.2.2 u' = bd (fun a b c => cov x a b c u - cov x a b c u') t := by
  obtain ⟨κ, e⟩ := Shapes.five (show D t.1 t.2.1 t.2.2.1 t.2.2.2 ≠ 0 from h) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  rw [e u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2,
    e u' hu'.1 hu'.2.1 hu'.2.2.1 hu'.2.2.2 k'.1 k'.2.1 k'.2.2.1 k'.2.2.2.1 k'.2.2.2.2.1 k'.2.2.2.2.2]
  unfold bd; ring

lemma alt_cov (x u u' : V4) : Alt (fun a b c => cov x a b c u - cov x a b c u') where
  s12 a b c := by rw [Shapes.Surface.cov_swap23, Shapes.Surface.cov_swap23 _ _ _ _ u']; ring
  s23 a b c := by rw [Shapes.Surface.cov_swap34, Shapes.Surface.cov_swap34 _ _ _ _ u']; ring

lemma cov_pos (h : 0 < t.dt) (u : V4) [Decidable (t.Cov u)] : cov t.1 t.2.1 t.2.2.1 t.2.2.2 u = if t.Cov u then 1 else 0 := by
  unfold cov
  have h' : 0 < D t.1 t.2.1 t.2.2.1 t.2.2.2 := h
  by_cases c : t.Cov u
  · rw [ite_eq_left c, ite_eq_left (show Covers _ _ _ _ _ from c), sign_pos h']; rfl
  · rw [ite_eq_right c, ite_eq_right (show ¬ Covers _ _ _ _ _ from c)]

/-- number of tetrahedra on the face `F` that cover `u` -/
noncomputable def cnt (K : Multiset T4) (F : Finset V4) (u : V4) : ℤ := by
  classical exact (K.map fun t => if F ⊆ t.cs then (if t.Cov u then 1 else 0) else 0).sum

/-- border terms of the triangles that contain `F` -/
lemma star_sum {K : Multiset T4} (hK : Closed K) (F : Finset V4) {φ : V4 → V4 → V4 → ℤ} (hφ : Alt φ)
    (h0 : ∀ t ∈ K, F ⊆ t.cs → (¬ F ⊆ {t.2.1, t.2.2.1, t.2.2.2} → φ t.2.1 t.2.2.1 t.2.2.2 = 0) ∧ (¬ F ⊆ {t.1, t.2.2.1, t.2.2.2} → φ t.1 t.2.2.1 t.2.2.2 = 0) ∧
      (¬ F ⊆ {t.1, t.2.1, t.2.2.2} → φ t.1 t.2.1 t.2.2.2 = 0) ∧ (¬ F ⊆ {t.1, t.2.1, t.2.2.1} → φ t.1 t.2.1 t.2.2.1 = 0)) :
    (K.map fun t => if F ⊆ t.cs then bd φ t else 0).sum = 0 := by
  classical
  let ψ : V4 → V4 → V4 → ℤ := fun a b c => if F ⊆ {a, b, c} then φ a b c else 0
  have hψ : Alt ψ := by
    constructor
    · intro a b c
      have : ({b, a, c} : Finset V4) = {a, b, c} := by ext z; simp only [mem_insert, mem_singleton]; tauto
      simp only [ψ]; rw [this, hφ.s12]; split_ifs <;> simp only [neg_zero]
    · intro a b c
      have : ({a, c, b} : Finset V4) = {a, b, c} := by ext z; simp only [mem_insert, mem_singleton]; tauto
      simp only [ψ]; rw [this, hφ.s23]; split_ifs <;> simp only [neg_zero]
  refine Eq.trans ?_ (hK ψ hψ)
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  split_ifs with hF
  · obtain ⟨k1, k2, k3, k4⟩ := h0 t ht hF
    have e : ∀ a b c, (¬ F ⊆ {a, b, c} → φ a b c = 0) → φ a b c = ψ a b c := fun a b c h => by
      simp only [ψ]; split_ifs with q; exacts [rfl, h q]
    unfold bd
    rw [← e _ _ _ k1, ← e _ _ _ k2, ← e _ _ _ k3, ← e _ _ _ k4]
  · have e : ∀ a b c, ({a, b, c} : Finset V4) ⊆ t.cs → ψ a b c = 0 := fun a b c h => ite_eq_right fun q => hF (q.trans h)
    unfold bd
    rw [e, e, e, e]
    · ring
    all_goals intro z hz; simp only [T4.cs, mem_insert, mem_singleton] at hz ⊢; tauto

lemma cnt_diff {K : Multiset T4} (pos : ∀ t ∈ K, 0 < t.dt) (F : Finset V4) {x u u' : V4} (hx : ∀ t ∈ K, G1 t x) (hu : ∀ t ∈ K, G1 t u) (hu' : ∀ t ∈ K, G1 t u')
    (k : ∀ t ∈ K, G2 t x u) (k' : ∀ t ∈ K, G2 t x u') [∀ t : T4, Decidable (F ⊆ t.cs)] :
    cnt K F u - cnt K F u' = (K.map fun t => if F ⊆ t.cs then bd (fun a b c => cov x a b c u - cov x a b c u') t else 0).sum := by
  classical
  unfold cnt
  rw [← Multiset.sum_map_sub]
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  have hp := pos t ht
  by_cases h : F ⊆ t.cs
  · simp only [h, ite_true]
    rw [← cov_bd hp.ne' (hx t ht) (hu t ht) (hu' t ht) (k t ht) (k' t ht), cov_pos hp, cov_pos hp]
  · simp [h]

end Straight
