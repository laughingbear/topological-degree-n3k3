import LeanShapes.Opposite
import LeanShapes.Value

/-!
# Orientations, sums over ordered tetrahedra, and the signed count
-/
open Finset TwoPolygons

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α}

/-- An ORIENTATION of the surface: a sign for every ordered tetrahedron, which changes when two neighbouring entries are
exchanged, and which is opposite for two tetrahedra on the same triangle (written in the same order). -/
structure Orient (K : Surface α) where
  sgn : α → α → α → α → ℤ
  unit : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → |sgn a b c d| = 1
  swap12 : ∀ a b c d, sgn b a c d = - sgn a b c d
  swap23 : ∀ a b c d, sgn a c b d = - sgn a b c d
  swap34 : ∀ a b c d, sgn a b d c = - sgn a b c d
  flip : ∀ a b x y z, a ≠ b → ({a, x, y, z} : Finset α) ∈ K.facets → ({b, x, y, z} : Finset α) ∈ K.facets →
    sgn b x y z = - sgn a x y z

/-! ## Naming the corners of a tetrahedron -/

lemma exists_enum {t : Finset α} (h : t ∈ K.facets) : ∃ v : Fin 4 → α,
    Function.Injective v ∧ ({v 0, v 1, v 2, v 3} : Finset α) = t := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7⟩ := card_eq_four.mp (K.card4 t h)
  refine ⟨![a, b, c, d], ?_, h7.symm⟩
  intro i j e
  fin_cases i <;> fin_cases j <;> simp at e <;>
    first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)

lemma cs_eq_image (f : Fin 4 → α) : ({f 0, f 1, f 2, f 3} : Finset α) = univ.image f := by
  ext x; simp [Fin.exists_fin_succ, eq_comm]

lemma IsFlag.inj {f : Fin 4 → α} (h : K.IsFlag f) : Function.Injective f := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := facet_ne h
  intro i j e
  fin_cases i <;> fin_cases j <;> simp at e <;>
    first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)

/-- the set of all flags -/
noncomputable def flags (K : Surface α) : Finset (Fin 4 → α) := by
  classical exact (Fintype.piFinset fun _ : Fin 4 => K.verts).filter K.IsFlag

lemma mem_flags {f : Fin 4 → α} : f ∈ K.flags ↔ K.IsFlag f := by
  classical
  unfold flags
  rw [mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  intro h i
  refine mem_verts.mpr ⟨_, h, ?_⟩
  fin_cases i <;> simp

/-- the set of corners of a flag -/
def cs (f : Fin 4 → α) : Finset α := {f 0, f 1, f 2, f 3}

lemma flag_perm {v f : Fin 4 → α} (hv : Function.Injective v) (hf : Function.Injective f) (h : cs f = cs v) :
    ∃ σ : Equiv.Perm (Fin 4), f = v ∘ σ := by
  have h1 : ∀ i, ∃ j, v j = f i := fun i => by
    have : f i ∈ univ.image v := by
      rw [← cs_eq_image]; change f i ∈ cs v; rw [← h, cs, cs_eq_image]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨j, _, hj⟩ := mem_image.mp this
    exact ⟨j, hj⟩
  choose g hg using h1
  have gi : Function.Injective g := fun i j e => hf (by rw [← hg, ← hg, e])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi), funext fun i => (hg i).symm⟩

lemma cs_perm (v : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) : cs (v ∘ σ) = cs v := by
  rw [cs, cs, cs_eq_image, cs_eq_image, ← image_image]
  congr 1
  exact image_univ_equiv σ

/-- The flags of one tetrahedron are its 24 orderings. -/
lemma flags_fiber {t : Finset α} (ht : t ∈ K.facets) {v : Fin 4 → α} (hv : Function.Injective v) (h : cs v = t) :
    K.flags.filter (fun f => cs f = t) = univ.image fun σ : Equiv.Perm (Fin 4) => v ∘ σ := by
  ext f
  rw [mem_filter, mem_flags, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨σ, hσ⟩ := flag_perm hv h1.inj (h2.trans h.symm)
    exact ⟨σ, mem_univ _, hσ.symm⟩
  · rintro ⟨σ, _, rfl⟩
    have : cs (v ∘ σ) = t := (cs_perm v σ).trans h
    exact ⟨by unfold IsFlag; change cs (v ∘ σ) ∈ _; rw [this]; exact ht, this⟩

lemma comp_inj {v : Fin 4 → α} (hv : Function.Injective v) :
    Function.Injective fun σ : Equiv.Perm (Fin 4) => v ∘ σ := fun σ τ e =>
  Equiv.ext fun i => hv (congrFun e i)

/-! ## The value of a tetrahedron and the degree -/

variable (o : Orient K) (C : α → V4) (z : V4)

/-- signed value of an ordered tetrahedron: its sign times the sign of its image, if the image cone contains `z` -/
noncomputable def Q (f : Fin 4 → α) : ℤ :=
  o.sgn (f 0) (f 1) (f 2) (f 3) * cov (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) z

lemma cov_swap12 (a b c d z : V4) : cov b a c d z = - cov a b c d z := by
  have : Covers b a c d z ↔ Covers a b c d z := by
    constructor <;> rintro ⟨α, β, γ, δ, h1, h2, h3, h4, rfl⟩ <;> exact ⟨β, α, γ, δ, h2, h1, h3, h4, by abel⟩
  unfold cov
  rw [D_swap12]
  by_cases h : Covers a b c d z
  · simp [h, this.mpr h, Left.sign_neg]
  · rw [ite_eq_right h, ite_eq_right (mt this.mp h), neg_zero]
lemma cov_swap23 (a b c d z : V4) : cov a c b d z = - cov a b c d z := by
  have : Covers a c b d z ↔ Covers a b c d z := by
    constructor <;> rintro ⟨α, β, γ, δ, h1, h2, h3, h4, rfl⟩ <;> exact ⟨α, γ, β, δ, h1, h3, h2, h4, by abel⟩
  unfold cov
  rw [D_swap23]
  by_cases h : Covers a b c d z
  · simp [h, this.mpr h, Left.sign_neg]
  · rw [ite_eq_right h, ite_eq_right (mt this.mp h), neg_zero]
lemma cov_swap34 (a b c d z : V4) : cov a b d c z = - cov a b c d z := by
  have : Covers a b d c z ↔ Covers a b c d z := by
    constructor <;> rintro ⟨α, β, γ, δ, h1, h2, h3, h4, rfl⟩ <;> exact ⟨α, β, δ, γ, h1, h2, h4, h3, by abel⟩
  unfold cov
  rw [D_swap34]
  by_cases h : Covers a b c d z
  · simp [h, this.mpr h, Left.sign_neg]
  · rw [ite_eq_right h, ite_eq_right (mt this.mp h), neg_zero]

lemma Q_perm (σ : Equiv.Perm (Fin 4)) : ∀ v : Fin 4 → α, Q o C z (v ∘ σ) = Q o C z v := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro v
    fin_cases i
    · change o.sgn (v 1) (v 0) (v 2) (v 3) * cov (C (v 1)) (C (v 0)) (C (v 2)) (C (v 3)) z = _
      rw [o.swap12, cov_swap12]; unfold Q; ring
    · change o.sgn (v 0) (v 2) (v 1) (v 3) * cov (C (v 0)) (C (v 2)) (C (v 1)) (C (v 3)) z = _
      rw [o.swap23, cov_swap23]; unfold Q; ring
    · change o.sgn (v 0) (v 1) (v 3) (v 2) * cov (C (v 0)) (C (v 1)) (C (v 3)) (C (v 2)) z = _
      rw [o.swap34, cov_swap34]; unfold Q; ring
  | one => intro v; rfl
  | mul x y _ _ hx hy =>
    intro v
    have : v ∘ ⇑(x * y) = (v ∘ x) ∘ y := rfl
    rw [this, hy, hx]

open Classical in
/-- the value of a tetrahedron (any order of its corners may be used, see `Qset_eq`) -/
noncomputable def Qset (t : Finset α) : ℤ :=
  if h : ∃ v : Fin 4 → α, Function.Injective v ∧ cs v = t then Q o C z h.choose else 0

/-- **The degree** of the vertex map `C`, counted at the point `z`: the signed number of tetrahedra whose image cone
contains `z`. -/
noncomputable def degree : ℤ := ∑ t ∈ K.facets, Qset o C z t

variable {o C z}

lemma Qset_eq {v : Fin 4 → α} (hv : Function.Injective v) : Qset o C z (cs v) = Q o C z v := by
  have h : ∃ v' : Fin 4 → α, Function.Injective v' ∧ cs v' = cs v := ⟨v, hv, rfl⟩
  rw [Qset, dif_pos h]
  obtain ⟨σ, hσ⟩ := flag_perm hv h.choose_spec.1 h.choose_spec.2
  rw [hσ, Q_perm]

lemma abs_Q_le {f : Fin 4 → α} (hf : K.IsFlag f) : |Q o C z f| ≤ 1 := by
  rw [Q, abs_mul, o.unit _ _ _ _ hf, one_mul]; exact abs_cov_le _ _ _ _ _

lemma abs_Qset_le {t : Finset α} (ht : t ∈ K.facets) : |Qset o C z t| ≤ 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_enum ht
  change |Qset o C z (cs v)| ≤ 1
  rw [Qset_eq hv]; exact abs_Q_le ht

/-- the trivial bound -/
lemma abs_degree_le : |degree o C z| ≤ K.facets.card := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t ht => abs_Qset_le ht).trans ?_)
  simp

open Classical in
lemma sum_fiber (P : (Fin 4 → α) → Prop) (φ : (Fin 4 → α) → ℤ) :
    ∑ f ∈ K.flags.filter P, φ f = ∑ t ∈ K.facets, ∑ f ∈ (K.flags.filter P).filter (fun f => cs f = t), φ f :=
  (sum_fiberwise_of_maps_to (fun f hf => mem_flags.mp (mem_filter.mp hf).1) φ).symm

end Surface
end Shapes
