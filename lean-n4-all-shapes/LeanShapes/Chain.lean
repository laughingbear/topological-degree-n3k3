import LeanShapes.Pencil
import LeanShapes.Grid3

/-!
# Second task, part 2: sums over all flags
A flag is an ordered tetrahedron.  `Σ sgn(f) ψ(f1, f2, f3) = 0` over all flags of a closed oriented surface, for EVERY
function `ψ` of three corners (exchange `f0` for the corner on the other side).
Consequences: the degree does not depend on the counting point; the sums over the star of a corner can be moved to the
tetrahedra that fill the hole.
-/
open Finset TwoPolygons

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α}

/-- sum over a set of flags closed under reordering -/
lemma sum_reorder {S : Finset (Fin 4 → α)} (hS : ∀ f ∈ S, ∀ σ : Equiv.Perm (Fin 4), f ∘ σ ∈ S)
    (σ : Equiv.Perm (Fin 4)) (G : (Fin 4 → α) → ℤ) : ∑ f ∈ S, G (f ∘ σ) = ∑ f ∈ S, G f := by
  refine sum_nbij' (fun f => f ∘ σ) (fun f => f ∘ σ.symm) (fun f hf => hS f hf _) (fun f hf => hS f hf _) ?_ ?_ ?_
  · intro f _; funext i; simp
  · intro f _; funext i; simp
  · intro f _; rfl

lemma IsFlag.perm {f : Fin 4 → α} (h : K.IsFlag f) (σ : Equiv.Perm (Fin 4)) : K.IsFlag (f ∘ σ) := by
  have : cs (f ∘ σ) = cs f := cs_perm f σ
  unfold IsFlag; change cs (f ∘ σ) ∈ _; rw [this]; exact h

lemma flags_closed : ∀ f ∈ K.flags, ∀ σ : Equiv.Perm (Fin 4), f ∘ σ ∈ K.flags := fun f hf σ =>
  mem_flags.mpr ((mem_flags.mp hf).perm σ)

variable (o : Orient K)

/-- the sign of a flag -/
def sg (f : Fin 4 → α) : ℤ := o.sgn (f 0) (f 1) (f 2) (f 3)

lemma sg_01 (f : Fin 4 → α) : sg o (f ∘ Equiv.swap 0 1) = - sg o f := o.swap12 _ _ _ _
lemma sg_02 (f : Fin 4 → α) : sg o (f ∘ Equiv.swap 0 2) = - sg o f := by
  change o.sgn (f 2) (f 1) (f 0) (f 3) = - o.sgn (f 0) (f 1) (f 2) (f 3)
  rw [o.swap12, o.swap23, o.swap12]; ring
lemma sg_03 (f : Fin 4 → α) : sg o (f ∘ Equiv.swap 0 3) = - sg o f := by
  change o.sgn (f 3) (f 1) (f 2) (f 0) = - o.sgn (f 0) (f 1) (f 2) (f 3)
  rw [o.swap12, o.swap23, o.swap34, o.swap23, o.swap12]; ring

lemma sg_sq {f : Fin 4 → α} (h : K.IsFlag f) : sg o f = 1 ∨ sg o f = -1 := by
  have := o.unit _ _ _ _ h
  exact (abs_eq (by norm_num)).mp this

/-- **The boundary of a closed surface is zero.** -/
lemma chain0 (ψ : α → α → α → ℤ) : ∑ f ∈ K.flags, sg o f * ψ (f 1) (f 2) (f 3) = 0 := by
  refine sum_involution (fun f _ => ![K.opp (f 0) (f 1) (f 2) (f 3), f 1, f 2, f 3]) ?_ ?_ ?_ ?_
  · intro f hf
    have h := mem_flags.mp hf
    have := o.flip _ _ _ _ _ (opp_ne h).symm h (opp_facet h)
    change sg o f * ψ (f 1) (f 2) (f 3) + o.sgn (K.opp (f 0) (f 1) (f 2) (f 3)) (f 1) (f 2) (f 3) * ψ (f 1) (f 2) (f 3) = 0
    rw [this]; unfold sg; ring
  · intro f hf _ e
    exact opp_ne (mem_flags.mp hf) (congrFun e 0)
  · intro f hf; exact mem_flags.mpr (opp_facet (mem_flags.mp hf))
  · intro f hf
    exact flag_ext (opp_opp (mem_flags.mp hf)) rfl rfl rfl

section reorder
variable {S : Finset (Fin 4 → α)} (hS : ∀ f ∈ S, ∀ σ : Equiv.Perm (Fin 4), f ∘ σ ∈ S) (ψ : α → α → α → ℤ)
include hS
lemma move1 : ∑ f ∈ S, sg o f * ψ (f 0) (f 2) (f 3) = - ∑ f ∈ S, sg o f * ψ (f 1) (f 2) (f 3) := by
  rw [← sum_reorder hS (Equiv.swap 0 1), ← sum_neg_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [sg_01]; change - sg o f * ψ (f 1) (f 2) (f 3) = _; ring
lemma move2 : ∑ f ∈ S, sg o f * ψ (f 0) (f 1) (f 3) = - ∑ f ∈ S, sg o f * ψ (f 2) (f 1) (f 3) := by
  rw [← sum_reorder hS (Equiv.swap 0 2), ← sum_neg_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [sg_02]; change - sg o f * ψ (f 2) (f 1) (f 3) = _; ring
lemma move3 : ∑ f ∈ S, sg o f * ψ (f 0) (f 1) (f 2) = - ∑ f ∈ S, sg o f * ψ (f 3) (f 1) (f 2) := by
  rw [← sum_reorder hS (Equiv.swap 0 3), ← sum_neg_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [sg_03]; change - sg o f * ψ (f 3) (f 1) (f 2) = _; ring
end reorder

lemma card_flags : (K.flags.card : ℤ) = 24 * K.facets.card := by
  classical
  have h := sum_fiber (K := K) (fun _ => True) fun _ => 1
  rw [filter_true] at h
  have h1 : ∀ t ∈ K.facets, ∑ f ∈ K.flags.filter (fun f => cs f = t), (1 : ℤ) = 24 := by
    intro t ht
    obtain ⟨v, hv, hvt⟩ := exists_enum ht
    rw [flags_fiber ht hv hvt, sum_const, card_image_of_injective _ (comp_inj hv), card_univ, Fintype.card_perm]
    simp [Nat.factorial]
  rw [sum_congr rfl h1, sum_const, sum_const] at h
  simp only [nsmul_eq_mul, mul_one] at h
  rw [h]; ring

lemma degree_flags (C : α → V4) (z : V4) : 24 * degree o C z = ∑ f ∈ K.flags, Q o C z f := by
  classical
  have h := sum_fiber (K := K) (fun _ => True) (Q o C z)
  rw [filter_true] at h
  rw [h, degree, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨v, hv, hvt⟩ := exists_enum ht
  have hvt : cs v = t := hvt
  rw [flags_fiber ht hv hvt, sum_image fun σ _ τ _ e => comp_inj hv e, ← hvt, Qset_eq hv]
  rw [sum_congr rfl fun σ _ => Q_perm o C z σ v, sum_const, card_univ, Fintype.card_perm]
  simp [Nat.factorial]

/-- `x` and `u` are in general position with respect to all tetrahedra of the surface -/
structure Gx (K : Surface α) (C : α → V4) (x u : V4) : Prop where
  h0 : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → D (C a) (C b) (C c) (C d) ≠ 0
  hx : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → D x (C a) (C b) (C c) ≠ 0
  hu : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → D u (C a) (C b) (C c) ≠ 0
  hxu : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → D x u (C a) (C b) ≠ 0

/-- **The degree does not depend on the counting point.** -/
theorem degree_indep {C : α → V4} {x u u' : V4} (g : Gx K C x u) (g' : Gx K C x u') :
    degree o C u = degree o C u' := by
  have ex : ∀ f : Fin 4 → α, ∃ κ : ℤ, K.IsFlag f → ∀ u, Gx K C x u → cov (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) u
      = cov x (C (f 1)) (C (f 2)) (C (f 3)) u - cov x (C (f 0)) (C (f 2)) (C (f 3)) u
        + cov x (C (f 0)) (C (f 1)) (C (f 3)) u - cov x (C (f 0)) (C (f 1)) (C (f 2)) u + κ := by
    intro f
    by_cases h : K.IsFlag f
    · have p : ∀ σ : Equiv.Perm (Fin 4), ({f (σ 0), f (σ 1), f (σ 2), f (σ 3)} : Finset α) ∈ K.facets := fun σ => h.perm σ
      have p0 : ({f 1, f 2, f 3, f 0} : Finset α) ∈ K.facets := by
        have : ({f 1, f 2, f 3, f 0} : Finset α) = {f 0, f 1, f 2, f 3} := by reord
        rw [this]; exact h
      have p1 : ({f 0, f 2, f 3, f 1} : Finset α) ∈ K.facets := by
        have : ({f 0, f 2, f 3, f 1} : Finset α) = {f 0, f 1, f 2, f 3} := by reord
        rw [this]; exact h
      have p2 : ({f 0, f 1, f 3, f 2} : Finset α) ∈ K.facets := by
        have : ({f 0, f 1, f 3, f 2} : Finset α) = {f 0, f 1, f 2, f 3} := by reord
        rw [this]; exact h
      have p3 : ({f 0, f 3, f 1, f 2} : Finset α) ∈ K.facets := by
        have : ({f 0, f 3, f 1, f 2} : Finset α) = {f 0, f 1, f 2, f 3} := by reord
        rw [this]; exact h
      have p4 : ({f 1, f 3, f 0, f 2} : Finset α) ∈ K.facets := by
        have : ({f 1, f 3, f 0, f 2} : Finset α) = {f 0, f 1, f 2, f 3} := by reord
        rw [this]; exact h
      have p5 : ({f 2, f 3, f 0, f 1} : Finset α) ∈ K.facets := by
        have : ({f 2, f 3, f 0, f 1} : Finset α) = {f 0, f 1, f 2, f 3} := by reord
        rw [this]; exact h
      obtain ⟨κ, hκ⟩ := five (g.h0 _ _ _ _ h) (g.hx _ _ _ _ p0) (g.hx _ _ _ _ p1) (g.hx _ _ _ _ p2) (g.hx _ _ _ _ h)
      exact ⟨κ, fun _ u g => hκ u (g.hu _ _ _ _ p0) (g.hu _ _ _ _ p1) (g.hu _ _ _ _ p2) (g.hu _ _ _ _ h)
        (g.hxu _ _ _ _ h) (g.hxu _ _ _ _ p1) (g.hxu _ _ _ _ p3) (g.hxu _ _ _ _ p0) (g.hxu _ _ _ _ p4) (g.hxu _ _ _ _ p5)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose κ hκ using ex
  have main : ∀ u, Gx K C x u → 24 * degree o C u = ∑ f ∈ K.flags, sg o f * κ f := by
    intro u g
    rw [degree_flags]
    let ψ : α → α → α → ℤ := fun a b c => cov x (C a) (C b) (C c) u
    have e : ∀ f ∈ K.flags, Q o C u f = sg o f * ψ (f 1) (f 2) (f 3) - sg o f * ψ (f 0) (f 2) (f 3)
        + sg o f * ψ (f 0) (f 1) (f 3) - sg o f * ψ (f 0) (f 1) (f 2) + sg o f * κ f := by
      intro f hf
      unfold Q; rw [hκ f (mem_flags.mp hf) u g]; simp only [ψ, sg]; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
      move1 o flags_closed, move2 o flags_closed, move3 o flags_closed, chain0,
      chain0 o (fun a b c => ψ b a c), chain0 o (fun a b c => ψ c a b)]
    ring
  have := (main u g).trans (main u' g').symm
  linarith

/-! ## Moving a sum from the star of a corner into the hole -/

section hole
variable {K' : Surface α} (o' : Orient K') {v : α}
  (H1 : ∀ f, K.IsFlag f → (∀ i, f i ≠ v) → K'.IsFlag f ∧ sg o' f = sg o f)
  (H2 : ∀ f, K'.IsFlag f → ∀ i, f i ≠ v)

open Classical in
/-- flags of `K'` that are not flags of `K` -/
noncomputable def newFlags (K K' : Surface α) : Finset (Fin 4 → α) := K'.flags.filter fun f => ¬ K.IsFlag f

lemma newFlags_closed : ∀ f ∈ newFlags K K', ∀ σ : Equiv.Perm (Fin 4), f ∘ σ ∈ newFlags K K' := by
  classical
  intro f hf σ
  obtain ⟨h1, h2⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨flags_closed f h1 σ, fun h => h2 ?_⟩
  have := h.perm σ.symm
  have e : (f ∘ σ) ∘ σ.symm = f := by funext i; simp
  rwa [e] at this

include H1 H2
lemma hole_sum {ψ : α → α → α → ℤ} (h1 : ∀ a b, ψ v a b = 0) (h2 : ∀ a b, ψ a v b = 0) (h3 : ∀ a b, ψ a b v = 0) :
    ∑ f ∈ K.flags.filter (fun f => f 0 = v), sg o f * ψ (f 1) (f 2) (f 3)
      = ∑ f ∈ newFlags K K', sg o' f * ψ (f 1) (f 2) (f 3) := by
  classical
  have a := chain0 o ψ
  have b := chain0 o' ψ
  rw [← sum_filter_add_sum_filter_not _ (fun f : Fin 4 → α => f 0 = v)] at a
  rw [← sum_filter_add_sum_filter_not _ (fun f => K.IsFlag f)] at b
  have c : ∑ f ∈ K.flags.filter (fun f => ¬ f 0 = v), sg o f * ψ (f 1) (f 2) (f 3)
      = ∑ f ∈ K'.flags.filter (fun f => K.IsFlag f), sg o' f * ψ (f 1) (f 2) (f 3) := by
    symm
    refine sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_flags.mpr h2, H2 f (mem_flags.mp h1) 0⟩
    · intro f hf
      obtain ⟨hf1, hf2⟩ := mem_sdiff.mp hf
      obtain ⟨hf1, hf0⟩ := mem_filter.mp hf1
      have hfl := mem_flags.mp hf1
      by_cases c1 : f 1 = v
      · rw [c1, h1, mul_zero]
      by_cases c2 : f 2 = v
      · rw [c2, h2, mul_zero]
      by_cases c3 : f 3 = v
      · rw [c3, h3, mul_zero]
      refine absurd (mem_filter.mpr ⟨mem_flags.mpr (H1 f hfl ?_).1, hfl⟩) hf2
      intro i; fin_cases i; exacts [hf0, c1, c2, c3]
    · intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.mp hf
      rw [(H1 f h2 (H2 f (mem_flags.mp h1))).2]
  unfold newFlags
  linarith

/-- **The bound at one corner**, steps 3 and 4 of the plan: `24 A_v ≤ 2 |new flags| + 4 B_v`. -/
lemma corner_bound {C : α → V4} {u : V4}
    (g0 : ∀ f, K'.IsFlag f → D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0)
    (g1 : ∀ f, K'.IsFlag f → D (C v) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0)
    (g2 : ∀ f, K'.IsFlag f → D (C v) u (C (f 2)) (C (f 3)) ≠ 0) :
    24 * ∑ f ∈ K.flags.filter (fun f => f 0 = v), sg o f * phi (C v) (C (f 1)) (C (f 2)) (C (f 3)) u ≤
      2 * (newFlags K K').card + 4 * ∑ f ∈ K.flags.filter (fun f => f 0 = v),
        sg o f * (SignType.sign (D (C v) (C (f 1)) (C (f 2)) (C (f 3))) : ℤ) := by
  classical
  let φ : α → α → α → ℤ := fun a b c => phi (C v) (C a) (C b) (C c) u
  let τ : α → α → α → ℤ := fun a b c => (SignType.sign (D (C v) (C a) (C b) (C c)) : ℤ)
  have z1 : ∀ a b : V4, D (C v) (C v) a b = 0 := fun a b => by simp only [D_eq]; ring
  have z2 : ∀ a b : V4, D (C v) a (C v) b = 0 := fun a b => by simp only [D_eq]; ring
  have z3 : ∀ a b : V4, D (C v) a b (C v) = 0 := fun a b => by simp only [D_eq]; ring
  have a1 := hole_sum o o' H1 H2 (ψ := φ) (fun a b => by simp [φ, phi, z1]) (fun a b => by simp [φ, phi, z2])
    (fun a b => by simp [φ, phi, z3])
  have a2 := hole_sum o o' H1 H2 (ψ := τ) (fun a b => by simp [τ, z1]) (fun a b => by simp [τ, z2])
    (fun a b => by simp [τ, z3])
  -- alternation
  have t12 : ∀ a b c, τ b a c = - τ a b c := fun a b c => by
    simp only [τ]; rw [D_swap23, sgn_neg]
  have t23 : ∀ a b c, τ a c b = - τ a b c := fun a b c => by
    simp only [τ]; rw [D_swap34, sgn_neg]
  have c12 : ∀ a b c : V4, Cov3 (C v) b a c u ↔ Cov3 (C v) a b c u := fun a b c => by
    constructor <;> rintro ⟨ω, α, β, γ, h1, h2, h3, h⟩ <;> exact ⟨ω, β, α, γ, h2, h1, h3, by rw [h]; abel⟩
  have c23 : ∀ a b c : V4, Cov3 (C v) a c b u ↔ Cov3 (C v) a b c u := fun a b c => by
    constructor <;> rintro ⟨ω, α, β, γ, h1, h2, h3, h⟩ <;> exact ⟨ω, α, γ, β, h1, h3, h2, by rw [h]; abel⟩
  have p12 : ∀ a b c, φ b a c = - φ a b c := fun a b c => by
    simp only [φ, phi]; rw [D_swap23, sgn_neg]; simp only [c12]; ring
  have p23 : ∀ a b c, φ a c b = - φ a b c := fun a b c => by
    simp only [φ, phi]; rw [D_swap34, sgn_neg]; simp only [c23]; ring
  -- the four triangles give the same sum
  have mv : ∀ ψ : α → α → α → ℤ, (∀ a b c, ψ b a c = - ψ a b c) → (∀ a b c, ψ a c b = - ψ a b c) →
      ∑ f ∈ newFlags K K', sg o' f * (ψ (f 1) (f 2) (f 3) - ψ (f 0) (f 2) (f 3) + ψ (f 0) (f 1) (f 3) - ψ (f 0) (f 1) (f 2))
        = 4 * ∑ f ∈ newFlags K K', sg o' f * ψ (f 1) (f 2) (f 3) := by
    intro ψ e1 e2
    have m1 := move1 o' (newFlags_closed (K := K) (K' := K')) ψ
    have m2 := move2 o' (newFlags_closed (K := K) (K' := K')) ψ
    have m3 := move3 o' (newFlags_closed (K := K) (K' := K')) ψ
    have r2 : ∑ f ∈ newFlags K K', sg o' f * ψ (f 2) (f 1) (f 3) = - ∑ f ∈ newFlags K K', sg o' f * ψ (f 1) (f 2) (f 3) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun f _ => by rw [e1]; ring
    have r3 : ∑ f ∈ newFlags K K', sg o' f * ψ (f 3) (f 1) (f 2) = ∑ f ∈ newFlags K K', sg o' f * ψ (f 1) (f 2) (f 3) :=
      sum_congr rfl fun f _ => by rw [e1, e2]; ring
    rw [r2] at m2; rw [r3] at m3
    have : ∀ f ∈ newFlags K K', sg o' f * (ψ (f 1) (f 2) (f 3) - ψ (f 0) (f 2) (f 3) + ψ (f 0) (f 1) (f 3) - ψ (f 0) (f 1) (f 2))
        = sg o' f * ψ (f 1) (f 2) (f 3) - sg o' f * ψ (f 0) (f 2) (f 3) + sg o' f * ψ (f 0) (f 1) (f 3)
          - sg o' f * ψ (f 0) (f 1) (f 2) := fun f _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, m1, m2, m3]; ring
  have key : ∀ f ∈ newFlags K K', 6 * (sg o' f * (φ (f 1) (f 2) (f 3) - φ (f 0) (f 2) (f 3) + φ (f 0) (f 1) (f 3) - φ (f 0) (f 1) (f 2)))
      ≤ 2 + sg o' f * (τ (f 1) (f 2) (f 3) - τ (f 0) (f 2) (f 3) + τ (f 0) (f 1) (f 3) - τ (f 0) (f 1) (f 2)) := by
    intro f hf
    have hf' := mem_flags.mp (mem_filter.mp hf).1
    have p01 := g1 _ (hf'.perm (Equiv.swap 0 1))
    have p02 := g1 _ (hf'.perm (Equiv.swap 0 2))
    have p03 := g1 _ (hf'.perm (Equiv.swap 0 3))
    change D (C v) (C (f 0)) (C (f 2)) (C (f 3)) ≠ 0 at p01
    change D (C v) (C (f 1)) (C (f 0)) (C (f 3)) ≠ 0 at p02
    change D (C v) (C (f 1)) (C (f 2)) (C (f 0)) ≠ 0 at p03
    have p02' : D (C v) (C (f 0)) (C (f 1)) (C (f 3)) ≠ 0 := by
      rw [D_swap23] at p02; exact neg_ne_zero.mp p02
    have p03' : D (C v) (C (f 0)) (C (f 1)) (C (f 2)) ≠ 0 := by
      rw [D_swap34, D_swap23, neg_neg] at p03; exact p03
    have two : ∀ i j, i ≠ j → D (C v) u (C (f i)) (C (f j)) ≠ 0 := by
      intro i j hij
      have ex : ∃ σ : Equiv.Perm (Fin 4), σ 2 = i ∧ σ 3 = j := by revert i j; decide
      obtain ⟨σ, rfl, rfl⟩ := ex
      exact g2 _ (hf'.perm σ)
    exact tri4 (g0 f hf') (g1 f hf') p01 p02' p03' (two _ _ (by decide)) (two _ _ (by decide)) (two _ _ (by decide))
      (two _ _ (by decide)) (two _ _ (by decide)) (two _ _ (by decide)) (sg_sq o' hf')
  have tot := sum_le_sum key
  rw [← mul_sum, mv φ p12 p23, sum_add_distrib, mv τ t12 t23, sum_const, nsmul_eq_mul] at tot
  change 24 * ∑ f ∈ K.flags.filter (fun f => f 0 = v), sg o f * φ (f 1) (f 2) (f 3) ≤
    2 * ((newFlags K K').card : ℤ) + 4 * ∑ f ∈ K.flags.filter (fun f => f 0 = v), sg o f * τ (f 1) (f 2) (f 3)
  rw [a1, a2]; linarith

end hole

end Surface
end Shapes
