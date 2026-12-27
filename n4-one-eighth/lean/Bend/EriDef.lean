import Bend.UPFin
/-!
# Erickson's question (1999): facets that are not simplices.  Statement, and polytopes as cones
-/
open Finset Module
namespace Shapes.Eri
open Classical in
/-- `V` is the set of corners of a 4-dimensional convex polytope in `R⁴`: no point of `V` is in the convex hull of the
others, and `V` is not contained in a hyperplane. -/
structure IsPolytope4 (V : Finset (Fin 4 → ℝ)) : Prop where
  corners : ConvexIndependent ℝ ((↑) : V → (Fin 4 → ℝ))
  full : affineSpan ℝ (V : Set (Fin 4 → ℝ)) = ⊤

/-- `Q` is (the set of corners of) a FACET of the polytope with corners `V`: the corners on a supporting hyperplane, if they
span a space of dimension 3. -/
def IsFacet4 (V Q : Finset (Fin 4 → ℝ)) : Prop :=
  ∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), (∀ v ∈ V, c ≤ φ v) ∧ (∀ v, v ∈ Q ↔ v ∈ V ∧ φ v = c) ∧
    finrank ℝ (vectorSpan ℝ (Q : Set (Fin 4 → ℝ))) = 3

/-- the facets that are not simplices: those with more than four corners -/
def nonSimplex (V : Finset (Fin 4 → ℝ)) : Set (Finset (Fin 4 → ℝ)) := {Q | IsFacet4 V Q ∧ 4 < Q.card}

/-- **Erickson's conjecture for 4-polytopes** (corners listed): a convex 4-polytope with `n` corners has only
`o(n²)` facets with more than four corners. -/
def EricksonStatement : Prop := ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ V : Finset (Fin 4 → ℝ),
  IsPolytope4 V → n0 ≤ V.card → (nonSimplex V).Finite ∧ ((nonSimplex V).ncard : ℝ) ≤ ε * (V.card : ℝ) ^ 2

/-! ### The same statement for the polytope as a set of points, with the words of Mathlib -/

/-- the facets of a convex set `P` in `R⁴`: its exposed faces of dimension 3 -/
def Facets (P : Set (Fin 4 → ℝ)) : Set (Set (Fin 4 → ℝ)) :=
  {F | IsExposed ℝ P F ∧ finrank ℝ (vectorSpan ℝ F) = 3}

/-- `F` is a simplex: the convex hull of finitely many affinely independent points -/
def IsSimplex (F : Set (Fin 4 → ℝ)) : Prop :=
  ∃ T : Finset (Fin 4 → ℝ), AffineIndependent ℝ ((↑) : T → (Fin 4 → ℝ)) ∧ F = convexHull ℝ (T : Set (Fin 4 → ℝ))

/-- **Erickson's conjecture for 4-polytopes** (sets of points): `P` runs over the convex hulls of finite sets
with an inner point, and `n` is the number of its corners (extreme points). -/
def EricksonSets : Prop := ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ P : Set (Fin 4 → ℝ),
  (∃ S : Finset (Fin 4 → ℝ), P = convexHull ℝ (S : Set (Fin 4 → ℝ))) → (interior P).Nonempty →
  n0 ≤ (P.extremePoints ℝ).ncard →
  {F ∈ Facets P | ¬ IsSimplex F}.Finite ∧ ({F ∈ Facets P | ¬ IsSimplex F}.ncard : ℝ) ≤ ε * ((P.extremePoints ℝ).ncard : ℝ) ^ 2

/-! ## The same for cones in `R⁵` -/
abbrev Fm := V5 →ₗ[ℝ] ℝ

structure Pol (X : Finset V5) : Prop where
  half : ∃ f : Fm, ∀ x ∈ X, 0 < f x
  corner : ∀ x ∈ X, ∃ y : Fm, y x = 0 ∧ ∀ z ∈ X, z ≠ x → 0 < y z
  full : Submodule.span ℝ (X : Set V5) = ⊤

def Fac (X Q : Finset V5) : Prop :=
  ∃ y : Fm, (∀ x ∈ X, 0 ≤ y x) ∧ (∀ x, x ∈ Q ↔ x ∈ X ∧ y x = 0) ∧ finrank ℝ (Submodule.span ℝ (Q : Set V5)) = 4

/-- edges of the facet `Q` -/
def Ed (Q : Finset V5) (x y : V5) : Prop :=
  x ∈ Q ∧ y ∈ Q ∧ x ≠ y ∧ ∃ g : Fm, g x = 0 ∧ g y = 0 ∧ ∀ z ∈ Q, z ≠ x → z ≠ y → 0 < g z

lemma Ed.symm {Q x y} (h : Ed Q x y) : Ed Q y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, let ⟨g, a, b, c⟩ := h.2.2.2; ⟨g, b, a, fun z hz h1 h2 => c z hz h2 h1⟩⟩

lemma Fac.sub {X Q} (h : Fac X Q) : Q ⊆ X := fun x hx => by obtain ⟨y, _, h2, _⟩ := h; exact ((h2 x).mp hx).1

section
variable {X : Finset V5} (hX : Pol X)
include hX

/-- a form that is `≥ 0` on `X` and vanishes at the sum is zero -/
lemma Pol.sum_pos {y : Fm} (h0 : ∀ x ∈ X, 0 ≤ y x) (hy : y ≠ 0) : 0 < y (∑ x ∈ X, x) := by
  rw [map_sum]
  refine (sum_nonneg h0).lt_of_ne fun h => hy ?_
  have := (sum_eq_zero_iff_of_nonneg h0).mp h.symm
  exact LinearMap.ext_on hX.full fun x hx => by simpa using this x hx

/-- no corner is a combination of two others with coefficients `≥ 0` -/
lemma Pol.no_comb {x y z : V5} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (h1 : y ≠ x) (h2 : z ≠ x) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x = a • y + b • z) : False := by
  obtain ⟨f, hf⟩ := hX.half
  obtain ⟨g, g0, g1⟩ := hX.corner x hx
  have e := congrArg g h
  have e' := congrArg f h
  simp only [map_add, map_smul, smul_eq_mul, g0] at e e'
  have p1 := g1 y hy h1; have p2 := g1 z hz h2
  have q1 := mul_nonneg ha p1.le; have q2 := mul_nonneg hb p2.le
  have a0 : a = 0 := (mul_eq_zero.mp (by linarith : a * g y = 0)).resolve_right p1.ne'
  have b0 : b = 0 := (mul_eq_zero.mp (by linarith : b * g z = 0)).resolve_right p2.ne'
  have := hf x hx
  rw [e', a0, b0] at this; simp at this

/-- three different corners are linearly independent -/
lemma Pol.rel3 {x y z : V5} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) {a b c : ℝ}
    (h : a • x + b • y + c • z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨f, hf⟩ := hX.half
  -- one coefficient alone on its side
  have key : ∀ {x y z : V5}, x ∈ X → y ∈ X → z ∈ X → y ≠ x → z ≠ x → ∀ {a b c : ℝ}, a • x + b • y + c • z = 0 →
      0 < a → b ≤ 0 → c ≤ 0 → False := by
    intro x y z hx hy hz h1 h2 a b c h ha hb hc
    refine hX.no_comb hx hy hz h1 h2 (a := -b / a) (b := -c / a) (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le) ?_
    have h' : a • x = (-b) • y + (-c) • z := by
      have : a • x = (a • x + b • y + c • z) + ((-b) • y + (-c) • z) := by module
      rw [this, h, zero_add]
    have : x = a⁻¹ • (a • x) := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [this, h', smul_add, smul_smul, smul_smul]; congr 2 <;> ring
  have key' : ∀ {x y z : V5}, x ∈ X → y ∈ X → z ∈ X → y ≠ x → z ≠ x → ∀ {a b c : ℝ}, a • x + b • y + c • z = 0 →
      a < 0 → 0 ≤ b → 0 ≤ c → False := by
    intro x y z hx hy hz h1 h2 a b c h ha hb hc
    refine key hx hy hz h1 h2 (a := -a) (b := -b) (c := -c) ?_ (by linarith) (by linarith) (by linarith)
    have : (-a) • x + (-b) • y + (-c) • z = -(a • x + b • y + c • z) := by module
    rw [this, h, neg_zero]
  have ef : a * f x + b * f y + c * f z = 0 := by simpa using congrArg f h
  have px := hf x hx; have py := hf y hy; have pz := hf z hz
  have hy' : b • y + a • x + c • z = 0 := by rw [← h]; module
  have hz' : c • z + a • x + b • y = 0 := by rw [← h]; module
  have k1 : 0 < a → b ≤ 0 → c ≤ 0 → False := key hx hy hz h1.symm h2.symm h
  have k2 : 0 < b → a ≤ 0 → c ≤ 0 → False := key hy hx hz h1 h3.symm hy'
  have k3 : 0 < c → a ≤ 0 → b ≤ 0 → False := key hz hx hy h2 h3 hz'
  have m1 : a < 0 → 0 ≤ b → 0 ≤ c → False := key' hx hy hz h1.symm h2.symm h
  have m2 : b < 0 → 0 ≤ a → 0 ≤ c → False := key' hy hx hz h1 h3.symm hy'
  have m3 : c < 0 → 0 ≤ a → 0 ≤ b → False := key' hz hx hy h2 h3 hz'
  have n0 : ∀ {a b c : ℝ}, a * f x + b * f y + c * f z = 0 → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 < a + b + c → False := by
    intro a b c e ha hb hc h
    have q1 := mul_nonneg ha px.le; have q2 := mul_nonneg hb py.le; have q3 := mul_nonneg hc pz.le
    have a0 : a = 0 := (mul_eq_zero.mp (by linarith : a * f x = 0)).resolve_right px.ne'
    have b0 : b = 0 := (mul_eq_zero.mp (by linarith : b * f y = 0)).resolve_right py.ne'
    have c0 : c = 0 := (mul_eq_zero.mp (by linarith : c * f z = 0)).resolve_right pz.ne'
    linarith
  have n1 : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 < a + b + c → False := n0 ef
  have n2 : 0 ≤ -a → 0 ≤ -b → 0 ≤ -c → 0 < -a + -b + -c → False := n0 (by linarith)
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    rcases lt_trichotomy c 0 with hc | hc | hc
  all_goals first
    | exact ⟨ha, hb, hc⟩
    | exact (k1 (by linarith) (by linarith) (by linarith)).elim
    | exact (k2 (by linarith) (by linarith) (by linarith)).elim
    | exact (k3 (by linarith) (by linarith) (by linarith)).elim
    | exact (m1 (by linarith) (by linarith) (by linarith)).elim
    | exact (m2 (by linarith) (by linarith) (by linarith)).elim
    | exact (m3 (by linarith) (by linarith) (by linarith)).elim
    | exact (n1 (by linarith) (by linarith) (by linarith) (by linarith)).elim
    | exact (n2 (by linarith) (by linarith) (by linarith) (by linarith)).elim

lemma Pol.indep3 {x y z : V5} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  obtain ⟨a, b, c⟩ := hX.rel3 hx hy hz h1 h2 h3 (a := g 0) (b := g 1) (c := g 2) hg
  intro i; fin_cases i <;> assumption

/-- a facet inside another one is the same -/
lemma Fac.eq_of_sub {Q Q' : Finset V5} (h : Fac X Q) (h' : Fac X Q') (hs : Q ⊆ Q') : Q = Q' := by
  refine subset_antisymm hs fun x hx => ?_
  obtain ⟨y, _, h2, h3⟩ := h
  obtain ⟨y', _, h2', h3'⟩ := h'
  have e : Submodule.span ℝ (Q : Set V5) = Submodule.span ℝ (Q' : Set V5) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (by exact_mod_cast hs)) (by rw [h3, h3'])
  have hk : Submodule.span ℝ (Q : Set V5) ≤ LinearMap.ker y :=
    Submodule.span_le.mpr fun z hz => by simpa using ((h2 z).mp (by simpa using hz)).2
  have : x ∈ Submodule.span ℝ (Q : Set V5) := by rw [e]; exact Submodule.subset_span (by simpa using hx)
  exact (h2 x).mpr ⟨((h2' x).mp hx).1, by simpa using hk this⟩
end
end Shapes.Eri
