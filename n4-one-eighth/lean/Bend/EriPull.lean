import Bend.EriEdge
import TwoPolygons.Main
/-! # Pulling the corners in an order, and moving to general position -/
open Finset Module Filter Topology
open TwoPolygons (D D_eq)
namespace Shapes.Eri

lemma li_form {n : ℕ} {v : Fin n → V5} (h : LinearIndependent ℝ v) (c : Fin n → ℝ) : ∃ f : Fm, ∀ i, f (v i) = c i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Basis.span h).constr ℝ c)
  refine ⟨g, fun i => ?_⟩
  have := congrArg (fun l => l (Basis.span h i)) hg
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Basis.constr_basis] at this
  rwa [Basis.span_apply] at this

/-- the moment curve -/
def mc (i : ℕ) : V5 := fun k => (i : ℝ) ^ (k : ℕ)

/-- after a small move along the moment curve five different corners are independent -/
lemma ev_indep (p : Fin 5 → V5) {i : Fin 5 → ℕ} (hi : Function.Injective i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, LinearIndependent ℝ (fun k => p k + t • mc (i k)) := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.vandermonde fun k => (i k : ℝ)
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of p
  let P : Polynomial ℝ := Matrix.det ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C + B.map Polynomial.C)
  have hP : P ≠ 0 := fun h => by
    have h1 := Polynomial.coeff_det_X_add_C_card A B
    rw [show Matrix.det ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C + B.map Polynomial.C) = 0 from h, Polynomial.coeff_zero] at h1
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (fun a b e => hi (by exact_mod_cast e)) h1.symm
  have hev : ∀ t : ℝ, P.eval t = Matrix.det (Matrix.of fun k => p k + t • mc (i k)) := by
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp [A, B, Matrix.vandermonde, mc, add_comm]
  have hfin : ((P.roots.toFinset.erase 0 : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 (0 : ℝ) :=
    (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hfin, self_mem_nhdsWithin] with t h1 h2
  have ht : (t : ℝ) ≠ 0 := ne_of_gt h2
  have hne : P.eval t ≠ 0 := fun h => h1 (by simp [ht, hP, h])
  rw [hev] at hne
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))

/-- strict faces with independent corners stay strict faces under a small move -/
lemma ev_face {X : Finset V5} (p m : V5 → V5) {a b c : V5} (hi : LinearIndependent ℝ ![p a, p b, p c]) {l : Fm}
    (la : l (p a) = 0) (lb : l (p b) = 0) (lc : l (p c) = 0) (hl : ∀ u ∈ X, u ≠ a → u ≠ b → u ≠ c → 0 < l (p u)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ l' : Fm, l' (p a + t • m a) = 0 ∧ l' (p b + t • m b) = 0 ∧ l' (p c + t • m c) = 0 ∧
      ∀ u ∈ X, u ≠ a → u ≠ b → u ≠ c → 0 < l' (p u + t • m u) := by
  obtain ⟨A1, h1⟩ := li_form hi ![1, 0, 0]
  obtain ⟨A2, h2⟩ := li_form hi ![0, 1, 0]
  obtain ⟨A3, h3⟩ := li_form hi ![0, 0, 1]
  have a1 : A1 (p a) = 1 := h1 0
  have a2 : A1 (p b) = 0 := h1 1
  have a3 : A1 (p c) = 0 := h1 2
  have b1 : A2 (p a) = 0 := h2 0
  have b2 : A2 (p b) = 1 := h2 1
  have b3 : A2 (p c) = 0 := h2 2
  have c1 : A3 (p a) = 0 := h3 0
  have c2 : A3 (p b) = 0 := h3 1
  have c3 : A3 (p c) = 1 := h3 2
  let φ : V5 → (Fin 4 → ℝ) := fun z => ![l z, A1 z, A2 z, A3 z]
  let q : V5 → ℝ → V5 := fun u t => p u + t • m u
  let G : ℝ → Fm := fun t =>
    { toFun := fun z => D (φ z) (φ (q a t)) (φ (q b t)) (φ (q c t))
      map_add' := fun x y => by simp only [D_eq, φ, map_add, Matrix.cons_val]; ring
      map_smul' := fun r x => by simp only [D_eq, φ, map_smul, smul_eq_mul, Matrix.cons_val, RingHom.id_apply]; ring }
  have hG : ∀ t z, G t z = D (φ z) (φ (q a t)) (φ (q b t)) (φ (q c t)) := fun t z => rfl
  have hc : ∀ u, Continuous fun t => G t (q u t) := fun u => by
    simp only [hG, D_eq, φ, q, map_add, map_smul, smul_eq_mul, Matrix.cons_val]; fun_prop
  have h0 : ∀ u, G 0 (q u 0) = l (p u) := fun u => by
    simp only [hG, D_eq, φ, q, zero_smul, add_zero, Matrix.cons_val, a1, a2, a3, b1, b2, b3, c1, c2, c3, la, lb, lc]; ring
  have : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ X, u ≠ a → u ≠ b → u ≠ c → 0 < G t (q u t) := by
    refine (Finset.eventually_all X).mpr fun u hu => ?_
    by_cases h : u ≠ a ∧ u ≠ b ∧ u ≠ c
    · have := (hc u).continuousAt.eventually_const_lt (show 0 < G 0 (q u 0) by rw [h0]; exact hl u hu h.1 h.2.1 h.2.2)
      filter_upwards [this] with t ht _ _ _ using ht
    · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  filter_upwards [this] with t ht
  refine ⟨G t, ?_, ?_, ?_, ht⟩
  · show G t (q a t) = 0
    simp only [hG, D_eq]; ring
  · show G t (q b t) = 0
    simp only [hG, D_eq]; ring
  · show G t (q c t) = 0
    simp only [hG, D_eq]; ring

/-- **Moving to general position.** -/
lemma general_position {X : Finset V5} (h5 : 5 ≤ X.card) (p : V5 → V5) (half : ∃ f : Fm, ∀ x ∈ X, 0 < f (p x))
    (T : Finset (V5 × V5 × V5)) (hT : ∀ t ∈ T, t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.2.2 ∈ X ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      LinearIndependent ℝ ![p t.1, p t.2.1, p t.2.2] ∧
      ∃ l : Fm, l (p t.1) = 0 ∧ l (p t.2.1) = 0 ∧ l (p t.2.2) = 0 ∧ ∀ u ∈ X, u ≠ t.1 → u ≠ t.2.1 → u ≠ t.2.2 → 0 < l (p u)) :
    ∃ φ : V5 → V5, Set.InjOn φ X ∧ Config (X.image φ) ∧ ∀ t ∈ T, IsFace (X.image φ) {φ t.1, φ t.2.1, φ t.2.2} := by
  classical
  obtain ⟨i, hi⟩ := Set.countable_iff_exists_injOn.mp X.finite_toSet.countable
  obtain ⟨f, hf⟩ := half
  have e1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ X, 0 < f (p x + t • mc (i x)) := by
    refine (Finset.eventually_all X).mpr fun x hx => ?_
    have hc : Continuous fun t : ℝ => f (p x + t • mc (i x)) := by
      simp only [map_add, map_smul, smul_eq_mul]; fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa using hf x hx)
  have e2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ τ ∈ T, ∃ l : Fm, l (p τ.1 + t • mc (i τ.1)) = 0 ∧ l (p τ.2.1 + t • mc (i τ.2.1)) = 0 ∧
      l (p τ.2.2 + t • mc (i τ.2.2)) = 0 ∧ ∀ u ∈ X, u ≠ τ.1 → u ≠ τ.2.1 → u ≠ τ.2.2 → 0 < l (p u + t • mc (i u)) := by
    refine (Finset.eventually_all T).mpr fun τ hτ => ?_
    obtain ⟨_, _, _, _, _, _, hli, l, l1, l2, l3, l4⟩ := hT τ hτ
    exact ev_face p (fun u => mc (i u)) hli l1 l2 l3 l4
  have e3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v : Fin 5 → X, Function.Injective v → LinearIndependent ℝ (fun k => p (v k) + t • mc (i (v k))) := by
    refine eventually_all.mpr fun v => ?_
    by_cases hv : Function.Injective v
    · filter_upwards [ev_indep (fun k => p (v k)) (i := fun k => i (v k)) (fun a b e => hv (Subtype.ext (hi (v a).2 (v b).2 e)))] with t ht _
      exact ht
    · exact Eventually.of_forall fun t h => absurd h hv
  obtain ⟨t, h1, h2, h3⟩ := ((e1.filter_mono nhdsWithin_le_nhds).and ((e2.filter_mono nhdsWithin_le_nhds).and e3)).exists
  let φ : V5 → V5 := fun u => p u + t • mc (i u)
  have five : ∀ S ⊆ X, S.card = 5 → Set.InjOn φ S ∧ LinearIndepOn ℝ id ((S.image φ : Finset V5) : Set V5) := by
    intro S hS hc
    let e := S.equivFinOfCardEq hc
    have hli := h3 (fun k => ⟨(e.symm k : V5), hS (e.symm k).2⟩) (fun a b h => by
      have := congrArg (fun z : X => (z : V5)) h
      exact e.symm.injective (Subtype.ext this))
    have hli' : LinearIndependent ℝ (fun k => φ (e.symm k)) := hli
    constructor
    · intro a ha b hb hab
      have := hli'.injective (a₁ := e ⟨a, ha⟩) (a₂ := e ⟨b, hb⟩) (by simpa using hab)
      simpa using this
    · have hr : ((S.image φ : Finset V5) : Set V5) = Set.range fun k => φ (e.symm k) := by
        ext z
        simp only [coe_image, Set.mem_image, mem_coe, Set.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨e ⟨a, ha⟩, by simp⟩
        · rintro ⟨k, rfl⟩; exact ⟨_, (e.symm k).2, rfl⟩
      rw [hr]
      exact hli'.linearIndepOn_id
  have inj : Set.InjOn φ X := by
    intro a ha b hb hab
    obtain ⟨S, h1, h2, h3⟩ := exists_subsuperset_card_eq (s := {a, b}) (t := X) (n := 5)
      (by intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl); exacts [ha, hb]) (card_le_two.trans (by norm_num)) h5
    exact (five S h2 h3).1 (h1 (by simp)) (h1 (by simp)) hab
  refine ⟨φ, inj, ⟨fun S hS hc => ?_, f, fun x hx => ?_⟩, fun τ hτ => ?_⟩
  · obtain ⟨S', hS', rfl⟩ := subset_image_iff.mp hS
    have hS2 : S' ⊆ X := by exact_mod_cast hS'
    rw [card_image_of_injOn (inj.mono hS')] at hc
    obtain ⟨S'', h1, h2, h3⟩ := exists_subsuperset_card_eq hS2 hc h5
    exact (five S'' h2 h3).2.mono (by exact_mod_cast image_subset_image h1)
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact h1 u hu
  · obtain ⟨a1, a2, a3, a4, a5, a6, _⟩ := hT τ hτ
    obtain ⟨l, l1, l2, l3, l4⟩ := h2 τ hτ
    refine ⟨?_, ?_, l, ?_, ?_⟩
    · intro z; simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl)
      exacts [mem_image_of_mem _ a1, mem_image_of_mem _ a2, mem_image_of_mem _ a3]
    · exact card_eq_three.mpr ⟨_, _, _, fun h => a4 (inj a1 a2 h), fun h => a5 (inj a1 a3 h), fun h => a6 (inj a2 a3 h), rfl⟩
    · intro z; simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl)
      exacts [l1, l2, l3]
    · intro z hz hn
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      simp only [mem_insert, mem_singleton, not_or] at hn
      exact l4 u hu (fun h => hn.1 (h ▸ rfl)) (fun h => hn.2.1 (h ▸ rfl)) (fun h => hn.2.2 (h ▸ rfl))
end Shapes.Eri
