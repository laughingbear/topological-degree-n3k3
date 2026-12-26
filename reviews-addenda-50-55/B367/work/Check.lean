import Curve.Final
open Finset
namespace Shapes.Curve.B367

/-- 2 pieces of f, 2 of g, 2 hubs -/
noncomputable def K : Conf (Fin 2) (Fin 2) (Fin 2) where
  p := ![(9, 7, -1), (2, 5, -2)]
  q := ![(6, -5, -6), (2, -4, -4)]
  t := ![1/4, 2]
  h := ![7, -7]
  tpos := by intro x; fin_cases x <;> norm_num

def M : Finset (Fin 2 × Fin 2 × Fin 2) := {(0,0,0), (0,1,1), (1,0,1), (1,1,0)}

theorem signs : SignsPlus K := by
  refine ⟨(1, 0), (0, 1), by norm_num, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> norm_num [K]

theorem mem (m) (hm : m ∈ M) : Member K m := by
  simp only [M, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · refine ⟨(-239/168, 17/4), ?_, ?_, ?_, ?_⟩ <;> simp [Fin.forall_fin_two, K, ev] <;> norm_num
  · refine ⟨(-18/13, -20), ?_, ?_, ?_, ?_⟩ <;> simp [Fin.forall_fin_two, K, ev] <;> norm_num
  · refine ⟨(13/56, -3/4), ?_, ?_, ?_, ?_⟩ <;> simp [Fin.forall_fin_two, K, ev] <;> norm_num
  · refine ⟨(6/5, 7/4), ?_, ?_, ?_, ?_⟩ <;> simp [Fin.forall_fin_two, K, ev] <;> norm_num

/-- all hypotheses of Theorem4 hold together, with 4 members (the most that 2,2,2 allows) -/
theorem nonvacuous : SignsPlus K ∧ Family K M ∧ M.card = 4 :=
  ⟨signs, ⟨mem, by unfold M; decide⟩, by decide⟩

/-- a doubled function is never a member -/
theorem doubled {P Q X : Type} (K : Conf P Q X) (i i' : P) (h : i' ≠ i) (e : K.p i = K.p i') (j x) : ¬ Member K (i, j, x) := by
  rintro ⟨v, a, _⟩
  have := a i' h
  simp only [e] at this
  exact lt_irrefl _ this

/-! page style: finite SETS of functions and hubs, f and g as minima, signs through a linear isomorphism -/
def MemberS (P Q : Finset Aff) (X : Finset (ℝ × ℝ)) (hP : P.Nonempty) (hQ : Q.Nonempty) (m : Aff × Aff × (ℝ × ℝ)) : Prop :=
  m.1 ∈ P ∧ m.2.1 ∈ Q ∧ m.2.2 ∈ X ∧ ∃ v : ℝ × ℝ,
    let f := P.inf' hP (fun p => ev p v)
    let g := Q.inf' hQ (fun q => ev q v)
    f = ev m.1 v ∧ (∀ p ∈ P, p ≠ m.1 → f < ev p v) ∧ g = ev m.2.1 v ∧ (∀ q ∈ Q, q ≠ m.2.1 → g < ev q v) ∧
    f + m.2.2.1 * g - m.2.2.2 = 0 ∧ ∀ y ∈ X, y ≠ m.2.2 → f + y.1 * g - y.2 < 0

theorem page_form (P Q : Finset Aff) (X : Finset (ℝ × ℝ)) (hP : P.Nonempty) (hQ : Q.Nonempty) (ht : ∀ x ∈ X, 0 < x.1)
    (c : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))   -- new coordinates -> old point; gradient (lin part) in the new coordinates
    (sp : ∀ p ∈ P, 0 < p.1 * (c (1,0)).1 + p.2.1 * (c (1,0)).2 ∧ 0 < p.1 * (c (0,1)).1 + p.2.1 * (c (0,1)).2)
    (sq : ∀ q ∈ Q, 0 < q.1 * (c (1,0)).1 + q.2.1 * (c (1,0)).2 ∧ q.1 * (c (0,1)).1 + q.2.1 * (c (0,1)).2 < 0)
    (M : Set (Aff × Aff × (ℝ × ℝ))) (hM : ∀ m ∈ M, MemberS P Q X hP hQ m)
    (hF : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → ¬ (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∧ ¬ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∧ ¬ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2)) :
    M.Finite ∧ (M.ncard : ℝ) ≤ 2 * X.card + 27 * Real.sqrt (P.card * Q.card * X.card) := by
  classical
  have fin : M.Finite := (P ×ˢ Q ×ˢ X).finite_toSet.subset fun m hm => by
    obtain ⟨a, b, d, _⟩ := hM m hm; simp [a, b, d]
  refine ⟨fin, ?_⟩
  let K : Conf P Q X := ⟨fun i => i.1, fun j => j.1, fun x => x.1.1, fun x => x.1.2, fun x => ht _ x.2⟩
  let φ : P × Q × X → Aff × Aff × (ℝ × ℝ) := fun m => (m.1.1, m.2.1.1, m.2.2.1)
  have φi : Function.Injective φ := by
    rintro ⟨⟨a, _⟩, ⟨b, _⟩, ⟨d, _⟩⟩ ⟨⟨a', _⟩, ⟨b', _⟩, ⟨d', _⟩⟩ h
    simp only [φ, Prod.mk.injEq] at h ⊢
    exact ⟨Subtype.ext h.1, Subtype.ext h.2.1, Subtype.ext h.2.2⟩
  let N : Finset (P × Q × X) := univ.filter fun m => φ m ∈ M
  have im : M = ↑(N.image φ) := by
    ext m
    simp only [coe_image, Set.mem_image, mem_coe, N, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨a, b, d, _⟩ := hM m h
      exact ⟨(⟨m.1, a⟩, ⟨m.2.1, b⟩, ⟨m.2.2, d⟩), h, rfl⟩
    · rintro ⟨x, h, rfl⟩; exact h
  have hc : M.ncard = N.card := by rw [im, Set.ncard_coe_finset, card_image_of_injective _ φi]
  have S : SignsPlus K := by
    refine ⟨c (1,0), c (0,1), ?_, fun i => sp _ i.2, fun j => sq _ j.2⟩
    intro h0
    -- a zero determinant gives a nonzero kernel vector
    set u := c (1,0); set w := c (0,1)
    have k1 : c (w.2, -u.2) = 0 := by
      have : ((w.2, -u.2) : ℝ × ℝ) = w.2 • (1,0) + (-u.2) • (0,1) := by simp
      rw [this, map_add, map_smul, map_smul]
      ext <;> simp [u, w] at * <;> linarith
    have k2 : c (w.1, -u.1) = 0 := by
      have : ((w.1, -u.1) : ℝ × ℝ) = w.1 • (1,0) + (-u.1) • (0,1) := by simp
      rw [this, map_add, map_smul, map_smul]
      ext <;> simp [u, w] at * <;> linarith
    have e1 := (map_eq_zero_iff c c.injective).mp k1
    have e2 := (map_eq_zero_iff c c.injective).mp k2
    simp only [Prod.mk_eq_zero, neg_eq_zero] at e1 e2
    have : c (1,0) = 0 := Prod.ext e2.2 e1.2
    have := (map_eq_zero_iff c c.injective).mp this
    simp at this
  have key := theorem4 P Q X K N S ⟨fun m hm => ?_, fun m hm m' hm' hne => ?_⟩
  · rw [hc]; simpa using key
  · obtain ⟨_, _, _, v, a, b, d, e, f, g⟩ := hM _ (mem_filter.mp hm).2
    refine ⟨v, fun i hi => ?_, fun j hj => ?_, ?_, fun y hy => ?_⟩
    · have := b i.1 i.2 fun h => hi (Subtype.ext h)
      rwa [a] at this
    · have := e j.1 j.2 fun h => hj (Subtype.ext h)
      rwa [d] at this
    · rw [a, d] at f; exact f
    · have := g y.1 y.2 fun h => hy (Subtype.ext h)
      rw [a, d] at this; exact this
  · obtain ⟨a, b, d⟩ := hF _ (mem_filter.mp hm).2 _ (mem_filter.mp hm').2 fun h => hne (φi h)
    exact ⟨fun h => a ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩, fun h => b ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩, fun h => d ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩⟩

example : Theorem4 := theorem4
example : Theorem4n := theorem4n
end Shapes.Curve.B367
#print axioms Shapes.Curve.B367.nonvacuous
#print axioms Shapes.Curve.B367.page_form
#print axioms Shapes.Curve.B367.doubled
