import StraightSph.Rays
open Finset TwoPolygons Straight

-- statements restated by hand, checked to be the same by `Iff.rfl`
example : OneSet ↔ ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∃ x : Fin n → (Fin 4 → ℝ), Function.Injective x ∧
    ∃ F : Finset (Finset (Finset (Fin n))),
      (∀ A ∈ F, StraightSphere (A.image fun T => T.image x) ∧ corners A = univ) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ ∃ σ : Equiv.Perm (Fin n), B = A.image fun T => T.image σ) ∧
      (2 : ℝ) ^ ((3 / 64 - ε) * (n : ℝ) ^ 2) ≤ (F.card : ℝ) := Iff.rfl

/-- the empty family of cones is no straight sphere -/
theorem no_empty : ¬ StraightSphere ∅ := fun h => by
  obtain ⟨T, hT, _⟩ := h.cover 0
  simp at hT

/-- a corner that lies in the cone over a tetrahedron is a corner of that tetrahedron -/
theorem corner_mem {K : Finset (Finset V4)} (h : StraightSphere K) {T : Finset V4} (hT : T ∈ K) {v : V4}
    (hv : v ∈ corners K) (hc : v ∈ cone T) : v ∈ T := by
  classical
  obtain ⟨U, hU, hvU⟩ := mem_biUnion.mp hv
  change v ∈ U at hvU
  have m : v ∈ cone U ∩ cone T := ⟨cone_of (fun x => if x = v then 1 else 0)
    (fun x _ => by (try dsimp only); split_ifs <;> norm_num) (by simp [ite_smul, hvU]), hc⟩
  rw [h.face U hU T hT] at m
  obtain ⟨g, _, e⟩ := m
  by_contra q
  have e1 : ∑ x ∈ U, (if x = v then (1 : ℝ) else 0) • x = ∑ x ∈ U, (if x ∈ T then g x else 0) • x := by
    trans v
    · simp [ite_smul, hvU]
    · rw [e]; simp only [ite_smul, zero_smul]; rw [← sum_filter, filter_mem_eq_inter]
  have := ind_uniq (h.indep U hU) e1 v hvU
  simp [q] at this

/-- two fillings on the same corners that have the same CONES (as sets of vectors) are equal: none is counted twice -/
theorem not_twice {K K' : Finset (Finset V4)} (h : StraightSphere K) (h' : StraightSphere K') (e : corners K = corners K')
    (c : ∀ T ∈ K, ∃ T' ∈ K', cone T = cone T') : K ⊆ K' := by
  classical
  intro T hT
  obtain ⟨T', hT', q⟩ := c T hT
  have sub : T ⊆ T' := fun v hv => by
    have hvK : v ∈ corners K := mem_biUnion.mpr ⟨T, hT, hv⟩
    refine corner_mem h' hT' (e ▸ hvK) (q ▸ ?_)
    exact cone_of (fun x => if x = v then 1 else 0) (fun x _ => by (try dsimp only); split_ifs <;> norm_num) (by simp [ite_smul, hv])
  exact (eq_of_subset_of_card_le sub (by rw [h.card4 T hT, h'.card4 T' hT'])) ▸ hT'

/-- a concrete case: one vector set, more than 2^(n²/32) fillings -/
theorem concrete : ∃ n0 : ℕ, ∀ n ≥ n0, ∃ X : Finset V4, X.card = n ∧ ∃ 𝒦 : Finset (Finset (Finset V4)),
    (∀ K ∈ 𝒦, StraightSphere K ∧ corners K = X) ∧ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 32) ≤ 𝒦.card := by
  obtain ⟨n0, h⟩ := oneSetFillings (1 / 64) (by norm_num)
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨X, h1, _, _, 𝒦, h2, h3⟩ := h n hn
  refine ⟨X, h1, 𝒦, h2, le_trans (le_of_eq ?_) h3⟩
  congr 1; ring

/-- P902 2(a): the border `G` does not depend on the switches -/
theorem G_same (S : Par) (s s' : Finset (ℕ × ℕ)) (hs : s ⊆ Free S.n) (hs' : s' ⊆ Free S.n) : (rule3 S s hs).G = (rule3 S s' hs').G := by
  have hn := S.hn
  have r : ∀ j, st3 s j (S.n - 1) = st3 s' j (S.n - 1) := fun j => by
    have a : (j, S.n - 1) ∉ s := fun q => by have := mem_Free.mp (hs q); omega
    have b : (j, S.n - 1) ∉ s' := fun q => by have := mem_Free.mp (hs' q); omega
    simp only [st3, a, b]
  have t : ∀ k, st3 s (S.n - 1) k = st3 s' (S.n - 1) k := fun k => by
    have a : (S.n - 1, k) ∉ s := fun q => by have := mem_Free.mp (hs q); omega
    have b : (S.n - 1, k) ∉ s' := fun q => by have := mem_Free.mp (hs' q); omega
    simp only [st3, a, b]
  have r' : ∀ j, (rule3 S s hs).st j (S.n - 1) = (rule3 S s' hs').st j (S.n - 1) := r
  have t' : ∀ k, (rule3 S s hs).st (S.n - 1) k = (rule3 S s' hs').st (S.n - 1) k := t
  simp only [Rule.G, Rule.gR, Rule.gT, Rule.nr, Rule.nt, Rule.nx, Rule.pv, r', t']
  congr! <;> (funext a b; congr)

/-- for P902 2(b): the linear form `w + x` is positive on all corners except the closing one, so no moving of the `A i` is needed -/
theorem half (S : Par) (i : ℤ) (j k : ℕ) : 0 < S.A i 0 + S.A i 2 ∧ 0 < S.B j 0 + S.B j 2 ∧ 0 < S.C k 0 + S.C k 2 ∧ 0 < S.p 0 + S.p 2 ∧ S.o 0 + S.o 2 < 0 := by
  have := pow_pos S.q0 (2 * k + 2); have := pow_pos S.q0 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Par.A, Par.B, Par.C, Par.p, Par.o] <;> linarith

#print axioms half
#print axioms Straight.p822
#print axioms Straight.oneSet
#print axioms Straight.oneSetFillings
#print axioms not_twice
#print axioms G_same
