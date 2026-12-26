import LeanShapes.Reduction

/-!
# Checks that the definitions mean the right thing
* The points `(1, i, i², i³, i⁴)`, `i < n`, form a configuration for every `n` (the corners of the cyclic shape).
* `{i, i+1, j}` is a triangle of it.
* `{0, 2, 4}` is NOT a triangle of the configuration of 6 such points (so "face" is a real condition).
* `L n ≥ 1` for `n ≥ 3`, and `lam2 O₁ O₂ n ≥ 1` for all neighbourhoods and `n ≥ 3` (so (2C) is not empty talk).
-/
open Finset Filter Topology

namespace Shapes

/-- The point `(1, i, i², i³, i⁴)`. -/
def mc (i : ℕ) : V5 := fun k => (i : ℝ) ^ (k : ℕ)

/-- The first `n` points of the moment curve. -/
noncomputable def cyc (n : ℕ) : Finset V5 := (range n).image mc

lemma mc_inj : Function.Injective mc := fun i j h => by
  have := congrFun h 1
  simpa [mc] using this

lemma mc_indep5 (S : Finset ℕ) (h : S.card = 5) : LinearIndepOn ℝ mc (S : Set ℕ) := by
  have e := S.orderIsoOfFin h
  have hd : (Matrix.vandermonde fun k : Fin 5 => ((e k : ℕ) : ℝ)).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    have : (e a : ℕ) = e b := by simpa using hab
    exact e.injective (Subtype.ext this)
  have h1 := Matrix.linearIndependent_rows_of_det_ne_zero hd
  have h2 : LinearIndependent ℝ fun k : Fin 5 => mc (e k) := h1
  exact (linearIndependent_equiv e.toEquiv).mp h2

/-- A linear function on 5-space read as a polynomial of degree 4. -/
def polyForm (c : Fin 5 → ℝ) : V5 →ₗ[ℝ] ℝ := ∑ k, c k • LinearMap.proj k

lemma polyForm_mc (c : Fin 5 → ℝ) (i : ℕ) :
    polyForm c (mc i) = c 0 + c 1 * i + c 2 * i ^ 2 + c 3 * i ^ 3 + c 4 * i ^ 4 := by
  simp [polyForm, mc, Fin.sum_univ_succ]; ring

theorem cyc_config (n : ℕ) : Config (cyc n) := by
  constructor
  · intro S hS h5
    obtain ⟨S', _, rfl⟩ := Finset.subset_image_iff.mp hS
    rw [card_image_of_injective _ mc_inj] at h5
    obtain ⟨S5, h1, h2⟩ := Infinite.exists_superset_card_eq S' 5 h5
    have := ((mc_indep5 S5 h2).mono (by exact_mod_cast h1 : (S' : Set ℕ) ⊆ S5)).id_image
    simpa using this
  · refine ⟨polyForm ![1, 0, 0, 0, 0], fun x hx => ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [polyForm_mc]; simp

theorem cyc_card (n : ℕ) : (cyc n).card = n := by
  rw [cyc, card_image_of_injective _ mc_inj, card_range]

/-- `{i, i+1, j}` is a triangle of the cyclic shape. -/
theorem cyc_face {n i j : ℕ} (hi : i + 1 < n) (hj : j < n) (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    IsFace (cyc n) {mc i, mc (i + 1), mc j} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_range.mpr (by omega))
  · rw [card_eq_three]
    exact ⟨_, _, _, mc_inj.ne (by omega), mc_inj.ne h1.symm, mc_inj.ne h2.symm, rfl⟩
  · -- the polynomial (s-i)(s-i-1)(s-j)^2
    let a : ℝ := i
    let b : ℝ := j
    refine ⟨polyForm ![a * (a + 1) * b ^ 2, -(2 * a + 1) * b ^ 2 - 2 * b * (a * (a + 1)),
      b ^ 2 + 2 * b * (2 * a + 1) + a * (a + 1), -(2 * a + 1) - 2 * b, 1], ?_, ?_⟩
    all_goals
      have hp : ∀ s : ℕ, polyForm ![a * (a + 1) * b ^ 2, -(2 * a + 1) * b ^ 2 - 2 * b * (a * (a + 1)),
        b ^ 2 + 2 * b * (2 * a + 1) + a * (a + 1), -(2 * a + 1) - 2 * b, 1] (mc s)
          = ((s : ℝ) - a) * (s - (a + 1)) * (s - b) ^ 2 := by
        intro s; rw [polyForm_mc]; simp; ring
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> rw [hp] <;> simp [a, b]
    · intro x hx hx'
      obtain ⟨s, _, rfl⟩ := mem_image.mp hx
      simp only [mem_insert, mem_singleton, mc_inj.eq_iff, not_or] at hx'
      rw [hp]
      have hb : 0 < ((s : ℝ) - b) ^ 2 := by
        have : (s : ℝ) - b ≠ 0 := sub_ne_zero.mpr (by simp only [b]; exact_mod_cast hx'.2.2)
        positivity
      refine mul_pos ?_ hb
      rcases lt_or_ge s i with h | h
      · have : (s : ℝ) < i := by exact_mod_cast h
        exact mul_pos_of_neg_of_neg (by simp only [a]; linarith) (by simp only [a]; linarith)
      · have : (i + 1 : ℝ) < s := by
          have : i + 1 < s := by omega
          exact_mod_cast this
        exact mul_pos (by simp only [a]; linarith) (by simp only [a]; linarith)

/-- Not every triple is a triangle: `{0, 2, 4}` is not one in the cyclic shape with 6 corners. -/
theorem cyc_not_face : ¬ IsFace (cyc 6) {mc 0, mc 2, mc 4} := by
  rintro ⟨_, _, y, h0, h1⟩
  have z0 := h0 (mc 0) (by simp)
  have z2 := h0 (mc 2) (by simp)
  have z4 := h0 (mc 4) (by simp)
  have pos : ∀ s, s < 6 → s ≠ 0 → s ≠ 2 → s ≠ 4 → 0 < y (mc s) := fun s h a b c =>
    h1 _ (mem_image_of_mem _ (mem_range.mpr h)) (by simp [mc_inj.eq_iff, a, b, c])
  have p1 := pos 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p3 := pos 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p5 := pos 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the fifth difference of a polynomial of degree 4 vanishes
  have rel : mc 5 - (5 : ℝ) • mc 4 + (10 : ℝ) • mc 3 - (10 : ℝ) • mc 2 + (5 : ℝ) • mc 1 - mc 0 = 0 := by
    funext k; fin_cases k <;> simp [mc] <;> norm_num
  have := congrArg y rel
  simp only [map_sub, map_add, map_smul, smul_eq_mul, map_zero, z0, z2, z4] at this
  linarith

/-- `n` can be reached: there are configurations of every size with a triangle. -/
theorem one_le_L {n : ℕ} (hn : 3 ≤ n) : 1 ≤ L n := by
  have hf := cyc_face (n := n) (i := 0) (j := 2) (by omega) (by omega) (by omega) (by omega)
  have : LinFam (cyc n) {{mc 0, mc (0 + 1), mc 2}} :=
    ⟨fun t ht => by rw [mem_singleton.mp ht]; exact hf, fun t ht t' ht' h => by
      rw [mem_singleton.mp ht, mem_singleton.mp ht'] at h; exact absurd rfl h⟩
  simpa using this.card_le_L (cyc_config n) (cyc_card n).le

/-- However small the two neighbourhoods are, a triangle with two corners near `e1` and one near `e2` exists. -/
theorem one_le_lam2 {O₁ O₂ : Set V5} (h1 : O₁ ∈ 𝓝 e1) (h2 : O₂ ∈ 𝓝 e2) {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ lam2 O₁ O₂ n := by
  obtain ⟨r, hr, hO⟩ := nhds_box h1
  let a : V5 := ![1, 0, r / 2, 0, 0]
  have ha : a ∈ O₁ := hO _ fun i => by
    have : |r / 2| < r := by rw [abs_of_pos (by positivity)]; linarith
    fin_cases i <;> simp [a, e1, hr, this]
  have li : LinearIndependent ℝ ![e1, a, e2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have g0 := congrFun hg 0
    have g1 := congrFun hg 1
    have g2 := congrFun hg 2
    simp [Fin.sum_univ_succ, e1, e2, a, hr.ne'] at g0 g1 g2
    intro i; fin_cases i <;> simp_all
  have inj := li.injective
  have n1 : e1 ≠ a := fun h => absurd (inj (a₁ := 0) (a₂ := 1) h) (by decide)
  have n2 : e1 ≠ e2 := fun h => absurd (inj (a₁ := 0) (a₂ := 2) h) (by decide)
  have n3 : a ≠ e2 := fun h => absurd (inj (a₁ := 1) (a₂ := 2) h) (by decide)
  have hset : ({e1, a} : Finset V5) ∪ {e2} = {e1, a, e2} := by ext; simp
  have hcard : ({e1, a, e2} : Finset V5).card = 3 := card_eq_three.mpr ⟨_, _, _, n1, n2, n3, rfl⟩
  have hX : Config ({e1, a} ∪ {e2}) := by
    rw [hset]
    constructor
    · intro S hS _
      have : LinearIndepOn ℝ id (Set.range ![e1, a, e2]) := li.linearIndepOn_id
      refine this.mono fun x hx => ?_
      have := hS hx
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · refine ⟨polyForm ![1, 1, 0, 0, 0], fun x hx => ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [polyForm, Fin.sum_univ_succ, e1, a, e2]
  refine le_csSup (bddAbove_famSizes2 _ _ n) ⟨{e1, a}, {e2}, {{e1, a, e2}}, hX, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, by simp⟩
  · rw [hset, hcard]; exact hn
  · intro x hx
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    exacts [mem_of_mem_nhds h1, ha]
  · intro x hx
    rw [coe_singleton, Set.mem_singleton_iff] at hx
    rw [hx]; exact mem_of_mem_nhds h2
  · intro t ht
    rw [mem_singleton.mp ht, hset]
    exact ⟨subset_rfl, hcard, 0, by simp, fun x hx hx' => absurd hx hx'⟩
  · intro t ht t' ht' h
    rw [mem_singleton.mp ht, mem_singleton.mp ht'] at h; exact absurd rfl h
  · intro t ht
    exact ⟨e1, by simp, a, by simp, e2, by simp, mem_singleton.mp ht⟩

end Shapes
