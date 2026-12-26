import MThree.M3
open Finset
open scoped Pointwise
namespace B369
open Shapes.MThree

/-- Freiman as published, only for K ≥ 1 (own wording: Theorem 7.11 with 0 ≤ l_i < L_i, L_i ≥ 1) -/
def PubFreiman : Prop := ∀ K : ℝ, 1 ≤ K → ∃ (d0 : ℕ) (f : ℝ), ∀ A : Finset ℤ, A.Nonempty → ((A + A).card : ℝ) ≤ K * A.card →
  ∃ d ≤ d0, ∃ (x0 : ℤ) (v : Fin d → ℤ) (L : Fin d → ℕ), (∀ i, 1 ≤ L i) ∧
    (∀ a ∈ A, ∃ l : Fin d → ℤ, (∀ i, 0 ≤ l i ∧ l i < L i) ∧ a = x0 + ∑ i, l i * v i) ∧ ((∏ i, L i : ℕ) : ℝ) ≤ f * A.card

/-- finite form as published, only for d ≥ 1, k ≥ 1, δ ≤ 1, N ≥ 1 -/
def PubFK : Prop := ∀ (d k : ℕ) (v : Fin k → Fin d → ℤ) (δ : ℝ), 1 ≤ d → 1 ≤ k → 0 < δ → δ ≤ 1 → ∃ N0 : ℕ, ∀ N ≥ N0, 1 ≤ N →
  ∀ A : Finset (Fin d → ℤ), (∀ x ∈ A, ∀ i, 1 ≤ x i ∧ x i ≤ N) → δ * (N : ℝ) ^ d ≤ A.card →
  ∃ (a : Fin d → ℤ) (t : ℤ), 0 < t ∧ ∀ j, a + t • v j ∈ A

theorem small_K {K : ℝ} (hK : K < 1) {A : Finset ℤ} (h : A.Nonempty) : ¬ ((A + A).card : ℝ) ≤ K * A.card := fun hh => by
  have h1 : (A.card : ℝ) ≤ (A + A).card := by exact_mod_cast card_le_card_add_right h
  have h2 : (0 : ℝ) < A.card := by exact_mod_cast h.card_pos
  nlinarith

theorem freiman_of_pub (H : PubFreiman) : FreimanZ := fun K => by
  by_cases hK : 1 ≤ K
  · obtain ⟨D, C, h⟩ := H K hK
    refine ⟨D, C, fun A hA hs => ?_⟩
    obtain ⟨d, hd, x0, v, L, _, h2, h3⟩ := h A hA hs
    refine ⟨d, hd, x0, v, L, fun a ha => ?_, h3⟩
    obtain ⟨l, l1, l2⟩ := h2 a ha
    refine ⟨fun i => (l i).toNat, fun i => by have := l1 i; show (l i).toNat < L i; omega, ?_⟩
    rw [l2]; congr 1
    exact sum_congr rfl fun i _ => by rw [Int.toNat_of_nonneg (l1 i).1]
  · exact ⟨0, 0, fun A hA hs => absurd hs (small_K (not_le.mp hK) hA)⟩

theorem box_card {d N : ℕ} {A : Finset (Fin d → ℤ)} (hA : ∀ x ∈ A, ∀ i, 1 ≤ x i ∧ x i ≤ N) : A.card ≤ N ^ d := by
  have : A ⊆ Fintype.piFinset fun _ : Fin d => Finset.Icc (1 : ℤ) N := fun x hx => by
    rw [Fintype.mem_piFinset]; exact fun i => Finset.mem_Icc.mpr (hA x hx i)
  have := card_le_card this
  simpa using this

theorem fk_of_pub (H : PubFK) : FurstenbergKatznelson := fun d k v δ hδ => by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun _ _ _ _ _ => ⟨0, 1, one_pos, fun j => j.elim0⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun N _ A _ h => ?_⟩
    have : (0 : ℝ) < A.card := by simp at h; linarith
    obtain ⟨x, hx⟩ := card_pos.mp (by exact_mod_cast this : 0 < A.card)
    exact ⟨0, 1, one_pos, fun j => by rwa [Subsingleton.elim (0 + (1 : ℤ) • v j) x]⟩
  by_cases h1 : δ ≤ 1
  · obtain ⟨N0, h⟩ := H d k v δ hd hk hδ h1
    exact ⟨N0 + 1, fun N hN => h N (by omega) (by omega)⟩
  · refine ⟨1, fun N hN A hA h => ?_⟩
    have a := box_card hA
    have a' : (A.card : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast a
    have : (0 : ℝ) < (N : ℝ) ^ d := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                       positivity
    push Not at h1
    nlinarith

/-- N = 0 is really harmless only through N0: at N = 0, d ≥ 1 the hypothesis holds for the empty set and the conclusion fails -/
example : ¬ ∀ N ≥ 0, ∀ A : Finset (Fin 1 → ℤ), (∀ x ∈ A, ∀ i, 1 ≤ x i ∧ x i ≤ (N : ℕ)) → (1/2 : ℝ) * (N : ℝ) ^ 1 ≤ A.card →
    ∃ (a : Fin 1 → ℤ) (t : ℤ), 0 < t ∧ ∀ j : Fin 1, a + t • (fun _ _ => 0 : Fin 1 → Fin 1 → ℤ) j ∈ A := fun h => by
  obtain ⟨a, t, _, h⟩ := h 0 le_rfl ∅ (by simp) (by simp)
  simpa using h 0

theorem m3_of_pub (a : PubFreiman) (b : PubFK) : TheoremM3 := theoremM3 (freiman_of_pub a) (fk_of_pub b)

/-- the hypotheses of TheoremM3 can hold: a strict face among 2+2+2 vectors -/
def lf : (ℝ × ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun z := z.2.2.1 + z.2.2.2.1 + z.2.2.2.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

example : (⟨fun i : Fin 2 => ((i : ℕ), 0, 0), fun i : Fin 2 => (0, (i : ℕ), 0), fun i : Fin 2 => (0, 0, (i : ℕ))⟩ : Model (Fin 2) (Fin 2) (Fin 2)).Face (0, 0, 0) := by
  refine ⟨lf, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [lf, Fin.forall_fin_two]
end B369
#check @Shapes.MThree.theoremM3
#print Shapes.MThree.TheoremM3
#print Shapes.MThree.FreimanZ
#print Shapes.MThree.FurstenbergKatznelson
#check @Shapes.Grid.grid_theorem
#print Shapes.Grid.GridTheorem
#print axioms Shapes.MThree.theoremM3
#print axioms Shapes.Grid.grid_theorem
#print axioms Shapes.MThree.corollary7
#print axioms B369.m3_of_pub
