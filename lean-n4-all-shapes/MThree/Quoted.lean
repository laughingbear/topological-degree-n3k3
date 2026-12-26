import MThree.Whole
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# P833, step (6): the two published theorems that are taken as NAMED ASSUMPTIONS, and the Balog-Szemerédi-Gowers step (proved here)
-/
open Finset
open scoped Pointwise
namespace Shapes.MThree

/-- **ASSUMPTION 1 (Freiman's theorem in `ℤ`; Zhao, MIT 18.217, Theorem 7.11).** A finite set `A` of whole numbers with `|A + A| ≤ K|A|` is contained in a
generalised arithmetic progression `{x0 + n_1 v_1 + ... + n_d v_d : 0 ≤ n_i < N_i}` of dimension `d ≤ d(K)` and size `N_1 ... N_d ≤ f(K)|A|`. -/
def FreimanZ : Prop := ∀ K : ℝ, ∃ (D : ℕ) (C : ℝ), ∀ A : Finset ℤ, A.Nonempty → ((A + A).card : ℝ) ≤ K * A.card →
  ∃ d ≤ D, ∃ (x0 : ℤ) (v : Fin d → ℤ) (N : Fin d → ℕ), (∀ a ∈ A, ∃ n : Fin d → ℕ, (∀ i, n i < N i) ∧ a = x0 + ∑ i, (n i : ℤ) * v i) ∧
    ((∏ i, N i : ℕ) : ℝ) ≤ C * A.card

/-- **ASSUMPTION 2 (Furstenberg and Katznelson 1978, finite form; Fox and Zhao, arXiv 1307.4679, Theorem 2).** For `δ > 0` and points `v_1, ..., v_k` of `ℤ^d`,
every subset of `[N]^d` with at least `δ N^d` elements contains `a + t v_1, ..., a + t v_k` with a positive whole number `t`, if `N` is large enough. -/
def FurstenbergKatznelson : Prop := ∀ (d k : ℕ) (v : Fin k → Fin d → ℤ) (δ : ℝ), 0 < δ → ∃ N0 : ℕ, ∀ N ≥ N0, ∀ A : Finset (Fin d → ℤ),
  (∀ x ∈ A, ∀ i, 1 ≤ x i ∧ x i ≤ N) → δ * (N : ℝ) ^ d ≤ A.card → ∃ (a : Fin d → ℤ) (t : ℤ), 0 < t ∧ ∀ j, a + t • v j ∈ A

/-- **Repair R4 of P833 (Balog, Szemerédi, Gowers with the density kept): PROVED.** -/
theorem bsg (c : ℝ) (hc : 0 < c) : ∃ C c5 : ℝ, 0 < C ∧ 0 < c5 ∧ ∀ (n : ℕ), 0 < n → ∀ (A B E : Finset ℤ) (S : Finset (ℤ × ℤ)), A.card ≤ n → B.card ≤ n → E.card ≤ n →
    S ⊆ A ×ˢ B → (∀ z ∈ S, z.1 + z.2 ∈ E) → c * n ^ 2 ≤ S.card →
    ∃ A1 ⊆ A, ∃ B1 ⊆ B, ((A1 + B1).card : ℝ) ≤ C * n ∧ c5 * n ^ 2 ≤ (S.filter fun z => z.1 ∈ A1 ∧ z.2 ∈ B1).card := by
  classical
  set d := c ^ 3 / 256 with hd
  have d0 : 0 < d := by positivity
  refine ⟨48 / (c ^ 2 * d), c ^ 2 / 24, by positivity, by positivity, fun n npos A B E S hA hB hE hS hsum hcard => ?_⟩
  have np : (0 : ℝ) < n := by exact_mod_cast npos
  have hA' : (A.card : ℝ) ≤ n := by exact_mod_cast hA
  have hB' : (B.card : ℝ) ≤ n := by exact_mod_cast hB
  have hE' : (E.card : ℝ) ≤ n := by exact_mod_cast hE
  let nb : ℤ → Finset ℤ := fun a => B.filter fun b => (a, b) ∈ S
  let A0 := A.filter fun a => c * n / 2 ≤ (nb a).card
  let U : ℤ → Finset ℤ := fun b => A0.filter fun a => (a, b) ∈ S
  let co : ℤ × ℤ → Finset ℤ := fun w => B.filter fun b => (w.1, b) ∈ S ∧ (w.2, b) ∈ S
  let bad := (A0 ×ˢ A0).filter fun w => ((co w).card : ℝ) < d * n
  -- counting the edges by rows and by columns
  have dbl : ∀ A' ⊆ A, ∑ b ∈ B, ((A'.filter fun a => (a, b) ∈ S).card : ℝ) = ∑ a ∈ A', ((nb a).card : ℝ) := fun A' _ => by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A') (t := B) (fun a b => (a, b) ∈ S)
    unfold bipartiteAbove bipartiteBelow at this
    exact_mod_cast this.symm
  have eS : (S.card : ℝ) = ∑ a ∈ A, ((nb a).card : ℝ) := by
    have : S.card = ∑ a ∈ A, (nb a).card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) fun z hz => (mem_product.mp (hS hz)).1]
      refine sum_congr rfl fun a _ => ?_
      refine card_bij' (fun z _ => z.2) (fun b _ => (a, b)) ?_ ?_ ?_ ?_
      · rintro ⟨a', b⟩ hz; obtain ⟨h1, h2⟩ := mem_filter.mp hz; dsimp only at h2; subst h2; exact mem_filter.mpr ⟨(mem_product.mp (hS h1)).2, h1⟩
      · intro b hb; exact mem_filter.mpr ⟨(mem_filter.mp hb).2, rfl⟩
      · rintro ⟨a', b⟩ hz; obtain ⟨h1, h2⟩ := mem_filter.mp hz; dsimp only at h2; subst h2; rfl
      · intro b _; rfl
    exact_mod_cast this
  have e0 : c * n ^ 2 / 2 ≤ ∑ b ∈ B, ((U b).card : ℝ) := by
    rw [dbl A0 (filter_subset _ _)]
    have h1 := sum_filter_add_sum_filter_not A (fun a => c * n / 2 ≤ ((nb a).card : ℝ)) fun a => ((nb a).card : ℝ)
    have h2 : ∑ a ∈ A.filter (fun a => ¬ c * n / 2 ≤ ((nb a).card : ℝ)), ((nb a).card : ℝ) ≤ n * (c * n / 2) := by
      refine (sum_le_card_nsmul _ _ (c * n / 2) fun a ha => (not_le.mp (mem_filter.mp ha).2).le).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hA') (by positivity)
      exact_mod_cast card_le_card (filter_subset _ _)
    show _ ≤ ∑ a ∈ A.filter (fun a => c * n / 2 ≤ ((nb a).card : ℝ)), ((nb a).card : ℝ)
    rw [← eS] at h1; nlinarith
  have e1 : c ^ 2 * n ^ 3 / 4 ≤ ∑ b ∈ B, ((U b).card : ℝ) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := B) (f := fun b => ((U b).card : ℝ))
    have h2 : (c * n ^ 2 / 2) ^ 2 ≤ n * ∑ b ∈ B, ((U b).card : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) e0 2).trans (h1.trans (mul_le_mul_of_nonneg_right hB' (sum_nonneg fun _ _ => by positivity)))
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h2) np
    ring
  have e2 : ∑ b ∈ B, ((bad.filter fun w => w.1 ∈ U b ∧ w.2 ∈ U b).card : ℝ) ≤ d * n ^ 3 := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := bad) (t := B) (fun w b => w.1 ∈ U b ∧ w.2 ∈ U b)
    unfold bipartiteAbove bipartiteBelow at h1
    have h2 : ∑ b ∈ B, ((bad.filter fun w => w.1 ∈ U b ∧ w.2 ∈ U b).card : ℝ) = ∑ w ∈ bad, ((B.filter fun b => w.1 ∈ U b ∧ w.2 ∈ U b).card : ℝ) := by exact_mod_cast h1.symm
    rw [h2]
    refine (sum_le_card_nsmul _ _ (d * n) fun w hw => ?_).trans ?_
    · refine le_trans ?_ (mem_filter.mp hw).2.le
      exact_mod_cast card_le_card fun b hb => by
        obtain ⟨a1, a2, a3⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨a1, (mem_filter.mp a2).2, (mem_filter.mp a3).2⟩
    · rw [nsmul_eq_mul]
      have : (bad.card : ℝ) ≤ n * n := by
        have h3 : bad.card ≤ A0.card * A0.card := by rw [← card_product]; exact card_le_card (filter_subset _ _)
        have h4 : (A0.card : ℝ) ≤ n := le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hA'
        have h5 : (bad.card : ℝ) ≤ A0.card * A0.card := by exact_mod_cast h3
        exact h5.trans (by gcongr)
      calc (bad.card : ℝ) * (d * n) ≤ n * n * (d * n) := by gcongr
        _ = d * n ^ 3 := by ring
  -- a good column
  have Bne : B.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    rw [hh, sum_empty] at e0
    have : 0 < c * n ^ 2 / 2 := by positivity
    linarith
  obtain ⟨b0, hb0, hb1⟩ : ∃ b ∈ B, c ^ 2 * n ^ 2 / 8 ≤ ((U b).card : ℝ) ^ 2 - c ^ 2 / (8 * d) * ((bad.filter fun w => w.1 ∈ U b ∧ w.2 ∈ U b).card : ℝ) := by
    by_contra hh; push Not at hh
    have h1 := sum_lt_sum_of_nonempty Bne hh
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h1
    have h2 : c ^ 2 / (8 * d) * ∑ b ∈ B, ((bad.filter fun w => w.1 ∈ U b ∧ w.2 ∈ U b).card : ℝ) ≤ c ^ 2 / (8 * d) * (d * n ^ 3) := by gcongr
    have h3 : c ^ 2 / (8 * d) * (d * n ^ 3) = c ^ 2 * n ^ 3 / 8 := by field_simp
    have h4 : (B.card : ℝ) * (c ^ 2 * n ^ 2 / 8) ≤ n * (c ^ 2 * n ^ 2 / 8) := by gcongr
    have h5 : (n : ℝ) * (c ^ 2 * n ^ 2 / 8) = c ^ 2 * n ^ 3 / 8 := by ring
    linarith
  set V := U b0 with hV
  set bd := bad.filter fun w => w.1 ∈ V ∧ w.2 ∈ V with hbd
  have V1 : c * n / 3 ≤ V.card := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    have : 0 ≤ c ^ 2 / (8 * d) * (bd.card : ℝ) := by positivity
    nlinarith [mul_pos (pow_pos hc 2) (pow_pos np 2)]
  have V0 : (0 : ℝ) < V.card := lt_of_lt_of_le (by positivity) V1
  have V2 : (bd.card : ℝ) ≤ c / 32 * V.card ^ 2 := by
    have h1 : c ^ 2 / (8 * d) * (bd.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by nlinarith [mul_pos (pow_pos hc 2) (pow_pos np 2)]
    have h2 : c ^ 2 / (8 * d) = 32 / c := by rw [hd]; field_simp; norm_num
    rw [h2, div_mul_eq_mul_div, div_le_iff₀ hc] at h1
    linarith
  let pr : ℤ → Finset ℤ := fun a => V.filter fun a' => (a, a') ∈ bad
  let A1 := V.filter fun a => ((pr a).card : ℝ) ≤ c / 16 * V.card
  have VA : V ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have VA0 : V ⊆ A0 := filter_subset _ _
  have A1V : A1 ⊆ V := filter_subset _ _
  have A1c : (V.card : ℝ) / 2 ≤ A1.card := by
    have h1 : ∑ a ∈ V, ((pr a).card : ℝ) = bd.card := by
      have : bd.card = ∑ a ∈ V, (pr a).card := by
        rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := V) fun z hz => (mem_filter.mp hz).2.1]
        refine sum_congr rfl fun a ha => ?_
        refine card_bij' (fun z _ => z.2) (fun b _ => (a, b)) ?_ ?_ ?_ ?_
        · rintro ⟨a', b⟩ hz; obtain ⟨h1, h2⟩ := mem_filter.mp hz; dsimp only at h2; subst h2
          obtain ⟨h3, h4⟩ := mem_filter.mp h1; exact mem_filter.mpr ⟨h4.2, h3⟩
        · intro b hb; obtain ⟨h1, h2⟩ := mem_filter.mp hb; exact mem_filter.mpr ⟨mem_filter.mpr ⟨h2, ha, h1⟩, rfl⟩
        · rintro ⟨a', b⟩ hz; obtain ⟨h1, h2⟩ := mem_filter.mp hz; dsimp only at h2; subst h2; rfl
        · intro b _; rfl
      exact_mod_cast this.symm
    have h2 : ((V.filter fun a => ¬ ((pr a).card : ℝ) ≤ c / 16 * V.card).card : ℝ) * (c / 16 * V.card) ≤ bd.card := by
      rw [← h1, ← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun a ha => (not_le.mp (mem_filter.mp ha).2).le).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    have h3 : (V.card : ℝ) = A1.card + (V.filter fun a => ¬ ((pr a).card : ℝ) ≤ c / 16 * V.card).card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := V) fun a => ((pr a).card : ℝ) ≤ c / 16 * V.card).symm
    have h4 : ((V.filter fun a => ¬ ((pr a).card : ℝ) ≤ c / 16 * V.card).card : ℝ) ≤ V.card / 2 := by
      have := h2.trans V2
      have e : c / 32 * (V.card : ℝ) ^ 2 = (V.card / 2) * (c / 16 * V.card) := by ring
      rw [e] at this
      exact le_of_mul_le_mul_right this (by positivity)
    linarith
  have A1p : c * n / 6 ≤ A1.card := by linarith
  have A10 : (0 : ℝ) < A1.card := lt_of_lt_of_le (by positivity) A1p
  let B1 := B.filter fun b => c / 4 * (A1.card : ℝ) ≤ (A1.filter fun a => (a, b) ∈ S).card
  refine ⟨A1, A1V.trans VA, B1, filter_subset _ _, ?_, ?_⟩
  · -- few sums, by paths of length three
    have path : ∀ a ∈ A1, ∀ b ∈ B1, c ^ 2 * d / 48 * n ^ 2 ≤ ((E ×ˢ E ×ˢ E).filter fun e => e.1 - e.2.1 + e.2.2 = a + b).card := by
      intro a ha b hb
      obtain ⟨hbB, hb⟩ := mem_filter.mp hb
      obtain ⟨haV, ha'⟩ := mem_filter.mp ha
      let W := (A1.filter fun a' => (a', b) ∈ S) \ pr a
      have W1 : c ^ 2 * n / 48 ≤ W.card := by
        have h1 := le_card_sdiff (pr a) (A1.filter fun a' => (a', b) ∈ S)
        have h2 : ((A1.filter fun a' => (a', b) ∈ S).card : ℝ) ≤ W.card + (pr a).card := by exact_mod_cast tsub_le_iff_right.mp h1
        nlinarith
      have W2 : ∀ a' ∈ W, d * n ≤ (co (a, a')).card := fun a' h => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp h
        by_contra hh; push Not at hh
        have h3 := A1V (mem_filter.mp h1).1
        exact h2 (mem_filter.mpr ⟨h3, mem_filter.mpr ⟨mem_product.mpr ⟨VA0 haV, VA0 h3⟩, hh⟩⟩)
      let Z := W.sigma fun a' => co (a, a')
      have Z1 : c ^ 2 * d / 48 * n ^ 2 ≤ Z.card := by
        have : (Z.card : ℝ) = ∑ a' ∈ W, ((co (a, a')).card : ℝ) := by exact_mod_cast card_sigma W fun a' => co (a, a')
        rw [this]
        refine le_trans ?_ (card_nsmul_le_sum _ _ _ W2)
        rw [nsmul_eq_mul]
        calc c ^ 2 * d / 48 * (n : ℝ) ^ 2 = c ^ 2 * n / 48 * (d * n) := by ring
          _ ≤ _ := by gcongr
      refine Z1.trans ?_
      exact_mod_cast card_le_card_of_injOn (fun z : (Σ _ : ℤ, ℤ) => (a + z.2, z.1 + z.2, z.1 + b)) (fun z hz => by
        obtain ⟨h1, h2⟩ := mem_sigma.mp hz
        obtain ⟨h3, h4, h5⟩ := mem_filter.mp h2
        have h6 := (mem_filter.mp (mem_sdiff.mp h1).1).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hsum _ h4, mem_product.mpr ⟨hsum _ h5, hsum _ h6⟩⟩, by dsimp only; ring⟩) fun z _ z' _ e => by
        obtain ⟨z1, z2⟩ := z; obtain ⟨z1', z2'⟩ := z'
        simp only [Prod.mk.injEq] at e
        have e1 : z1 = z1' := by omega
        have e2 : z2 = z2' := by omega
        rw [e1, e2]
    have h1 : ((A1 + B1).card : ℝ) * (c ^ 2 * d / 48 * n ^ 2) ≤ n * n * n := by
      have h2 : ∑ y ∈ A1 + B1, (((E ×ˢ E ×ˢ E).filter fun e => e.1 - e.2.1 + e.2.2 = y).card : ℝ) ≤ (E ×ˢ E ×ˢ E).card := by
        have : ∑ y ∈ A1 + B1, ((E ×ˢ E ×ˢ E).filter fun e => e.1 - e.2.1 + e.2.2 = y).card ≤ (E ×ˢ E ×ˢ E).card := by
          rw [← card_biUnion fun y _ y' _ hne => disjoint_left.mpr fun e h h' => hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)]
          exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
        exact_mod_cast this
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun y hy => ?_).trans (h2.trans ?_)
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
        exact path a ha b hb
      · rw [card_product, card_product]; push_cast
        calc (E.card : ℝ) * (E.card * E.card) ≤ n * (n * n) := by gcongr
          _ = _ := by ring
    have h3 : (0 : ℝ) < c ^ 2 * d / 48 * n ^ 2 := by positivity
    rw [← le_div_iff₀ h3] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp
  · -- the density stays
    have h1 := dbl A1 (A1V.trans VA)
    have h2 : A1.card * (c * n / 2) ≤ ∑ a ∈ A1, ((nb a).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun a ha => (mem_filter.mp (VA0 (A1V ha))).2
    have h3 := sum_filter_add_sum_filter_not B (fun b => c / 4 * (A1.card : ℝ) ≤ ((A1.filter fun a => (a, b) ∈ S).card : ℝ)) fun b => ((A1.filter fun a => (a, b) ∈ S).card : ℝ)
    have h4 : ∑ b ∈ B.filter (fun b => ¬ c / 4 * (A1.card : ℝ) ≤ ((A1.filter fun a => (a, b) ∈ S).card : ℝ)), ((A1.filter fun a => (a, b) ∈ S).card : ℝ) ≤ n * (c / 4 * A1.card) := by
      refine (sum_le_card_nsmul _ _ _ fun a ha => (not_le.mp (mem_filter.mp ha).2).le).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hB') (by positivity)
      exact_mod_cast card_le_card (filter_subset _ _)
    have h5 : ∑ b ∈ B1, ((A1.filter fun a => (a, b) ∈ S).card : ℝ) ≤ (S.filter fun z => z.1 ∈ A1 ∧ z.2 ∈ B1).card := by
      have : ∑ b ∈ B1, (A1.filter fun a => (a, b) ∈ S).card ≤ (S.filter fun z => z.1 ∈ A1 ∧ z.2 ∈ B1).card := by
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun z : (Σ _ : ℤ, ℤ) => (z.2, z.1)) (fun z hz => ?_) fun z _ z' _ e => ?_
        · obtain ⟨a1, a2⟩ := mem_sigma.mp hz
          obtain ⟨a3, a4⟩ := mem_filter.mp a2
          exact mem_filter.mpr ⟨a4, a3, a1⟩
        · obtain ⟨z1, z2⟩ := z; obtain ⟨z1', z2'⟩ := z'
          simp only [Prod.mk.injEq] at e
          rw [e.1, e.2]
      exact_mod_cast this
    have h6 : ∑ b ∈ B1, ((A1.filter fun a => (a, b) ∈ S).card : ℝ) = ∑ b ∈ B.filter (fun b => c / 4 * (A1.card : ℝ) ≤ ((A1.filter fun a => (a, b) ∈ S).card : ℝ)), ((A1.filter fun a => (a, b) ∈ S).card : ℝ) := rfl
    have h7 : c * n / 6 * (c * n / 4) ≤ A1.card * (c * n / 4) := by gcongr
    nlinarith
end Shapes.MThree
#print axioms Shapes.MThree.bsg
