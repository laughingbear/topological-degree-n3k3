import Mathlib

/-!
# Families of nested or disjoint sets: covering, and an extremal choice (in place of the partitions and entropies of P1080, section 6, step 5)
-/
open MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb
variable {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsFiniteMeasure ν]

/-- nested or disjoint -/
structure Lam (ν : Measure M) (N : ℕ → Set M) : Prop where
  meas : ∀ i, MeasurableSet (N i)
  lam : ∀ i j, N i ⊆ N j ∨ N j ⊆ N i ∨ Disjoint (N i) (N j)
  small : ∀ᵐ m ∂ν, ∀ e > (0 : ℝ), ∃ i, m ∈ N i ∧ ν.real (N i) ≤ e

def Dis (N : ℕ → Set M) (J : Finset ℕ) : Prop := ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (N i) (N j)

variable {N : ℕ → Set M}

/-- maximal members of a finite nested family -/
lemma maxi (h : ∀ i j, N i ⊆ N j ∨ N j ⊆ N i ∨ Disjoint (N i) (N j)) (I : Finset ℕ) : ∃ J ⊆ I, Dis N J ∧ (⋃ i ∈ J, N i) = ⋃ i ∈ I, N i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, by simp [Dis], rfl⟩
  | insert i I hi ih =>
    obtain ⟨J, JI, hd, hU⟩ := ih
    by_cases hc : ∃ j ∈ J, N i ⊆ N j
    · obtain ⟨j, hj, hij⟩ := hc
      refine ⟨J, JI.trans (subset_insert _ _), hd, ?_⟩
      rw [set_biUnion_insert, ← hU, Set.union_eq_right.mpr]
      exact hij.trans (Set.subset_biUnion_of_mem (u := N) hj)
    · push Not at hc
      let J' := J.filter fun j => ¬ N j ⊆ N i
      have key : ∀ j ∈ J', Disjoint (N i) (N j) := fun j hj => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hj
        rcases h i j with h3 | h3 | h3
        · exact absurd h3 (hc j h1)
        · exact absurd h3 h2
        · exact h3
      refine ⟨insert i J', insert_subset_insert _ ((filter_subset _ _).trans JI), ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
        · exact absurd rfl hab
        · exact key b hb
        · exact (key a ha).symm
        · exact hd a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      · rw [set_biUnion_insert, set_biUnion_insert, ← hU]
        ext m
        simp only [Set.mem_union, Set.mem_iUnion, exists_prop, J', mem_filter]
        constructor
        · rintro (h1 | ⟨j, h1, h2⟩); exacts [Or.inl h1, Or.inr ⟨j, h1.1, h2⟩]
        · rintro (h1 | ⟨j, h1, h2⟩)
          · exact Or.inl h1
          · by_cases h3 : N j ⊆ N i
            · exact Or.inl (h3 h2)
            · exact Or.inr ⟨j, ⟨h1, h3⟩, h2⟩

/-- **covering** by small sets of the family, disjoint from the given ones, inside a given set `T` -/
lemma Lam.cover (H : Lam ν N) {κ : ℝ} (κ0 : 0 < κ) {J : Finset ℕ} (hJ : ∀ j ∈ J, κ < ν.real (N j)) {T : Set M} (mT : MeasurableSet T)
    (hT : ∀ i, ν.real (N i) ≤ κ → N i ⊆ T ∨ Disjoint (N i) T) {e : ℝ} (e0 : 0 < e) :
    ∃ I : Finset ℕ, Dis N I ∧ (∀ i ∈ I, 0 < ν.real (N i) ∧ ν.real (N i) ≤ κ ∧ N i ⊆ T ∧ ∀ j ∈ J, Disjoint (N i) (N j)) ∧
      ν.real (T \ ((⋃ j ∈ J, N j) ∪ ⋃ i ∈ I, N i)) ≤ e := by
  classical
  let P : ℕ → Prop := fun i => 0 < ν.real (N i) ∧ ν.real (N i) ≤ κ ∧ N i ⊆ T ∧ ∀ j ∈ J, Disjoint (N i) (N j)
  let W := T \ ⋃ j ∈ J, N j
  let F : ℕ → Set M := fun k => ⋃ i ∈ (range k).filter P, N i
  have mF : ∀ k, MeasurableSet (F k) := fun k => Finset.measurableSet_biUnion _ fun i _ => H.meas i
  have F_mono : Monotone F := fun k k' h => Set.biUnion_subset_biUnion_left fun i hi => by
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hi ⊢; exact ⟨hi.1.trans_le h, hi.2⟩
  have nul : ν (W \ ⋃ k, F k) = 0 := by
    have h0 : ∀ᵐ m ∂ν, ∀ i, m ∈ N i → 0 < ν.real (N i) := ae_all_iff.mpr fun i => by
      by_cases h : ν (N i) = 0
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with m hm hm'; exact absurd hm' hm
      · exact ae_of_all _ fun m _ => ENNReal.toReal_pos h (measure_ne_top _ _)
    refine measure_mono_null (t := {m | ¬ ((∀ e > (0 : ℝ), ∃ i, m ∈ N i ∧ ν.real (N i) ≤ e) ∧ ∀ i, m ∈ N i → 0 < ν.real (N i))}) ?_ (ae_iff.mp (H.small.and h0))
    rintro m ⟨⟨h1, h2⟩, h3⟩ ⟨h4, h5⟩
    obtain ⟨i, hi, hs⟩ := h4 κ κ0
    refine h3 (Set.mem_iUnion.mpr ⟨i + 1, Set.mem_biUnion (x := i) ?_ hi⟩)
    simp only [coe_filter, mem_range, Set.mem_setOf_eq]
    refine ⟨Nat.lt_succ_self i, h5 i hi, hs, (hT i hs).resolve_right fun h => Set.disjoint_left.mp h hi h1, fun j hj => ?_⟩
    rcases H.lam i j with h | h | h
    · exact absurd (Set.mem_biUnion hj (h hi)) h2
    · exact absurd (measureReal_mono h) (not_le.mpr (hs.trans_lt (hJ j hj)))
    · exact h
  have mW : MeasurableSet W := mT.diff (Finset.measurableSet_biUnion _ fun i _ => H.meas i)
  have lim : Filter.Tendsto (fun k => ν (W \ F k)) Filter.atTop (nhds (ν (⋂ k, W \ F k))) :=
    tendsto_measure_iInter_atTop (fun k => (mW.diff (mF k)).nullMeasurableSet) (fun k k' h => Set.sdiff_subset_sdiff_right (F_mono h)) ⟨0, measure_ne_top _ _⟩
  have e1 : (⋂ k, W \ F k) = W \ ⋃ k, F k := (Set.sdiff_iUnion _ _).symm
  rw [e1, nul] at lim
  obtain ⟨k, hk⟩ := (lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr e0))).exists
  obtain ⟨I, hI, hd, hU⟩ := maxi H.lam ((range k).filter P)
  refine ⟨I, hd, fun i hi => (mem_filter.mp (hI hi)).2, ?_⟩
  rw [hU, ← Set.sdiff_sdiff]
  exact ENNReal.toReal_le_of_le_ofReal e0.le hk.le

/-- **the extremal choice** -/
theorem Lam.good (H : Lam ν N) (Φ ρ : ℕ → ℝ) {C C0 η e : ℝ} (Φ0 : ∀ i, 0 ≤ Φ i) (hΦ : ∀ J, Dis N J → ∑ j ∈ J, Φ j ≤ C) (hρ1 : ∀ i, ν.real (N i) ≤ ρ i)
    (hρ : ∀ J, Dis N J → (∀ j ∈ J, 0 < ν.real (N j)) → ∑ j ∈ J, ρ j ≤ C0) (e0 : 0 < e) (hν : 0 < ν.real Set.univ) (hη : C0 ≤ ν.real Set.univ + η) (h4 : 4 * η ≤ e * ν.real Set.univ) (η0 : 0 ≤ η) :
    ∃ i, 0 < ν.real (N i) ∧ ρ i ≤ (1 + e) * ν.real (N i) ∧ ∀ J, Dis N J → (∀ j ∈ J, 0 < ν.real (N j) ∧ N j ⊆ N i) → ∑ j ∈ J, Φ j ≤ Φ i + e * ν.real (N i) := by
  classical
  by_contra hc
  push Not at hc
  set V := ν.real Set.univ with hV
  let 𝒥 : Set ℝ := {x | ∃ J, Dis N J ∧ (∀ j ∈ J, 0 < ν.real (N j)) ∧ x = ∑ j ∈ J, Φ j}
  have ne : 𝒥.Nonempty := ⟨0, ∅, by simp [Dis], by simp, by simp⟩
  have bd : BddAbove 𝒥 := ⟨C, by rintro _ ⟨J, h, _, rfl⟩; exact hΦ J h⟩
  obtain ⟨_, ⟨J, dJ, pJ, rfl⟩, hJ⟩ := exists_lt_of_lt_csSup ne (show sSup 𝒥 - e * V / 8 < sSup 𝒥 by have := mul_pos e0 hν; linarith)
  have V8 : 0 < min 1 e * V / 8 := by have := lt_min one_pos e0; positivity
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ > 0, ∀ j ∈ J, κ < ν.real (N j) := by
    by_cases hne : J.Nonempty
    · obtain ⟨j0, h1, h2⟩ := exists_min_image J (fun j => ν.real (N j)) hne
      exact ⟨ν.real (N j0) / 2, half_pos (pJ j0 h1), fun j hj => (half_lt_self (pJ j0 h1)).trans_le (h2 j hj)⟩
    · exact ⟨1, one_pos, fun j hj => absurd ⟨j, hj⟩ hne⟩
  obtain ⟨I, dI, pI, hI⟩ := H.cover κ0 hκ MeasurableSet.univ (fun i _ => Or.inl (Set.subset_univ _)) V8
  let J' := J ∪ I
  have dJ' : Dis N J' := fun a ha b hb hab => by
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact dJ a ha b hb hab
    · exact ((pI b hb).2.2.2 a ha).symm
    · exact (pI a ha).2.2.2 b hb
    · exact dI a ha b hb hab
  have pJ' : ∀ j ∈ J', 0 < ν.real (N j) := fun j hj => (mem_union.mp hj).elim (pJ j) fun h => (pI j h).1
  have big : sSup 𝒥 - e * V / 8 < ∑ j ∈ J', Φ j := hJ.trans_le (sum_le_sum_of_subset_of_nonneg subset_union_left fun i _ _ => Φ0 i)
  have cov : V - min 1 e * V / 8 ≤ ∑ j ∈ J', ν.real (N j) := by
    have h1 : ν.real (⋃ j ∈ J', N j) = ∑ j ∈ J', ν.real (N j) := measureReal_biUnion_finset (fun a ha b hb hab => dJ' a ha b hb hab) fun i _ => H.meas i
    have h2 : (⋃ j ∈ J', N j) = (⋃ j ∈ J, N j) ∪ ⋃ i ∈ I, N i := Finset.set_biUnion_union _ _ _
    have h3 := measureReal_sdiff (μ := ν) (Set.subset_univ (⋃ j ∈ J', N j)) (Finset.measurableSet_biUnion _ fun i _ => H.meas i)
    rw [← h1]; rw [← h2] at hI; linarith
  -- the sets with too large `ρ` have small mass
  let Ja := J'.filter fun j => (1 + e) * ν.real (N j) < ρ j
  let Jb := J'.filter fun j => ¬ (1 + e) * ν.real (N j) < ρ j
  have spl : ∀ f : ℕ → ℝ, ∑ j ∈ Ja, f j + ∑ j ∈ Jb, f j = ∑ j ∈ J', f j := fun f => sum_filter_add_sum_filter_not _ _ _
  have s1 : e * ∑ j ∈ Ja, ν.real (N j) ≤ η + min 1 e * V / 8 := by
    have h1 := hρ J' dJ' pJ'
    have h2 : ∑ j ∈ Ja, (1 + e) * ν.real (N j) ≤ ∑ j ∈ Ja, ρ j := sum_le_sum fun j hj => (mem_filter.mp hj).2.le
    have h3 : ∑ j ∈ Jb, ν.real (N j) ≤ ∑ j ∈ Jb, ρ j := sum_le_sum fun j _ => hρ1 j
    have h4 := spl ρ; have h5 := spl fun j => ν.real (N j)
    rw [← mul_sum] at h2
    linarith
  -- the others can be cut
  have hb : ∀ j ∈ Jb, ∃ L, Dis N L ∧ (∀ i ∈ L, 0 < ν.real (N i) ∧ N i ⊆ N j) ∧ Φ j + e * ν.real (N j) < ∑ i ∈ L, Φ i := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    exact hc j (pJ' j h1) (not_lt.mp h2)
  choose! L dL pL hL using hb
  have nd : ∀ i j, 0 < ν.real (N i) → N i ⊆ N j → ∀ j', N i ⊆ N j' → ¬ Disjoint (N j) (N j') := fun i j h0 h1 j' h2 h3 => by
    have : N i = ∅ := Set.subset_empty_iff.mp fun m hm => Set.disjoint_left.mp h3 (h1 hm) (h2 hm)
    rw [this, measureReal_empty] at h0; exact lt_irrefl _ h0
  have pw : (Jb : Set ℕ).PairwiseDisjoint L := fun a ha b hb hab => by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    exact nd i a ((pL a ha i h1).1) (pL a ha i h1).2 b (pL b hb i h2).2 (dJ' a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
  have mem : ∑ i ∈ Jb.biUnion L, Φ i + ∑ j ∈ Ja, Φ j ≤ sSup 𝒥 := by
    have dd : Disjoint (Jb.biUnion L) Ja := Finset.disjoint_left.mpr fun i h1 h2 => by
      obtain ⟨j, hj, hij⟩ := mem_biUnion.mp h1
      have hne : j ≠ i := fun h => by
        subst h; exact (mem_filter.mp hj).2 (mem_filter.mp h2).2
      exact nd i j (pL j hj i hij).1 (pL j hj i hij).2 i le_rfl (dJ' j (mem_filter.mp hj).1 i (mem_filter.mp h2).1 hne)
    rw [← sum_union dd]
    refine le_csSup bd ⟨_, fun a ha b hb hab => ?_, fun a ha => ?_, rfl⟩
    · rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · obtain ⟨j, hj, hij⟩ := mem_biUnion.mp ha; obtain ⟨j', hj', hij'⟩ := mem_biUnion.mp hb
        by_cases h : j = j'
        · subst h; exact dL j hj a hij b hij' hab
        · exact (dJ' j (mem_filter.mp hj).1 j' (mem_filter.mp hj').1 h).mono (pL j hj a hij).2 (pL j' hj' b hij').2
      · obtain ⟨j, hj, hij⟩ := mem_biUnion.mp ha
        have hne : j ≠ b := fun h => by subst h; exact (mem_filter.mp hj).2 (mem_filter.mp hb).2
        exact (dJ' j (mem_filter.mp hj).1 b (mem_filter.mp hb).1 hne).mono_left (pL j hj a hij).2
      · obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hb
        have hne : a ≠ j := fun h => by subst h; exact (mem_filter.mp hj).2 (mem_filter.mp ha).2
        exact (dJ' a (mem_filter.mp ha).1 j (mem_filter.mp hj).1 hne).mono_right (pL j hj b hij).2
      · exact dJ' a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    · rcases mem_union.mp ha with ha | ha
      · obtain ⟨j, hj, hij⟩ := mem_biUnion.mp ha; exact (pL j hj a hij).1
      · exact pJ' a (mem_filter.mp ha).1
  rw [sum_biUnion pw] at mem
  have h5 : ∑ j ∈ Jb, (Φ j + e * ν.real (N j)) ≤ ∑ j ∈ Jb, ∑ i ∈ L j, Φ i := sum_le_sum fun j hj => (hL j hj).le
  rw [sum_add_distrib, ← mul_sum] at h5
  have h6 := spl Φ; have h7 := spl fun j => ν.real (N j)
  have m1 : min 1 e * V ≤ e * V := mul_le_mul_of_nonneg_right (min_le_right _ _) hν.le
  have m2 : min 1 e * V ≤ V := (mul_le_mul_of_nonneg_right (min_le_left _ _) hν.le).trans_eq (one_mul V)
  have h8 : e * (V - min 1 e * V / 8) ≤ e * (∑ j ∈ Ja, ν.real (N j) + ∑ j ∈ Jb, ν.real (N j)) := mul_le_mul_of_nonneg_left (h7 ▸ cov) e0.le
  have h9 : e * (7 / 8 * V) ≤ e * (V - min 1 e * V / 8) := mul_le_mul_of_nonneg_left (by linarith) e0.le
  have h10 := mul_pos e0 hν
  nlinarith
end Shapes.Loeb
#print axioms Shapes.Loeb.Lam.good
