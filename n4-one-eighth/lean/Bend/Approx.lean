import Bend.Hub

/-!
# Measurable sets are internal up to null sets; medians
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal symmDiff
namespace Shapes.Loeb
variable {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]

/-- **every measurable set is internal up to a null set** -/
theorem approx (w : Wt A) {E : Set (Pt A)} (hE : MeasurableSet E) : ∃ S : ∀ n, Set (A n), loeb w (E ∆ int S) = 0 := by
  classical
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht _ => obtain ⟨S, rfl⟩ := ht; exact ⟨S, by simp⟩
  | empty => exact ⟨fun _ => ∅, by rw [int_empty]; simp⟩
  | compl t _ ih => obtain ⟨S, hS⟩ := ih; exact ⟨fun n => (S n)ᶜ, by rw [← int_compl, compl_symmDiff_compl]; exact hS⟩
  | iUnion f _ ih =>
    choose S hS using ih
    let T : ℕ → ∀ n, Set (A n) := fun k n => ⋃ j ∈ Finset.range (k + 1), S j n
    have Tm : ∀ {j k}, j ≤ k → ∀ n, T j n ⊆ T k n := fun {j k} h n => Set.biUnion_subset_biUnion_left fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢; omega
    have ST : ∀ k n, S k n ⊆ T k n := fun k n => Set.subset_biUnion_of_mem (u := fun j => S j n) (by simp)
    let V := ⋃ k, int (T k)
    let L := (loeb w).real V
    have le : ∀ k, ulim (cnt w (T k)) ≤ L := fun k => by
      rw [← loeb_real]; exact measureReal_mono (Set.subset_iUnion (fun k => int (T k)) k)
    let P : ℕ → ℕ → Prop := fun n k => ∀ j ≤ k, cnt w (T j) n ≤ L + 1 / ((j : ℝ) + 1)
    let κ : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
    let T' : ∀ n, Set (A n) := fun n => if P n (κ n) then T (κ n) n else ∅
    have Pe : ∀ k, ∀ᶠ n in (U : Filter ℕ), P n k := fun k => by
      have : ∀ j ∈ Finset.range (k + 1), ∀ᶠ n in (U : Filter ℕ), cnt w (T j) n ≤ L + 1 / ((j : ℝ) + 1) := fun j _ => by
        have h1 : ulim (cnt w (T j)) < L + 1 / ((j : ℝ) + 1) := (le j).trans_lt (lt_add_of_pos_right _ (by positivity))
        exact ((cnt_tendsto w (T j)).eventually (gt_mem_nhds h1)).mono fun n hn => hn.le
      filter_upwards [(Filter.eventually_all_finset _).mpr this] with n hn j hj using hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have κe : ∀ k, ∀ᶠ n in (U : Filter ℕ), k ≤ κ n ∧ P n (κ n) := fun k => by
      filter_upwards [Pe k, U_le (eventually_ge_atTop k)] with n h1 h2
      exact ⟨Nat.le_findGreatest h2 h1, Nat.findGreatest_spec (P := P n) h2 h1⟩
    have sub : V ⊆ int T' := Set.iUnion_subset fun k a ha => by
      filter_upwards [ha, κe k] with n h1 ⟨h2, h3⟩
      show a n ∈ if P n (κ n) then T (κ n) n else ∅
      rw [if_pos h3]; exact Tm h2 n h1
    have mT' : (loeb w).real (int T') ≤ L := by
      rw [loeb_real]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine le_of_tendsto (cnt_tendsto w T') ?_
      filter_upwards [κe k] with n ⟨h1, h2⟩
      have : cnt w T' n = cnt w (T (κ n)) n := cnt_congr w (S := T') (T := T (κ n)) (if_pos h2)
      rw [this]
      refine (h2 (κ n) le_rfl).trans (by
        have : 1 / ((κ n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h1)
        linarith)
    refine ⟨T', ?_⟩
    have mV : MeasurableSet V := MeasurableSet.iUnion fun k => meas_int _
    have h1 : loeb w (int T' \ V) = 0 := by
      have := measureReal_sdiff sub mV (μ := loeb w)
      have h2 : (loeb w).real (int T' \ V) = 0 := le_antisymm (by rw [this]; simp only [L] at mT'; linarith) measureReal_nonneg
      exact (measureReal_eq_zero_iff).mp h2
    refine measure_mono_null (t := (⋃ k, f k ∆ int (S k)) ∪ int T' \ V) (fun a ha => ?_) (measure_union_null (measure_iUnion_null hS) h1)
    rcases ha with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h2
      refine Or.inl (Set.mem_iUnion.mpr ⟨k, Or.inl ⟨hk, fun h4 => h3 (sub (Set.mem_iUnion.mpr ⟨k, ?_⟩))⟩⟩)
      exact Eventually.mono h4 fun n hn => ST k n hn
    · by_cases h4 : a ∈ V
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h4
        have : a ∈ int (T k) → ∃ j, a ∈ int (S j) := fun h => by
          by_contra hc
          push Not at hc
          have : ∀ j ∈ Finset.range (k + 1), ∀ᶠ n in (U : Filter ℕ), a n ∉ S j n := fun j _ => Ultrafilter.eventually_not.mpr (hc j)
          obtain ⟨n, h5, h6⟩ := (((Filter.eventually_all_finset _).mpr this).and h).exists
          simp only [T, Set.mem_iUnion] at h6
          obtain ⟨j, hj, h7⟩ := h6; exact h5 j hj h7
        obtain ⟨j, hj⟩ := this hk
        exact Or.inl (Set.mem_iUnion.mpr ⟨j, Or.inr ⟨hj, fun h5 => h3 (Set.mem_iUnion.mpr ⟨j, h5⟩)⟩⟩)
      · exact Or.inr ⟨h2, h4⟩

/-- **levels** -/
theorem level (w : Wt A) {E : Set (Pt A)} (hE : MeasurableSet E) {g : Pt A → K} (hg : Int g) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) :
    ∃ t : K, (loeb w).real (E ∩ {a | g a < t}) ≤ ρ * (loeb w).real E ∧ ρ * (loeb w).real E ≤ (loeb w).real (E ∩ {a | g a ≤ t}) := by
  classical
  obtain ⟨S, hS⟩ := approx w hE
  obtain ⟨f, hf⟩ := hg
  let S1 : (ℕ → ℝ) → ∀ n, Set (A n) := fun t n => S n ∩ {a | f n a < t n}
  let S2 : (ℕ → ℝ) → ∀ n, Set (A n) := fun t n => S n ∩ {a | f n a ≤ t n}
  have ex : ∀ n, ∃ t : ℝ, cnt w (S1 fun _ => t) n ≤ ρ * cnt w S n ∧ ρ * cnt w S n ≤ cnt w (S2 fun _ => t) n := fun n => by
    let V : Finset ℝ := (univ.image (f n)).filter fun t => ρ * cnt w S n ≤ cnt w (S2 fun _ => t) n
    have Vne : V.Nonempty := by
      obtain ⟨a0, _, h0⟩ := exists_max_image univ (f n) univ_nonempty
      refine ⟨f n a0, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩⟩
      have : cnt w (S2 fun _ => f n a0) n = cnt w S n := cnt_congr w (Set.inter_eq_left.mpr fun a _ => h0 a (mem_univ _))
      rw [this]; exact mul_le_of_le_one_left (cnt_nn w S n) r1
    refine ⟨V.min' Vne, ?_, (mem_filter.mp (V.min'_mem Vne)).2⟩
    by_cases h : (univ.filter fun a => f n a < V.min' Vne).Nonempty
    · obtain ⟨a0, ha, h0⟩ := exists_max_image _ (f n) h
      have ha := (mem_filter.mp ha).2
      have : cnt w (S1 fun _ => V.min' Vne) n ≤ cnt w (S2 fun _ => f n a0) n := cnt_mono w fun a h1 => ⟨h1.1, h0 a (mem_filter.mpr ⟨mem_univ _, h1.2⟩)⟩
      refine this.trans (le_of_lt ?_)
      by_contra hc
      exact absurd (V.min'_le _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ a0), not_lt.mp hc⟩)) (not_le.mpr ha)
    · have : cnt w (S1 fun _ => V.min' Vne) n = 0 := sum_eq_zero fun a _ => if_neg fun h1 => h ⟨a, mem_filter.mpr ⟨mem_univ _, h1.2⟩⟩
      rw [this]; exact mul_nonneg r0 (cnt_nn w S n)
  choose t h1 h2 using ex
  refine ⟨((t : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ), ?_, ?_⟩
  all_goals
    have e : ∀ F : Set (Pt A), (loeb w).real (E ∩ F) = (loeb w).real (int S ∩ F) := fun F => by
      refine measureReal_congr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with a ha
      exact ⟨fun h => ⟨by by_contra h2; exact ha (Or.inl ⟨h.1, h2⟩), h.2⟩, fun h => ⟨by by_contra h2; exact ha (Or.inr ⟨h.1, h2⟩), h.2⟩⟩
    have e' : (loeb w).real E = ulim (cnt w S) := by rw [← loeb_real]; exact measureReal_congr (measure_symmDiff_eq_zero_iff.mp hS)
  · have i1 : int S ∩ {a | g a < ((t : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)} = int (S1 t) := by
      rw [show int (S1 t) = int S ∩ int (fun n => {a | f n a < t n}) from (int_inter _ _).symm]
      congr 1; ext a; rw [Set.mem_setOf_eq, hf]; exact Germ.coe_lt
    rw [e, i1, loeb_real, e']
    exact le_of_tendsto_of_tendsto' (cnt_tendsto w _) ((cnt_tendsto w S).const_mul ρ) fun n => (cnt_congr w rfl).le.trans (h1 n)
  · have i1 : int S ∩ {a | g a ≤ ((t : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)} = int (S2 t) := by
      rw [show int (S2 t) = int S ∩ int (fun n => {a | f n a ≤ t n}) from (int_inter _ _).symm]
      congr 1; ext a; rw [Set.mem_setOf_eq, hf]; exact Germ.coe_le
    rw [e, i1, loeb_real, e']
    exact le_of_tendsto_of_tendsto' ((cnt_tendsto w S).const_mul ρ) (cnt_tendsto w _) fun n => (h2 n).trans (cnt_congr w rfl).le
end Shapes.Loeb
#print axioms Shapes.Loeb.approx
#print axioms Shapes.Loeb.level
