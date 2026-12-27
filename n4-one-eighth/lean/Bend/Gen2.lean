import Bend.Cls2

/-!
# Generic sequences, exchange of the order of "almost all" for four points
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- **a generic sequence**: a relation that holds for almost all `a`, then almost all `b`, `c`, `d` -/
lemma gen_seq {α : Type*} [MeasurableSpace α] {μ : Measure α} {W : Set α} (h0 : μ W ≠ 0) (R : α → α → α → α → Prop) (h : ∀ᵐ a ∂μ, a ∈ W → ∀ᵐ b ∂μ, b ∈ W → ∀ᵐ c ∂μ, c ∈ W → ∀ᵐ d ∂μ, d ∈ W → R a b c d) :
    ∃ u : ℕ → α, (∀ i, u i ∈ W) ∧ ∀ i j k l, i < j → j < k → k < l → R (u i) (u j) (u k) (u l) := by
  classical
  obtain ⟨a0, -⟩ : ∃ a, a ∈ W := by
    by_contra hc; push Not at hc
    exact h0 (by rw [Set.eq_empty_iff_forall_notMem.mpr hc]; exact measure_empty)
  let G3 : α → α → α → Prop := fun a b c => ∀ᵐ d ∂μ, d ∈ W → R a b c d
  let G2 : α → α → Prop := fun a b => ∀ᵐ c ∂μ, c ∈ W → G3 a b c
  let G1 : α → Prop := fun a => ∀ᵐ b ∂μ, b ∈ W → G2 a b
  -- what is asked of the `n`-th point
  let Φ : ∀ n : ℕ, (∀ i, i < n → α) → α → Prop := fun n f x => x ∈ W ∧ G1 x ∧ (∀ i (hi : i < n), G2 (f i hi) x) ∧ (∀ i (hi : i < n) j (hj : j < n), i < j → G3 (f i hi) (f j hj) x) ∧
    ∀ i (hi : i < n) j (hj : j < n) k (hk : k < n), i < j → j < k → R (f i hi) (f j hj) (f k hk) x
  let u : ℕ → α := fun n => WellFounded.fix (r := (· < ·)) Nat.lt_wfRel.wf (fun n f => if h : ∃ x, Φ n f x then h.choose else a0) n
  have hu : ∀ n, u n = if h : ∃ x, Φ n (fun i _ => u i) x then h.choose else a0 := fun n => WellFounded.fix_eq _ _ _
  have key : ∀ n, Φ n (fun i _ => u i) (u n) := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have ex : ∃ x, Φ n (fun i _ => u i) x := by
        have e2 : ∀ᵐ x ∂μ, ∀ i : Fin n, x ∈ W → G2 (u i) x := ae_all_iff.mpr fun i => (ih i i.2).2.1
        have e3 : ∀ᵐ x ∂μ, ∀ i j : Fin n, i < j → x ∈ W → G3 (u i) (u j) x := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
          by_cases hij : i < j
          · filter_upwards [(ih j j.2).2.2.1 i hij] with x hx _ using hx
          · exact ae_of_all _ fun _ h => absurd h hij
        have e4 : ∀ᵐ x ∂μ, ∀ i j k : Fin n, i < j → j < k → x ∈ W → R (u i) (u j) (u k) x := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => by
          by_cases hij : i < j ∧ j < k
          · filter_upwards [(ih k k.2).2.2.2.1 i (hij.1.trans hij.2) j hij.2 hij.1] with x hx _ _ using hx
          · exact ae_of_all _ fun _ h h' => absurd ⟨h, h'⟩ hij
        by_contra hc; push Not at hc
        refine h0 (null_ae (h.and (e2.and (e3.and e4))) fun x hx ⟨h1, h2, h3, h4⟩ => ?_)
        exact hc x ⟨hx, h1 hx, fun i hi => h2 ⟨i, hi⟩ hx, fun i hi j hj hij => h3 ⟨i, hi⟩ ⟨j, hj⟩ hij hx, fun i hi j hj k hk hij hjk => h4 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk hx⟩
      rw [hu n, dif_pos ex]; exact ex.choose_spec
  exact ⟨u, fun i => (key i).1, fun i j k l h1 h2 h3 => (key l).2.2.2.2 i (h1.trans (h2.trans h3)) j (h2.trans h3) k h3 h1 h2⟩

/-- a permutation that keeps the weights keeps null sets -/
lemma perm_null {C D : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)] [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)] (w : Wt C) (w' : Wt D) (e : ∀ n, C n ≃ D n) (h : ∀ n c, w.v n c = w'.v n (e n c))
    {E : Set (Pt D)} (h0 : loeb w' E = 0) : loeb w (mp (fun n => e n) ⁻¹' E) = 0 := by
  classical
  refine nonpos_iff_eq_zero.mp ((loeb_push_le (fun n => e n) (fun n d => ?_) E).trans_eq h0)
  simp only [push]
  rw [sum_eq_single_of_mem ((e n).symm d) (mem_univ _) fun c _ hc => if_neg fun h1 => hc (by rw [← h1, Equiv.symm_apply_apply]), if_pos (Equiv.apply_symm_apply _ _), h, Equiv.apply_symm_apply]

section meas
variable {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
/-- the weight zero -/
def w0 : Wt A := ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => by simp⟩
lemma mae (w : Wt B) {E : Set (Pt fun n => A n × B n)} (hE : MeasurableSet E) : MeasurableSet {a : Pt A | ∀ᵐ b ∂(loeb w), pr a b ∈ E} := (meas_sec w w0 hE.compl) (measurableSet_singleton 0)
lemma mne (w : Wt B) {E : Set (Pt fun n => A n × B n)} (hE : MeasurableSet E) : MeasurableSet {a : Pt A | loeb w (pr a ⁻¹' E) ≠ 0} := ((meas_sec w w0 hE) (measurableSet_singleton 0)).compl
lemma ae_pr (w : Wt A) (w' : Wt B) {E : Set (Pt fun n => A n × B n)} (hE : MeasurableSet E) : (∀ᵐ a ∂(loeb w), ∀ᵐ b ∂(loeb w'), pr a b ∈ E) ↔ loeb (prW w w') Eᶜ = 0 := by
  rw [(sl1 w w').null hE.compl]
  refine eventually_congr (Eventually.of_forall fun a => ?_)
  rw [sl1_at w w' a hE.compl]; rfl
end meas
end Shapes.Loeb
