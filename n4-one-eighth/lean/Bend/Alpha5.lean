import Bend.Alpha

/-!
# P1080, section 5, steps 5 and 1: hubs of type (alpha) carry only null many members
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- a vector that is not perpendicular to any of finitely many given vectors `≠ 0` -/
lemma avoid (W : Finset (Fin 4 → ℝ)) : ∃ e : Fin 4 → ℝ, ∀ w ∈ W, w ≠ 0 → ∑ i, e i * w i ≠ 0 := by
  classical
  let P : (Fin 4 → ℝ) → Polynomial ℝ := fun w => ∑ i : Fin 4, Polynomial.C (w i) * Polynomial.X ^ (i : ℕ)
  have co : ∀ w (i : Fin 4), (P w).coeff i = w i := fun w i => by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; rw [if_neg fun h => hj (Fin.ext h).symm, mul_zero]
    · simp
  have P0 : ∀ w, w ≠ 0 → P w ≠ 0 := fun w hw h => hw (funext fun i => by rw [← co w i, h]; simp)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((W.filter fun w => w ≠ 0).biUnion fun w => (P w).roots.toFinset)
  refine ⟨fun i => t ^ (i : ℕ), fun w hw h0 h => ht ?_⟩
  refine mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hw, h0⟩, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (P0 w h0)).mpr ?_)⟩
  rw [Polynomial.IsRoot, ← h]
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-! ### choice of a sequence -/
section select
variable {M : ℕ → Type} [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] (w : Wt M)

/-- **a sequence of points in general position**: `R i j k` holds for all `i, j` and almost all `k` -/
lemma select {G : Set (Pt M)} (hG : loeb w G ≠ 0) (D : Pt M → Pt M → Prop) (irr : ∀ i, ¬ D i i) (hD : ∀ i, ∀ᵐ j ∂(loeb w), D i j)
    (R : Pt M → Pt M → Pt M → Prop) (sy : ∀ i j k, R i j k → R j i k) (hR : ∀ i j, ∀ᵐ k ∂(loeb w), R i j k)
    {E : Set (Pt fun n => (M n × M n) × M n)} (hE : MeasurableSet E) (hRE : ∀ i j k, R i j k ↔ pr (pr i j) k ∈ E) :
    ∃ x : ℕ → Pt M, (∀ n, x n ∈ G) ∧ (∀ i j, i < j → D (x i) (x j)) ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → R (x i) (x j) (x k) := by
  classical
  let A2 : Pt M → Pt M → Prop := fun i k => ∀ᵐ j ∂(loeb w), R i j k
  let A1 : Pt M → Prop := fun k => ∀ᵐ i ∂(loeb w), A2 i k
  have F1 : ∀ i, ∀ᵐ k ∂(loeb w), A2 i k := fun i => by
    let φ : ∀ n, M n × M n → (M n × M n) × M n := fun n p => ((i n, p.1), p.2)
    have := ae_swap w w (meas_mp φ hE) (ae_of_all _ fun j => (hR i j).mono fun k hk => (hRE i j k).mp hk)
    exact this.mono fun k hk => hk.mono fun j hj => (hRE i j k).mpr hj
  have F2 : ∀ᵐ k ∂(loeb w), A1 k := by
    -- pairs `(i, k)` with `A2`
    let ψ : ∀ n, (M n × M n) × M n → (M n × M n) × M n := fun n p => ((p.1.1, p.2), p.1.2)
    have m1 := meas_sec w (prW w w) (meas_mp ψ hE.compl)
    have mS : MeasurableSet {p : Pt fun n => M n × M n | loeb w (pr p ⁻¹' (mp ψ ⁻¹' Eᶜ)) = 0} := m1 (measurableSet_singleton 0)
    have e : ∀ i k, A2 i k ↔ pr i k ∈ {p : Pt fun n => M n × M n | loeb w (pr p ⁻¹' (mp ψ ⁻¹' Eᶜ)) = 0} := fun i k => by
      show (∀ᵐ j ∂(loeb w), R i j k) ↔ loeb w _ = 0
      rw [ae_iff]
      have : {j | ¬ R i j k} = pr (pr i k) ⁻¹' (mp ψ ⁻¹' Eᶜ) := by ext j; exact not_congr (hRE i j k)
      rw [this]
    have := ae_swap w w mS (ae_of_all _ fun i => (F1 i).mono fun k hk => (e i k).mp hk)
    exact this.mono fun k hk => hk.mono fun i hi => (e i k).mpr hi
  -- finite parts
  let I : Finset (Pt M) → Prop := fun S => (∀ i ∈ S, i ∈ G ∧ A1 i) ∧ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → A2 i j) ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → R i j k
  have step : ∀ S : Finset (Pt M), I S → ∃ y, y ∉ S ∧ (∀ i ∈ S, D i y) ∧ y ∈ G ∧ I (insert y S) := fun S ⟨h1, h2, h3⟩ => by
    have a1 : ∀ᵐ y ∂(loeb w), ∀ i ∈ S, A2 i y ∧ A2 y i ∧ D i y := (Filter.eventually_all_finset S).mpr fun i hi => ((F1 i).and ((h1 i hi).2.and (hD i)))
    have a2 : ∀ᵐ y ∂(loeb w), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j y ∧ R i y j := (Filter.eventually_all_finset S).mpr fun i hi => (Filter.eventually_all_finset S).mpr fun j hj => by
      by_cases e : i = j
      · exact ae_of_all _ fun _ h => absurd e h
      · exact ((hR i j).and (h2 i hi j hj e)).mono fun y hy _ => hy
    obtain ⟨y, hyG, b1, b2, b3⟩ : ∃ y ∈ G, (∀ i ∈ S, A2 i y ∧ A2 y i ∧ D i y) ∧ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j y ∧ R i y j) ∧ A1 y := by
      by_contra hc
      exact hG (null_ae (a1.and (a2.and F2)) fun y hy h => hc ⟨y, hy, h⟩)
    have yS : y ∉ S := fun h => irr y (b1 y h).2.2
    refine ⟨y, yS, fun i hi => (b1 i hi).2.2, hyG, fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi j hj k hk hij hik hjk => ?_⟩
    · rcases mem_insert.mp hi with e | hi'
      · rw [e]; exact ⟨hyG, b3⟩
      · exact h1 i hi'
    · rcases mem_insert.mp hi with e | hi'
      · rcases mem_insert.mp hj with e' | hj'
        · exact absurd (e.trans e'.symm) hij
        · rw [e]; exact (b1 j hj').2.1
      · rcases mem_insert.mp hj with e' | hj'
        · rw [e']; exact (b1 i hi').1
        · exact h2 i hi' j hj' hij
    · rcases mem_insert.mp hi with e | hi'
      · rcases mem_insert.mp hj with e' | hj'
        · exact absurd (e.trans e'.symm) hij
        rcases mem_insert.mp hk with e' | hk'
        · exact absurd (e.trans e'.symm) hik
        rw [e]; exact sy _ _ _ (b2 j hj' k hk' hjk).2
      · rcases mem_insert.mp hj with e | hj'
        · rcases mem_insert.mp hk with e' | hk'
          · exact absurd (e.trans e'.symm) hjk
          rw [e]; exact (b2 i hi' k hk' hik).2
        · rcases mem_insert.mp hk with e | hk'
          · rw [e]; exact (b2 i hi' j hj' hij).1
          exact h3 i hi' j hj' k hk' hij hik hjk
  haveI : Nonempty (Pt M) := ⟨fun n => Classical.arbitrary _⟩
  choose! nx n1 n2 n3 n4 using step
  let f : ℕ → {S : Finset (Pt M) // I S} := fun n => Nat.rec ⟨∅, by simp [I]⟩ (fun _ S => ⟨insert (nx S.1) S.1, n4 S.1 S.2⟩) n
  let x : ℕ → Pt M := fun n => nx (f n).1
  have fs : ∀ n, (f (n + 1)).1 = insert (x n) (f n).1 := fun n => rfl
  have fm : ∀ {m n}, m ≤ n → (f m).1 ⊆ (f n).1 := fun {m n} h => by
    induction h with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (by rw [fs]; exact subset_insert _ _)
  have xm : ∀ {i n}, i < n → x i ∈ (f n).1 := fun {i n} h => fm (Nat.succ_le_of_lt h) (by rw [fs]; exact mem_insert_self _ _)
  have xne : ∀ i j, i ≠ j → x i ≠ x j := fun i j h e => by
    rcases lt_or_gt_of_ne h with h | h
    · have := n1 (f j).1 (f j).2; exact this (by rw [show nx (f j).1 = x i from e.symm]; exact xm h)
    · have := n1 (f i).1 (f i).2; exact this (by rw [show nx (f i).1 = x j from e]; exact xm h)
  refine ⟨x, fun n => n3 (f n).1 (f n).2, fun i j h => n2 (f j).1 (f j).2 _ (xm h), fun i j k h1 h2 h3 => ?_⟩
  have a1 := xm (i := i) (n := i + j + k + 1) (by omega)
  have a2 := xm (i := j) (n := i + j + k + 1) (by omega)
  have a3 := xm (i := k) (n := i + j + k + 1) (by omega)
  exact (f (i + j + k + 1)).2.2.2 _ a1 _ a2 _ a3 (xne _ _ h1) (xne _ _ h2) (xne _ _ h3)
end select

namespace Sys
variable {Y : Sys}

/-- `q_i p_j - p_i q_j` -/
noncomputable def D2 (p q : Fin 4 → K) (i j : Pt Y.X) : K := Y.vX q i * Y.vX p j - Y.vX p i * Y.vX q j
/-- the determinant of `(q, p, e)` at three hubs -/
noncomputable def D3 (p q e : Fin 4 → K) (i j k : Pt Y.X) : K := D2 p q i j * Y.vX e k - D2 p q i k * Y.vX e j + D2 p q j k * Y.vX e i

/-- a third form such that three used hubs with different `p/q` never lie on a line of the picture `(q, p, e)` -/
lemma third (p q : Fin 4 → K) : ∃ e : Fin 4 → K, ∀ i j k : Pt Y.M, D2 p q (Y.pX i) (Y.pX j) ≠ 0 → D2 p q (Y.pX i) (Y.pX k) ≠ 0 → D2 p q (Y.pX j) (Y.pX k) ≠ 0 →
    D3 p q e (Y.pX i) (Y.pX j) (Y.pX k) ≠ 0 := by
  classical
  obtain ⟨f, f1, _⟩ := Y.rep p
  obtain ⟨g, g1, _⟩ := Y.rep q
  let P : ∀ n, Y.M n → ℝ := fun n i => ∑ j, f n j * Y.px n (Y.x n i) j
  let Q : ∀ n, Y.M n → ℝ := fun n i => ∑ j, g n j * Y.px n (Y.x n i) j
  let d : ∀ n, Y.M n → Y.M n → ℝ := fun n i j => Q n i * P n j - P n i * Q n j
  let W : ∀ n, Y.M n → Y.M n → Y.M n → Fin 4 → ℝ := fun n i j k l => d n i j * Y.px n (Y.x n k) l - d n i k * Y.px n (Y.x n j) l + d n j k * Y.px n (Y.x n i) l
  choose e he using fun n => avoid (univ.image fun t : Y.M n × Y.M n × Y.M n => W n t.1 t.2.1 t.2.2)
  refine ⟨fun l => ((fun n => e n l : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ), fun i j k h1 h2 h3 h0 => ?_⟩
  have eD : ∀ i j : Pt Y.M, D2 p q (Y.pX i) (Y.pX j) = ((fun n => d n (i n) (j n) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := fun i j => by
    unfold D2; rw [f1, f1, g1, g1]; rfl
  have eV : ∀ i : Pt Y.M, Y.vX (fun l => ((fun n => e n l : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)) (Y.pX i) =
      ((fun n => ∑ l, e n l * Y.px n (Y.x n (i n)) l : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := fun i => by
    simp only [vX, Fin.sum_univ_four]; rfl
  have e3 : D3 p q (fun l => ((fun n => e n l : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)) (Y.pX i) (Y.pX j) (Y.pX k) =
      ((fun n => ∑ l, e n l * W n (i n) (j n) (k n) l : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := by
    unfold D3
    rw [eD, eD, eD, eV, eV, eV]
    refine Eq.trans (b := ((fun n => d n (i n) (j n) * (∑ l, e n l * Y.px n (Y.x n (k n)) l) - d n (i n) (k n) * (∑ l, e n l * Y.px n (Y.x n (j n)) l) + d n (j n) (k n) * ∑ l, e n l * Y.px n (Y.x n (i n)) l : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)) rfl ?_
    congr 1; funext n
    simp only [W, Fin.sum_univ_four]; ring
  have nz : ∀ i j : Pt Y.M, D2 p q (Y.pX i) (Y.pX j) ≠ 0 → ∀ᶠ n in (U : Filter ℕ), d n (i n) (j n) ≠ 0 := fun i j h => by
    rw [eD] at h
    exact Ultrafilter.eventually_not.mpr fun h' => h (Germ.coe_eq.mpr h')
  rw [e3] at h0
  have h0 : ∀ᶠ n in (U : Filter ℕ), ∑ l, e n l * W n (i n) (j n) (k n) l = 0 := Germ.coe_eq.mp h0
  obtain ⟨n, a1, a2, a3, a0⟩ := ((nz i j h1).and ((nz i k h2).and ((nz j k h3).and h0))).exists
  have ne : ∀ i j : Y.M n, d n i j ≠ 0 → Y.x n i ≠ Y.x n j := fun i j h e => h (by simp only [d, P, Q]; rw [e]; ring)
  have li := Y.gen n (i n) (j n) (k n) (ne _ _ a1) (ne _ _ a2) (ne _ _ a3)
  refine he n _ (mem_image.mpr ⟨(i n, j n, k n), mem_univ _, rfl⟩) (fun hW => a1 ?_) a0
  have := Fintype.linearIndependent_iff.mp li ![d n (j n) (k n), - d n (i n) (k n), d n (i n) (j n)] (by
    rw [Fin.sum_univ_three]
    funext l
    have := congrFun hW l
    simp only [W, Pi.zero_apply] at this
    simp; linarith) 2
  simpa using this

/-- the form that vanishes at the hubs `i, j` -/
noncomputable def lij (p q e : Fin 4 → K) (i j : Pt Y.X) : Fin 4 → K := fun l => (Y.vX p i * Y.vX e j - Y.vX e i * Y.vX p j) * q l
  - (Y.vX q i * Y.vX e j - Y.vX e i * Y.vX q j) * p l + D2 p q i j * e l
lemma v_lij (p q e : Fin 4 → K) (i j k : Pt Y.X) : Y.vX (lij p q e i j) k = D3 p q e i j k := by
  have : Y.vX (lij p q e i j) k = (Y.vX p i * Y.vX e j - Y.vX e i * Y.vX p j) * Y.vX q k - (Y.vX q i * Y.vX e j - Y.vX e i * Y.vX q j) * Y.vX p k + D2 p q i j * Y.vX e k := by
    unfold lij
    generalize Y.vX p i * Y.vX e j - Y.vX e i * Y.vX p j = α
    generalize Y.vX q i * Y.vX e j - Y.vX e i * Y.vX q j = β
    generalize D2 p q i j = γ
    simp only [vX, Fin.sum_univ_four]; ring
  rw [this]; unfold D3 D2; ring

set_option maxHeartbeats 2000000 in
/-- **step 5** -/
theorem Al.false {p q : Fin 4 → K} {c d : K} {E : Set (Pt Y.M)} (h : Y.Al p q c d E) : False := by
  classical
  obtain ⟨e, he⟩ := third (Y := Y) p q
  let y : Pt Y.M → K := fun m => Y.rt p q (Y.pX m)
  have iy : Int y := Y.irtm p q
  let R : Pt Y.M → Pt Y.M → Pt Y.M → Prop := fun i j k => i ∈ E → j ∈ E → k ∈ E → s (y i) ≠ s (y j) →
    cl E p (lij p q e (Y.pX i) (Y.pX j)) (Y.pX k) ∨ cl E q (lij p q e (Y.pX i) (Y.pX j)) (Y.pX k)
  have far : ∀ i ∈ E, ∀ᵐ k ∂Y.mM, s (y i) ≠ s (y k) := fun i hi =>
    (measure_eq_zero_iff_ae_notMem.mp (Y.pull_x0 (h.sm i hi))).mono fun k hk h' => hk h'.symm
  have D2ne : ∀ i ∈ E, ∀ j ∈ E, s (y i) ≠ s (y j) → D2 p q (Y.pX i) (Y.pX j) ≠ 0 := fun i hi j hj hs h0 => hs (by
    have a := h.nzq i hi; have b := h.nzq j hj
    have : y i = y j := by
      simp only [y, rt]; rw [div_eq_div_iff a b]; unfold D2 at h0; linear_combination -h0
    rw [this])
  have hR : ∀ i j, ∀ᵐ k ∂Y.mM, R i j k := fun i j => by
    by_cases hh : i ∈ E ∧ j ∈ E ∧ s (y i) ≠ s (y j)
    · obtain ⟨hi, hj, hs⟩ := hh
      have nz : ∀ᵐ m ∂Y.mM, m ∈ E → Y.vX (lij p q e (Y.pX i) (Y.pX j)) (Y.pX m) ≠ 0 := by
        filter_upwards [far i hi, far j hj] with m h1 h2 hm
        rw [v_lij]
        exact he i j m (D2ne i hi j hj hs) (D2ne i hi m hm h1) (D2ne j hj m hm h2)
      filter_upwards [h.step3 _ nz] with k hk _ _ hkE _ using hk hkE
    · exact ae_of_all _ fun k h1 h2 _ h3 => absurd ⟨h1, h2, h3⟩ hh
  have sy : ∀ i j k, R i j k → R j i k := fun i j k hr h1 h2 h3 h4 => by
    have neg : ∀ x : Pt Y.X, Y.vX (lij p q e (Y.pX j) (Y.pX i)) x = - Y.vX (lij p q e (Y.pX i) (Y.pX j)) x := fun x => by rw [v_lij, v_lij]; unfold D3 D2; ring
    have tr : ∀ r : Fin 4 → K, cl E r (lij p q e (Y.pX i) (Y.pX j)) (Y.pX k) → cl E r (lij p q e (Y.pX j) (Y.pX i)) (Y.pX k) := fun r hc h0 => hc (by
      refine measure_mono_null (Set.inter_subset_inter_right _ (Set.preimage_mono fun x (hx : ap _ _) => ?_)) h0
      show ap _ _
      unfold rt at hx ⊢
      rw [neg, neg, neg_div, neg_div]; exact hx.neg)
    exact (hr h2 h1 h3 (Ne.symm h4)).imp (tr p) (tr q)
  -- measurability of `R` in all three points
  let pi : ∀ n, (Y.M n × Y.M n) × Y.M n → Y.M n := fun n t => t.1.1
  let pj : ∀ n, (Y.M n × Y.M n) × Y.M n → Y.M n := fun n t => t.1.2
  let pk : ∀ n, (Y.M n × Y.M n) × Y.M n → Y.M n := fun n t => t.2
  have mc : ∀ r : Fin 4 → K, MeasurableSet {t | cl E r (lij p q e (Y.pX (mp pi t)) (Y.pX (mp pj t))) (Y.pX (mp pk t))} := fun r => by
    -- internal function of `(i, j, k)` and a fourth point
    let G : (∀ n, ((Y.M n × Y.M n) × Y.M n) × Y.M n → Y.M n) → Pt (fun n => ((Y.M n × Y.M n) × Y.M n) × Y.M n) → K := fun κ u =>
      D3 p q e (Y.pX (mp (fun n u => pi n u.1) u)) (Y.pX (mp (fun n u => pj n u.1) u)) (Y.pX (mp κ u)) / Y.vX r (Y.pX (mp κ u))
    have iv : ∀ (v : Fin 4 → K) (κ : ∀ n, ((Y.M n × Y.M n) × Y.M n) × Y.M n → Y.M n), Int fun u => Y.vX v (Y.pX (mp κ u)) := fun v κ => (Y.iXm v).comp κ
    have iG : ∀ κ, Int (G κ) := fun κ => by
      refine Int.div ?_ (iv r κ)
      unfold D3 D2
      exact ((((iv q _).mul (iv p _)).sub ((iv p _).mul (iv q _))).mul (iv e _)).sub ((((iv q _).mul (iv p _)).sub ((iv p _).mul (iv q _))).mul (iv e _)) |>.add
        ((((iv q _).mul (iv p _)).sub ((iv p _).mul (iv q _))).mul (iv e _))
    have mA := ((meas_mp (fun n (u : ((Y.M n × Y.M n) × Y.M n) × Y.M n) => u.2)) h.con.mE).inter (meas_ap (iG fun n u => u.2) (iG fun n u => pk n u.1))
    have := meas_sec (uniM Y.Z Y.cM) (prW (prW (uniM Y.Z Y.cM) (uniM Y.Z Y.cM)) (uniM Y.Z Y.cM)) mA
    have h2 := this (measurableSet_singleton 0).compl
    refine (congrArg MeasurableSet (Set.ext fun t => ?_)).mpr h2
    refine not_congr ?_
    show Y.mM _ = 0 ↔ Y.mM _ = 0
    refine Eq.congr_left (congrArg _ (Set.ext fun m => and_congr Iff.rfl ?_))
    show ap (Y.vX _ _ / _) (Y.vX _ _ / _) ↔ ap (D3 _ _ _ _ _ _ / _) (D3 _ _ _ _ _ _ / _)
    rw [v_lij, v_lij]; rfl
  have mR : MeasurableSet {t | R (mp pi t) (mp pj t) (mp pk t)} := by
    have m1 := meas_mp pi h.con.mE; have m2 := meas_mp pj h.con.mE; have m3 := meas_mp pk h.con.mE
    have m4 := (meas_seq (iy.comp pi) (iy.comp pj)).compl
    have := (((m1.inter m2).inter (m3.inter m4)).compl).union ((mc p).union (mc q))
    refine (congrArg MeasurableSet (Set.ext fun t => ?_)).mpr this
    simp only [R, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
    tauto
  let F : Pt Y.M → Pt Y.M → Prop := fun i j => i ∈ E → s (y i) ≠ s (y j)
  obtain ⟨x, x1, x2, x3⟩ := select (uniM Y.Z Y.cM) (G := E) h.con.pos (fun i j => ¬ (i ∈ E ∧ s (y i) = s (y j)) ∧ (i = j → False)) (fun i hi => hi.2 rfl) (fun i => by
    have pt : ∀ᵐ j ∂Y.mM, (i = j → False) := by
      have h0 := pull_le Y.Z (π := Y.a) (ψ := Y.b) Y.cA Y.cB Y.ab Y.cM {b | ∀ᶠ n in (U : Filter ℕ), b n = Y.pA i n}
      rw [uni_point] at h0
      exact (measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h0)).mono fun j hj e => hj (by rw [← e]; exact Eventually.of_forall fun _ => rfl)
    by_cases hi : i ∈ E
    · filter_upwards [far i hi, pt] with j h1 h2 using ⟨fun h3 => h1 h3.2, h2⟩
    · filter_upwards [pt] with j h2 using ⟨fun h3 => hi h3.1, h2⟩) R sy hR mR (fun i j k => Iff.rfl)
  -- colours
  have ds : ∀ i j, i ≠ j → s (y (x i)) ≠ s (y (x j)) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact fun h2 => (x2 i j h1).1 ⟨x1 i, h2⟩
    · exact fun h2 => (x2 j i h1).1 ⟨x1 j, h2.symm⟩
  let col : ℕ → ℕ → ℕ → Prop := fun i j k => cl E p (lij p q e (Y.pX (x i)) (Y.pX (x j))) (Y.pX (x k))
  obtain ⟨i, j, k, l, ij, jk, kl, g1, g2, g3⟩ := ramsey (C := Bool × Bool × Bool × Bool × Bool) fun i j k =>
    (decide (s (y (x i)) < s (y (x j))), decide (s (y (x j)) < s (y (x k))), decide (col j k i), decide (col i k j), decide (col i j k))
  simp only [Prod.mk.injEq, decide_eq_decide] at g1 g2 g3
  -- the numbers
  let t : ℕ → K := fun i => y (x i)
  let h' : ℕ → K := fun i => Y.vX e (Y.pX (x i)) / Y.vX q (Y.pX (x i))
  let qq : ℕ → K := fun i => Y.vX q (Y.pX (x i))
  let dd : ℕ → ℕ → ℕ → K := fun i j k => (t j - t i) * h' k - (t k - t i) * h' j + (t k - t j) * h' i
  have q0 : ∀ i, qq i ≠ 0 := fun i => h.nzq _ (x1 i)
  have t0 : ∀ i, t i ≠ 0 := fun i => div_ne_zero (h.nzp _ (x1 i)) (h.nzq _ (x1 i))
  have D3e : ∀ i j k, D3 p q e (Y.pX (x i)) (Y.pX (x j)) (Y.pX (x k)) = qq i * qq j * qq k * dd i j k := fun i j k => by
    have a := q0 i; have b := q0 j; have c := q0 k
    simp only [qq] at a b c
    simp only [D3, D2, dd, t, y, rt, h', qq]; field_simp
  have dd0 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → dd i j k ≠ 0 := fun i j k h1 h2 h3 h0 => by
    refine he (x i) (x j) (x k) (D2ne _ (x1 i) _ (x1 j) (ds i j h1)) (D2ne _ (x1 i) _ (x1 k) (ds i k h2)) (D2ne _ (x1 j) _ (x1 k) (ds j k h3)) ?_
    rw [D3e, h0, mul_zero]
  have rq : ∀ i j k, Y.rt (lij p q e (Y.pX (x i)) (Y.pX (x j))) q (Y.pX (x k)) = dd i j k * (qq i * qq j) := fun i j k => by
    unfold rt; rw [v_lij, D3e]; rw [div_eq_iff (q0 k)]; ring
  have rp : ∀ i j k, Y.rt (lij p q e (Y.pX (x i)) (Y.pX (x j))) p (Y.pX (x k)) = dd i j k / t k * (qq i * qq j) := fun i j k => by
    unfold rt; rw [v_lij, D3e, div_eq_iff (h.nzp _ (x1 k))]
    have a : Y.vX p (Y.pX (x k)) = t k * qq k := by simp only [t, y, rt, qq]; rw [div_mul_cancel₀ _ (h.nzq _ (x1 k))]
    rw [a]; have := t0 k; field_simp
  -- the law for two hubs `k, l` against one pair `i, j`
  have law : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → (col i j k ↔ col i j l) →
      if decide (col i j k) = true then ap (dd i j l / t l) (dd i j k / t k) else ap (dd i j l) (dd i j k) := fun i j k l h1 h2 h3 h4 h5 hc => by
    have c0 : (qq i * qq j)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (q0 i) (q0 j))
    have c1 : ∀ z : K, z * (qq i * qq j) * (qq i * qq j)⁻¹ = z := fun z => mul_inv_cancel_right₀ (mul_ne_zero (q0 i) (q0 j)) z
    by_cases hk : col i j k
    · rw [if_pos (decide_eq_true hk)]
      have := (h.uniq _ (hc.mp hk) hk).mulr c0
      rwa [rp, rp, c1, c1] at this
    · rw [if_neg (by simpa using hk)]
      have k1 := (x3 i j k h1 h2 h3 (x1 i) (x1 j) (x1 k) (ds i j h1)).resolve_left hk
      have k2 := (x3 i j l h1 h4 h5 (x1 i) (x1 j) (x1 l) (ds i j h1)).resolve_left fun h6 => hk (hc.mpr h6)
      have u : ap (Y.rt (lij p q e (Y.pX (x i)) (Y.pX (x j))) q (Y.pX (x l))) (Y.rt (lij p q e (Y.pX (x i)) (Y.pX (x j))) q (Y.pX (x k))) :=
        h.swap.uniq (lij p q e (Y.pX (x i)) (Y.pX (x j))) k2 k1
      have := u.mulr c0
      rwa [rq, rq, c1, c1] at this
  have nij : i ≠ j := ij.ne; have nik : i ≠ k := (ij.trans jk).ne; have nil : i ≠ l := (ij.trans (jk.trans kl)).ne
  have njk : j ≠ k := jk.ne; have njl : j ≠ l := (jk.trans kl).ne; have nkl : k ≠ l := kl.ne
  have r1 : ∀ i j k, dd i k j = - dd i j k := fun i j k => by simp only [dd]; ring
  have r2 : ∀ i j k, dd j k i = dd i j k := fun i j k => by simp only [dd]; ring
  have L3 := law i j k l nij nik njk nil njl g1.2.2.2.2
  have L2 := law i l j k nil nij njl.symm nik nkl.symm g2.2.2.2.1
  have L1 := law k l i j nkl nik.symm nil.symm njk.symm njl.symm g3.2.2.1
  refine four (t1 := t i) (t2 := t j) (t3 := t k) (t4 := t l) (a := dd i j k) (b := dd i j l) (c := dd i k l) (d := dd j k l) (e1 := decide (col k l i)) (e2 := decide (col i l j)) (e3 := decide (col i j k)) (t0 i) (t0 l) (dd0 i j k nij nik njk) (dd0 j k l njk njl nkl)
    (by simp only [dd]; ring) (by simp only [dd]; ring) L3 ?_ ?_ ?_
  · split_ifs at L2 ⊢
    · have := L2.neg; rw [r1 i k l, r1 i j l, neg_div, neg_div, neg_neg, neg_neg] at this; exact this
    · have := L2.neg; rw [r1 i k l, r1 i j l, neg_neg, neg_neg] at this; exact this
  · split_ifs at L1 ⊢
    · rw [r2 j k l, r2 i k l] at L1; exact L1
    · rw [r2 j k l, r2 i k l] at L1; exact L1
  · by_cases o : s (t i) < s (t j)
    · have o2 : s (t i) < s (t k) := g2.1.mp o
      have o3 : s (t j) < s (t k) := g3.1.mp o2
      have o4 : s (t j) < s (t l) := g1.2.1.mp o3
      exact Or.inr ⟨o, o3, g2.2.1.mp o4⟩
    · have o2 : ¬ s (t i) < s (t k) := fun h => o (g2.1.mpr h)
      have o3 : ¬ s (t j) < s (t k) := fun h => o2 (g3.1.mpr h)
      have o4 : ¬ s (t j) < s (t l) := fun h => o3 (g1.2.1.mpr h)
      have o5 : ¬ s (t k) < s (t l) := fun h => o4 (g2.2.1.mpr h)
      exact Or.inl ⟨lt_of_le_of_ne (not_lt.mp o) (ds j i nij.symm), lt_of_le_of_ne (not_lt.mp o3) (ds k j njk.symm), lt_of_le_of_ne (not_lt.mp o5) (ds l k nkl.symm)⟩
end Sys
end Shapes.Loeb
#print axioms Shapes.Loeb.Sys.Al.false
