import Bend.Dim21
import Bend.Num21

/-!
# P1082, section 8 in another way: the scale is chosen in the finite world (this replaces Lemmas 2, 6, 11, 12)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

lemma dot_sum {ι : Type} (t : Finset ι) (c : ι → ℝ) (v : ι → Fin 5 → ℝ) (w : Fin 5 → ℝ) : dot (∑ k ∈ t, c k • v k) w = ∑ k ∈ t, c k * dot (v k) w := by
  classical
  induction t using Finset.induction with
  | empty => simp [dot]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, dot_add, dot_smul, ih]

/-- two rows minus combinations of earlier rows are independent -/
lemma rows_li {g : Fin 5 → Fin 5 → ℝ} (h : (Matrix.of g).det ≠ 0) (l l' : Fin 5 → ℝ) (h3 : l 3 = 0) (h4 : l 4 = 0) (h3' : l' 3 = 0) (h4' : l' 4 = 0) :
    LinearIndependent ℝ ![g 3 - ∑ k, l k • g k, g 4 - ∑ k, l' k • g k] := by
  have li : LinearIndependent ℝ g := Matrix.linearIndependent_rows_of_det_ne_zero h
  rw [LinearIndependent.pair_iff]
  intro s t e
  have li := Fintype.linearIndependent_iff.mp li
  have e' : ∑ k, (s * ((if k = 3 then 1 else 0) - l k) + t * ((if k = 4 then 1 else 0) - l' k)) • g k = 0 := by
    rw [← e]
    simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
  have a := li _ e' 3; have b := li _ e' 4
  simp [h3, h4, h3', h4'] at a b
  exact ⟨a, b⟩

namespace Ctx
variable {Y : Ctx} {u : Fin 5 → Fin 5 → K}

lemma inv_sq_small : Tendsto (fun n => (1 : ℝ) / (Y.Z.N n * Y.Z.N n)) U (𝓝 0) := by
  have t : Tendsto (fun n => (1 : ℝ) / Y.Z.N n) U (𝓝 0) := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp Y.Z.lim).mono_left U_le
  have := t.mul t; rw [mul_zero] at this
  exact this.congr fun n => by rw [div_mul_div_comm, one_mul]

lemma mass_t (S : ∀ n, Finset (Y.M n)) : Tendsto (fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n)) U (𝓝 (Y.mM.real (int fun n => (S n : Set (Y.M n))))) := by
  have := cnt_tendsto (uniM Y.Z Y.cM) fun n => (S n : Set (Y.M n))
  rw [mM_int]
  simpa only [show cnt (uniM Y.Z Y.cM) (fun n => (S n : Set (Y.M n))) = fun n => (#(S n) : ℝ) / (Y.Z.N n * Y.Z.N n) from funext fun n => Y.cnt_uni S n] using this

set_option maxHeartbeats 1000000 in
/-- **the scale**: a new form that is finite on nearly all of `E` and near no base form on nearly all of `E` -/
theorem select {d : ℕ} (d3 : d ≤ 3) (hu : Matrix.det (u : Matrix (Fin 5) (Fin 5) K) ≠ 0) {E : Set (Pt Y.M)} (mE : MeasurableSet E) (E0 : Y.mM E ≠ 0)
    (fin : ∀ m ∈ E, ∀ i k, Fi (Y.val i (u k) (Y.pi i m))) :
    ∃ (j : Fin 5) (c : Fin 5 → K), d ≤ j ∧ c j ≠ 0 ∧ 0.9995 * Y.mM.real E ≤ Y.mM.real (E ∩ {m | ∀ i, Fi (Y.val i (∑ k, c k • u k) (Y.pi i m))}) ∧
      ∀ r : Fin 5 → ℝ, (∀ k : Fin 5, d ≤ k → r k = 0) →
        Y.mM.real (E ∩ {m | ∀ i, Fi (Y.val i (∑ k, c k • u k) (Y.pi i m)) ∧ st (Y.val i (∑ k, c k • u k) (Y.pi i m)) = dot r (Y.ub u i (Y.pi i m))}) ≤ 0.9995 * Y.mM.real E := by
  classical
  choose f f1 f2 using fun k => Y.rep (u k)
  let g : ℕ → Matrix (Fin 5) (Fin 5) ℝ := fun n => Matrix.of fun k l => f k n l
  have gd : ∀ᶠ n in (U : Filter ℕ), (g n).det ≠ 0 := det_rep f1 hu
  obtain ⟨T0, hT0⟩ := approx (uniM Y.Z Y.cM) mE
  obtain ⟨T, hT⟩ := int_fin T0
  have aT : ∀ᵐ m ∂Y.mM, m ∈ E ↔ m ∈ int fun n => (T n : Set (Y.M n)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hT0] with m hm
    rw [hT, Set.mem_symmDiff] at hm; tauto
  have eT : Y.mM.real E = Y.mM.real (int fun n => (T n : Set (Y.M n))) := measureReal_congr (eventuallyEq_set.mpr aT)
  have e0 : 0 < Y.mM.real E := ENNReal.toReal_pos E0 (measure_ne_top _ _)
  have big := mass_lt T (c := Y.mM.real E / 2) (by rw [← eT]; linarith)
  -- values
  let p : ∀ n, Fin 5 → Y.M n → Fin 3 → ℝ := fun n k m i => dot (f k n) (Y.pt i n (Y.φ i n m))
  let L : ∀ n, (Fin 5 → ℝ) →ₗ[ℝ] (Y.M n → Fin 3 → ℝ) := fun n =>
    { toFun := fun l m i => ∑ k : Fin 5, (if (k : ℕ) < d then l k else 0) * p n k m i
      map_add' := fun l l' => by ext m i; simp only [Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by split_ifs <;> ring
      map_smul' := fun t l => by ext m i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]; exact sum_congr rfl fun k _ => by split_ifs <;> ring }
  let kn : ℕ → ℕ := fun n => ⌈0.9995 * (#(T n) : ℝ)⌉₊
  have kle : ∀ n, kn n ≤ #(T n) := fun n => Nat.ceil_le.mpr (by have : (0 : ℝ) ≤ #(T n) := Nat.cast_nonneg _; linarith)
  let good : Fin 5 → ℕ → Prop := fun j n => ∃ l D, 0 < D ∧ (∃ G ⊆ T n, kn n ≤ #G ∧ ∀ m ∈ G, ∀ c, |p n j m c - L n l m c| ≤ D) ∧ ∀ l', ∀ G ⊆ T n, (∀ m ∈ G, ∀ c, |p n j m c - L n l' m c| ≤ D / 2) → #G < kn n
  have one : ∀ᶠ n in (U : Filter ℕ), good 3 n ∨ good 4 n := by
    have t0 : ∀ᶠ n in (U : Filter ℕ), 4 < Y.mM.real E / 2 * Y.Z.N n := by
      obtain ⟨n0, hn0⟩ := exists_nat_gt (4 / (Y.mM.real E / 2))
      filter_upwards [U_le (Y.Z.lim.eventually_ge_atTop n0)] with n hn
      have : (n0 : ℝ) ≤ Y.Z.N n := by exact_mod_cast hn
      rw [div_lt_iff₀ (by linarith)] at hn0; nlinarith
    filter_upwards [gd, big, t0] with n h1 h2 h3
    rcases pick (T n) (p n 3) (L n) (kle n) with ⟨l, G, hG, hk, hl⟩ | h
    swap; · exact Or.inl h
    rcases pick (T n) (p n 4) (L n) (kle n) with ⟨l', G', hG', hk', hl'⟩ | h
    swap; · exact Or.inr h
    exfalso
    have li := rows_li (g := fun k => f k n) h1 (fun k => if (k : ℕ) < d then l k else 0) (fun k => if (k : ℕ) < d then l' k else 0) (if_neg (by show ¬ 3 < d; omega)) (if_neg (by show ¬ 4 < d; omega)) (if_neg (by show ¬ 3 < d; omega)) (if_neg (by show ¬ 4 < d; omega))
    have few := Y.pl n _ _ li (G ∩ G') fun m hm i => by
      obtain ⟨m1, m2⟩ := mem_inter.mp hm
      constructor
      · rw [sub_eq_add_neg, dot_add, dot_neg, dot_sum]; have := hl m m1 i; exact add_neg_eq_zero.mpr this
      · rw [sub_eq_add_neg, dot_add, dot_neg, dot_sum]; have := hl' m m2 i; exact add_neg_eq_zero.mpr this
    have c1 := card_union_add_card_inter G G'
    have c2 := card_le_card (union_subset hG hG')
    have c3 := Nat.le_ceil (0.9995 * (#(T n) : ℝ))
    have k1 : (kn n : ℝ) ≤ #G := by exact_mod_cast hk
    have k2 : (kn n : ℝ) ≤ #G' := by exact_mod_cast hk'
    have c1' : (#(G ∪ G') : ℝ) + #(G ∩ G') = #G + #G' := by exact_mod_cast c1
    have c2' : (#(G ∪ G') : ℝ) ≤ #(T n) := by exact_mod_cast c2
    have few' : (#(G ∩ G') : ℝ) ≤ 2 * Y.Z.N n := by exact_mod_cast few
    have p0 : (0 : ℝ) < Y.Z.N n := by exact_mod_cast Y.Z.pos n
    change 0.9995 * (#(T n) : ℝ) ≤ kn n at c3
    nlinarith
  obtain ⟨j, j3, hj⟩ : ∃ j : Fin 5, 3 ≤ (j : ℕ) ∧ ∀ᶠ n in (U : Filter ℕ), good j n := by
    rcases Ultrafilter.eventually_or.mp one with h | h
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
  have dj : d ≤ (j : ℕ) := d3.trans j3
  have tot : ∀ n, ∃ (l : Fin 5 → ℝ) (D : ℝ) (G : Finset (Y.M n)), 0 < D ∧ (good j n → G ⊆ T n ∧ kn n ≤ #G ∧ (∀ m ∈ G, ∀ c, |p n j m c - L n l m c| ≤ D) ∧ ∀ l', ∀ G ⊆ T n, (∀ m ∈ G, ∀ c, |p n j m c - L n l' m c| ≤ D / 2) → #G < kn n) := fun n => by
    by_cases h : good j n
    · obtain ⟨l, D, D0, ⟨G, h1, h2, h3⟩, h4⟩ := h; exact ⟨l, D, G, D0, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, 1, ∅, one_pos, fun h' => absurd h' h⟩
  choose l D G0 D0 hg using tot
  let c : Fin 5 → K := fun k => (((fun n => if k = j then (D n)⁻¹ else if (k : ℕ) < d then -(l n k) / D n else 0) : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
  have cj : c j ≠ 0 := fun h => by
    have : ∀ᶠ n in (U : Filter ℕ), (if j = j then (D n)⁻¹ else if (j : ℕ) < d then -(l n j) / D n else 0) = 0 := Germ.coe_eq.mp h
    obtain ⟨n, hn⟩ := this.exists
    rw [if_pos rfl] at hn; exact (inv_pos.mpr (D0 n)).ne' hn
  -- the values of the new form
  have vf : ∀ i m, Y.val i (∑ k, c k • u k) (Y.pi i m) = ((fun n => (p n j (m n) i - L n (l n) (m n) i) / D n : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := fun i m => by
    rw [val_sum]
    have e1 : ∀ k, Y.val i (u k) (Y.pi i m) = ((fun n => p n k (m n) i : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := fun k => f2 k i _
    simp only [e1]
    have := germ_dot (fun k n => if k = j then (D n)⁻¹ else if (k : ℕ) < d then -(l n k) / D n else 0) (fun k n => p n k (m n) i)
    refine this.symm.trans (congrArg _ (funext fun n => ?_))
    show ∑ k, (if k = j then (D n)⁻¹ else if (k : ℕ) < d then -(l n k) / D n else 0) * p n k (m n) i = (p n j (m n) i - ∑ k : Fin 5, (if (k : ℕ) < d then l n k else 0) * p n k (m n) i) / D n
    have e2 : ∀ k : Fin 5, (if k = j then (D n)⁻¹ else if (k : ℕ) < d then -(l n k) / D n else 0) * p n k (m n) i = (if k = j then p n k (m n) i / D n else 0) - (if (k : ℕ) < d then l n k else 0) * p n k (m n) i / D n := fun k => by
      by_cases h1 : k = j
      · have : ¬ (k : ℕ) < d := by rw [h1]; omega
        rw [if_pos h1, if_pos h1, if_neg this]; ring
      · rw [if_neg h1, if_neg h1]; split_ifs <;> ring
    rw [sum_congr rfl fun k _ => e2 k, sum_sub_distrib, sum_ite_eq' univ j, if_pos (mem_univ _), sub_div, sum_div]
  refine ⟨j, c, dj, cj, ?_, fun r hr => ?_⟩
  · -- nearly all members have finite values
    have m1 : 0.9995 * Y.mM.real E ≤ Y.mM.real (int fun n => (G0 n : Set (Y.M n))) := by
      rw [eT]
      refine le_of_tendsto_of_tendsto ((mass_t T).const_mul _) (mass_t G0) (hj.mono fun n hn => ?_)
      have p0 : (0 : ℝ) < Y.Z.N n := by exact_mod_cast Y.Z.pos n
      show 0.9995 * ((#(T n) : ℝ) / (Y.Z.N n * Y.Z.N n)) ≤ (#(G0 n) : ℝ) / (Y.Z.N n * Y.Z.N n)
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (kn n : ℝ) ≤ #(G0 n) := by exact_mod_cast (hg n hn).2.1
      exact (Nat.le_ceil _).trans this
    refine m1.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [aT] with m hm h
    refine ⟨hm.mpr ?_, fun i => ?_⟩
    · filter_upwards [h, hj] with n h1 h2 using (hg n h2).1 h1
    · rw [vf]; refine fi_of_le (k := 1) (Germ.coe_le.mpr ?_)
      filter_upwards [h, hj] with n h1 h2
      have := (hg n h2).2.2.1 (m n) h1 i
      show |(p n j (m n) i - L n (l n) (m n) i) / D n| ≤ ((1 : ℕ) : ℝ)
      rw [Nat.cast_one, abs_div, abs_of_pos (D0 n), div_le_one (D0 n)]; exact this
  · -- a single piece
    let R : ∀ n, Finset (Y.M n) := fun n => (T n).filter fun m => ∀ i, |p n j m i - L n (l n + D n • r) m i| ≤ D n / 2
    have sub : ∀ᵐ m ∂Y.mM, m ∈ (E ∩ {m | ∀ i, Fi (Y.val i (∑ k, c k • u k) (Y.pi i m)) ∧ st (Y.val i (∑ k, c k • u k) (Y.pi i m)) = dot r (Y.ub u i (Y.pi i m))}) → m ∈ int fun n => (R n : Set (Y.M n)) := by
      filter_upwards [aT] with m hm ⟨h1, h2⟩
      have h3 : ∀ i, ∀ᶠ n in (U : Filter ℕ), |p n j (m n) i - L n (l n + D n • r) (m n) i| ≤ D n / 2 := fun i => by
        obtain ⟨h4, h5⟩ := h2 i
        have s1 : Sm (Y.val i (∑ k, c k • u k) (Y.pi i m) - Y.val i (cb r u) (Y.pi i m)) := (sm_iff (h4.sub (fi_cb (fin m h1 i)))).mpr (by rw [st_sub h4 (fi_cb (fin m h1 i)), st_cb (fin m h1 i), h5, sub_self])
        have s2 := sm_lt s1 (r := 1 / 2) (by norm_num)
        have e3 : Y.val i (cb r u) (Y.pi i m) = ((fun n => ∑ k, r k * p n k (m n) i : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := by
          rw [val_cb]
          have e1 : ∀ k, Y.val i (u k) (Y.pi i m) = ((fun n => p n k (m n) i : ℕ → ℝ) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) := fun k => f2 k i _
          simp only [e1]; exact (germ_dot (fun k _ => r k) (fun k n => p n k (m n) i)).symm
        rw [vf, e3] at s2
        have s2 : ∀ᶠ n in (U : Filter ℕ), |(p n j (m n) i - L n (l n) (m n) i) / D n - ∑ k, r k * p n k (m n) i| < 1 / 2 := Germ.coe_lt.mp s2
        refine s2.mono fun n hn => ?_
        have e4 : p n j (m n) i - L n (l n + D n • r) (m n) i = D n * ((p n j (m n) i - L n (l n) (m n) i) / D n - ∑ k, r k * p n k (m n) i) := by
          have : L n r (m n) i = ∑ k, r k * p n k (m n) i := by
            show ∑ k : Fin 5, (if (k : ℕ) < d then r k else 0) * p n k (m n) i = _
            refine sum_congr rfl fun k _ => ?_
            by_cases h : (k : ℕ) < d
            · rw [if_pos h]
            · rw [if_neg h, hr k (not_lt.mp h)]
          rw [map_add, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, this]
          have := (D0 n).ne'; field_simp; ring
        rw [e4, abs_mul, abs_of_pos (D0 n)]
        have := mul_le_mul_of_nonneg_left hn.le (D0 n).le; linarith
      filter_upwards [hm.mp h1, eventually_all.mpr h3] with n h4 h5
      exact mem_coe.mpr (mem_filter.mpr ⟨h4, h5⟩)
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ?_
    show Y.mM.real (int fun n => (R n : Set (Y.M n))) ≤ _
    rw [eT]
    have t : Tendsto (fun n => 0.9995 * ((#(T n) : ℝ) / (Y.Z.N n * Y.Z.N n)) + 1 / (Y.Z.N n * Y.Z.N n)) U (𝓝 (0.9995 * Y.mM.real (int fun n => (T n : Set (Y.M n))) + 0)) := ((mass_t T).const_mul _).add inv_sq_small
    rw [add_zero] at t
    refine le_of_tendsto_of_tendsto (mass_t R) t (hj.mono fun n hn => ?_)
    have p0 : (0 : ℝ) < Y.Z.N n := by exact_mod_cast Y.Z.pos n
    show (#(R n) : ℝ) / (Y.Z.N n * Y.Z.N n) ≤ 0.9995 * ((#(T n) : ℝ) / (Y.Z.N n * Y.Z.N n)) + 1 / (Y.Z.N n * Y.Z.N n)
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : #(R n) < kn n := (hg n hn).2.2.2 _ (R n) (filter_subset _ _) fun m hm => (mem_filter.mp hm).2
    have h2 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 0.9995 * (#(T n) : ℝ))).le
    have h3 : (#(R n) : ℝ) ≤ kn n := by exact_mod_cast h1.le
    exact h3.trans h2
end Ctx
end Shapes.Loeb
