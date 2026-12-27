import Bend.Sel21
import Bend.Order21

/-!
# P1082: the box with nearly the largest ratio, and the contradiction (this replaces the relative entropies of section 7)
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-- `v ↦ dot c v` -/
def dotL (c : Fin 5 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun := dot c
  map_add' v w := by rw [dot_comm, dot_add, dot_comm v, dot_comm w]
  map_smul' t v := by rw [dot_comm, dot_smul, dot_comm v]; rfl

lemma dotL_ex (f : (Fin 5 → ℝ) →ₗ[ℝ] ℝ) : ∃ c, ∀ v, f v = dot c v := ⟨fun k => f (Pi.single k 1), fun v => by
  conv_lhs => rw [← LinearMap.sum_single_apply (fun _ => ℝ) v]
  rw [map_sum]; refine sum_congr rfl fun k _ => ?_
  have : (Pi.single k (v k) : Fin 5 → ℝ) = v k • Pi.single k (1 : ℝ) := by ext l; simp [Pi.single_apply]
  show f (Pi.single k (v k)) = f (Pi.single k 1) * v k
  rw [this, map_smul, smul_eq_mul, mul_comm]⟩

namespace Ctx
variable {Y : Ctx} {u : Fin 5 → Fin 5 → K}

lemma mub' (u : Fin 5 → Fin 5 → K) (i) (c : Fin 5 → ℝ) : Measurable fun y => dot c (Y.ub u i y) := Finset.measurable_sum _ fun k _ => (meas_st (Y.iv i (u k))).const_mul _

/-- the smallest subspace for one group -/
lemma small_V (i : Fin 3) {G : Set (Pt Y.M)} (mG : MeasurableSet G) (G0 : Y.mM G ≠ 0) : ∃ G' ⊆ G, MeasurableSet G' ∧ Y.mM G' ≠ 0 ∧ ∃ V : Submodule ℝ (Fin 5 → ℝ),
    (∀ m ∈ G', Y.ub u i (Y.pi i m) ∈ V) ∧ ∀ c, Y.mM (G' ∩ {m | dot c (Y.ub u i (Y.pi i m)) = 0}) ≠ 0 → ∀ v ∈ V, dot c v = 0 := by
  classical
  have ex : ∃ k, ∃ (G' : Set (Pt Y.M)) (V : Submodule ℝ (Fin 5 → ℝ)), G' ⊆ G ∧ MeasurableSet G' ∧ Y.mM G' ≠ 0 ∧ (∀ m ∈ G', Y.ub u i (Y.pi i m) ∈ V) ∧ Module.finrank ℝ V = k :=
    ⟨_, G, ⊤, Set.Subset.rfl, mG, G0, fun _ _ => trivial, rfl⟩
  obtain ⟨G', V, h1, h2, h3, h4, h5⟩ := Nat.find_spec ex
  refine ⟨G', h1, h2, h3, V, h4, fun c hc v hv => ?_⟩
  by_contra hh
  have lt : Module.finrank ℝ (V ⊓ LinearMap.ker (dotL c) : Submodule ℝ (Fin 5 → ℝ)) < Module.finrank ℝ V := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne inf_le_left fun e => hh (by
      have : v ∈ V ⊓ LinearMap.ker (dotL c) := by rw [e]; exact hv
      exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp this).2))
  rw [h5] at lt
  exact Nat.find_min ex lt ⟨_, _, Set.inter_subset_left.trans h1, h2.inter ((mdot u i c) (measurableSet_singleton 0)), hc, fun m hm => Submodule.mem_inf.mpr ⟨h4 m hm.1, LinearMap.mem_ker.mpr (show dotL c (Y.ub u i (Y.pi i m)) = 0 from hm.2)⟩, rfl⟩

variable (Y) in
/-- a base with the smallest subspaces of the three groups -/
structure Gd (d : ℕ) (u : Fin 5 → Fin 5 → K) (G : Set (Pt Y.M)) (V : Fin 3 → Submodule ℝ (Fin 5 → ℝ)) : Prop extends Y.Base d u G where
  nc : ∀ m ∈ G, NoCut (Y.ub u 0 (Y.pi 0 m)) (Y.ub u 1 (Y.pi 1 m)) (Y.ub u 2 (Y.pi 2 m))
  mem : ∀ m ∈ G, ∀ i, Y.ub u i (Y.pi i m) ∈ V i
  thin : ∀ i c, Y.mM (G ∩ {m | dot c (Y.ub u i (Y.pi i m)) = 0}) ≠ 0 → ∀ v ∈ V i, dot c v = 0

lemma exists_Gd {d : ℕ} {G : Set (Pt Y.M)} (h : Y.Base d u G) : ∃ G' V, Y.Gd d u G' V := by
  obtain ⟨G1, s1, m1, n1, p1⟩ := trim h.mG h.G0 (P := fun m => NoCut (Y.ub u 0 (Y.pi 0 m)) (Y.ub u 1 (Y.pi 1 m)) (Y.ub u 2 (Y.pi 2 m))) ((noCut Y u).mono fun m hm hG => hm (h.fin m hG))
  obtain ⟨G2, s2, m2, n2, V0, a0, b0⟩ := small_V (u := u) 0 m1 n1
  obtain ⟨G3, s3, m3, n3, V1, a1, b1⟩ := small_V (u := u) 1 m2 n2
  obtain ⟨G4, s4, m4, n4, V2, a2, b2⟩ := small_V (u := u) 2 m3 n3
  refine ⟨G4, ![V0, V1, V2], h.mono (s4.trans (s3.trans (s2.trans s1))) m4 n4, fun m hm => p1 m (s2 (s3 (s4 hm))), fun m hm i => ?_, fun i c hc => ?_⟩
  · fin_cases i; exacts [a0 m (s3 (s4 hm)), a1 m (s4 hm), a2 m hm]
  · have mo : ∀ {A B : Set (Pt Y.M)} {C}, A ⊆ B → Y.mM (A ∩ C) ≠ 0 → Y.mM (B ∩ C) ≠ 0 := fun s h h' => h (measure_mono_null (Set.inter_subset_inter_left _ s) h')
    fin_cases i; exacts [b0 c (mo (s4.trans s3) hc), b1 c (mo s4 hc), b2 c hc]

namespace Gd
variable {d : ℕ} {G : Set (Pt Y.M)} {V : Fin 3 → Submodule ℝ (Fin 5 → ℝ)}

lemma used_mem (h : Y.Gd d u G V) {i} {y : Pt (Y.P i)} (hy : y ∈ Y.used G i) : Y.ub u i y ∈ V i ∧ ∀ k, Fi (Y.val i (u k) y) := by
  obtain ⟨m, hm, e⟩ := Y.used_ex hy
  have ek : ∀ k, Y.val i (u k) (Y.pi i m) = Y.val i (u k) y := fun k => e.ev (Y.iv i (u k))
  have e2 : Y.ub u i (Y.pi i m) = Y.ub u i y := funext fun k => congrArg st (ek k)
  exact ⟨e2 ▸ h.mem m hm i, fun k => ek k ▸ h.fin m hm i k⟩

lemma used_thin (h : Y.Gd d u G V) {i} {E : Set (Pt (Y.P i))} (mE : MeasurableSet E) (s : E ⊆ Y.used G i) (h0 : Y.mu i E ≠ 0) {c} (hc : ∀ y ∈ E, dot c (Y.ub u i y) = 0) : ∀ v ∈ V i, dot c v = 0 :=
  h.thin i c fun hz => Y.used_pos h.mG mE s h0 (measure_mono_null (Set.inter_subset_inter_right _ fun m hm => hc _ hm) hz)

lemma supp (h : Y.Gd d u G V) {i} {v} (hv : v ∈ V i) {k : Fin 5} (hk : d ≤ k) : v k = 0 := by
  have := h.thin i (Pi.single k 1) (fun hz => h.G0 (measure_mono_null (show G ⊆ G ∩ {m | dot (Pi.single k 1) (Y.ub u i (Y.pi i m)) = 0} from fun m hm => ⟨hm, ?_⟩) hz)) v hv
  · simpa [dot, Pi.single_apply] using this
  · show dot (Pi.single k 1) (Y.ub u i (Y.pi i m)) = 0
    have : Y.ub u i (Y.pi i m) k = 0 := (h.inf m hm i k hk).st
    simpa [dot, Pi.single_apply] using this

/-- a form that is `0` on the subspaces of two groups is `0` -/
lemma two (h : Y.Gd d u G V) {i j : Fin 3} (hij : i ≠ j) {c : Fin 5 → ℝ} (hc : ∀ k : Fin 5, d ≤ k → c k = 0) (hi : ∀ v ∈ V i, dot c v = 0) (hj : ∀ v ∈ V j, dot c v = 0) : c = 0 := by
  by_contra c0
  refine h.G0 (measure_mono_null (show G ⊆ G ∩ {m | ∀ i, dot c (Y.ub u i (Y.pi i m)) = 0} from fun m hm => ⟨hm, ?_⟩) (h.gen c hc c0))
  exact NoCut.third (p := fun i => Y.ub u i (Y.pi i m)) (h.nc m hm) (h.par m hm) hij (hi _ (h.mem m hm i)) (hj _ (h.mem m hm j))

lemma sup (h : Y.Gd d u G V) {i j : Fin 3} (hij : i ≠ j) {v : Fin 5 → ℝ} (hv : ∀ k : Fin 5, d ≤ k → v k = 0) : ∃ a ∈ V i, ∃ b ∈ V j, a + b = v := by
  classical
  rw [← Submodule.mem_sup]
  by_contra hh
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hh
  obtain ⟨c, hc⟩ := dotL_ex f
  let c' : Fin 5 → ℝ := fun k => if (k : ℕ) < d then c k else 0
  have e : ∀ w : Fin 5 → ℝ, (∀ k : Fin 5, d ≤ k → w k = 0) → dot c' w = dot c w := fun w hw => sum_congr rfl fun k _ => by
    by_cases hk : (k : ℕ) < d
    · simp only [c', if_pos hk]
    · rw [hw k (not_lt.mp hk), mul_zero, mul_zero]
  have z : ∀ w ∈ V i ⊔ V j, f w = 0 := fun w hw => LinearMap.mem_ker.mp (f2 hw)
  have := h.two hij (c := c') (fun k hk => if_neg (not_lt.mpr hk)) (fun w hw => by rw [e w fun k hk => h.supp hw hk, ← hc]; exact z w (Submodule.mem_sup_left hw))
    fun w hw => by rw [e w fun k hk => h.supp hw hk, ← hc]; exact z w (Submodule.mem_sup_right hw)
  refine f1 ?_
  rw [hc, ← e v hv, this]; simp [dot]
end Gd

/-! ### boxes -/
/-- the members with corners in the three sets -/
def bx (G : Set (Pt Y.M)) (S : ∀ i, Set (Pt (Y.P i))) : Set (Pt Y.M) := G ∩ {m | ∀ i, Y.pi i m ∈ S i}
/-- size of a box -/
noncomputable def W (S : ∀ i, Set (Pt (Y.P i))) : ℝ := om ((Y.mu 0).real (S 0) * (Y.mu 1).real (S 1) * (Y.mu 2).real (S 2))

lemma mbx {G : Set (Pt Y.M)} {S : ∀ i, Set (Pt (Y.P i))} (mG : MeasurableSet G) (mS : ∀ i, MeasurableSet (S i)) : MeasurableSet (bx G S) := by
  unfold bx; simp only [Set.setOf_forall]; exact mG.inter (MeasurableSet.iInter fun i => Y.mpi i (mS i))

lemma W_nn (S : ∀ i, Set (Pt (Y.P i))) : 0 ≤ W S := om_nn (by positivity)

/-- a box has at most as many members as its size -/
lemma bx_le {G : Set (Pt Y.M)} {S : ∀ i, Set (Pt (Y.P i))} (mS : ∀ i, MeasurableSet (S i)) : Y.mM.real (bx G S) ≤ W S := by
  set ν := Y.mM.real (bx G S)
  have ν0 : 0 ≤ ν := measureReal_nonneg
  have h1 : ν ≤ (Y.mu 0).real (S 0) * (Y.mu 1).real (S 1) := Y.rectR (by decide) (mS 0) (mS 1) fun m hm => ⟨hm.2 0, hm.2 1⟩
  have h2 : ν ≤ (Y.mu 0).real (S 0) * (Y.mu 2).real (S 2) := Y.rectR (by decide) (mS 0) (mS 2) fun m hm => ⟨hm.2 0, hm.2 2⟩
  have h3 : ν ≤ (Y.mu 1).real (S 1) * (Y.mu 2).real (S 2) := Y.rectR (by decide) (mS 1) (mS 2) fun m hm => ⟨hm.2 1, hm.2 2⟩
  have a0 : 0 ≤ (Y.mu 0).real (S 0) := measureReal_nonneg
  have b0 : 0 ≤ (Y.mu 1).real (S 1) := measureReal_nonneg
  have x0 : 0 ≤ (Y.mu 2).real (S 2) := measureReal_nonneg
  unfold W om
  set a := (Y.mu 0).real (S 0); set b := (Y.mu 1).real (S 1); set x := (Y.mu 2).real (S 2)
  have e1 : (a * b * x) ^ (2 / 3 : ℝ) = ((a * b * x) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e2 : ν = (ν ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ν0]; norm_num
  rw [e1, e2]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  calc ν ^ 3 = ν * ν * ν := by ring
    _ ≤ a * b * (a * x) * (b * x) := mul_le_mul (mul_le_mul h1 h2 ν0 (by positivity)) h3 ν0 (by positivity)
    _ = _ := by ring

/-- **a box with nearly the largest ratio** -/
theorem best {G : Set (Pt Y.M)} (mG : MeasurableSet G) (G0 : Y.mM G ≠ 0) {κ : ℝ} (κ0 : 0 < κ) (κ1 : κ < 1) : ∃ (S : ∀ i, Set (Pt (Y.P i))) (ρ : ℝ), (∀ i, MeasurableSet (S i) ∧ S i ⊆ Y.used G i) ∧
    0 < W S ∧ 0 < ρ ∧ (1 - κ) * (ρ * W S) ≤ Y.mM.real (bx G S) ∧ ∀ T : ∀ i, Set (Pt (Y.P i)), (∀ i, MeasurableSet (T i) ∧ T i ⊆ Y.used G i) → Y.mM.real (bx G T) ≤ ρ * W T := by
  let R : Set ℝ := {t | ∃ S : ∀ i, Set (Pt (Y.P i)), (∀ i, MeasurableSet (S i) ∧ S i ⊆ Y.used G i) ∧ 0 < W S ∧ t = Y.mM.real (bx G S) / W S}
  have bd : BddAbove R := ⟨1, by rintro _ ⟨S, hS, w, rfl⟩; exact (div_le_one w).mpr (bx_le fun i => (hS i).1)⟩
  have pU : 0 < Y.mM.real (bx G (Y.used G)) := by
    refine ENNReal.toReal_pos (fun hz => G0 ?_) (measure_ne_top _ _)
    have h : ∀ᵐ m ∂Y.mM, m ∈ G → ∀ i, Y.pi i m ∈ Y.used G i := (ae_all_iff.mpr fun i => Y.used_ae mG i).mono fun m hm hG i => hm i hG
    rw [← nonpos_iff_eq_zero, ← hz]; exact measure_mono_ae (h.mono fun m hm hG => ⟨hG, hm hG⟩)
  have mU : ∀ i, MeasurableSet (Y.used G i) ∧ Y.used G i ⊆ Y.used G i := fun i => ⟨Y.mused mG i, Set.Subset.rfl⟩
  have wU : 0 < W (Y.used G) := pU.trans_le (bx_le fun i => (mU i).1)
  have ne : R.Nonempty := ⟨_, Y.used G, mU, wU, rfl⟩
  have ρ0 : 0 < sSup R := lt_of_lt_of_le (div_pos pU wU) (le_csSup bd ⟨_, mU, wU, rfl⟩)
  obtain ⟨_, ⟨S, hS, wS, rfl⟩, lt⟩ := exists_lt_of_lt_csSup ne (show (1 - κ) * sSup R < sSup R by nlinarith)
  refine ⟨S, sSup R, hS, wS, ρ0, ?_, fun T hT => ?_⟩
  · rw [lt_div_iff₀ wS] at lt; linarith
  · rcases (W_nn T).eq_or_lt with h | h
    · rw [← h, mul_zero, h]; exact bx_le fun i => (hT i).1
    · have := le_csSup bd ⟨T, hT, h, rfl⟩; rwa [div_le_iff₀ h] at this

/-- size of a part of a box -/
lemma W_ratio {S T : ∀ i, Set (Pt (Y.P i))} (h : ∀ i, 0 < (Y.mu i).real (S i)) :
    W T = W S * om ((Y.mu 0).real (T 0) / (Y.mu 0).real (S 0) * ((Y.mu 1).real (T 1) / (Y.mu 1).real (S 1)) * ((Y.mu 2).real (T 2) / (Y.mu 2).real (S 2))) := by
  unfold W
  rw [← om_mul (by positivity) (by positivity)]
  congr 1
  have := (h 0).ne'; have := (h 1).ne'; have := (h 2).ne'; field_simp

lemma W_pos {S : ∀ i, Set (Pt (Y.P i))} (h : 0 < W S) (i) : 0 < (Y.mu i).real (S i) := by
  refine lt_of_le_of_ne measureReal_nonneg fun e => ?_
  have : (Y.mu 0).real (S 0) * (Y.mu 1).real (S 1) * (Y.mu 2).real (S 2) = 0 := by
    match i, e with
    | 0, e => rw [← e]; ring
    | 1, e => rw [← e]; ring
    | 2, e => rw [← e]; ring
  unfold W at h; rw [this] at h; simp [om] at h
end Ctx

lemma Grp.reps {ι L : Type} [DecidableEq ι] {J : Finset ι} (F : ι → L) : ∃ T ⊆ J, Set.InjOn F T ∧ ∀ r ∈ J, ∃ t ∈ T, F t = F r := by
  classical
  have s : Set.SurjOn F (J : Set ι) ((J.image F : Finset L) : Set L) := by rw [coe_image]; exact Set.surjOn_image F J
  obtain ⟨T, h1, h2, h3⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (J : Set ι) (J.image F) s
  exact ⟨T, by exact_mod_cast h1, h2, fun r hr => by have := mem_image_of_mem F hr; rw [← h3] at this; exact mem_image.mp this⟩

/-- the boxes of two groups fill at most the whole product -/
lemma Grp.sum_le {ι L L' : Type} [DecidableEq ι] {J : Finset ι} {F : ι → L} {F' : ι → L'} {a a' : ι → ℝ} (h : Grp J F a) (h' : Grp J F' a')
    (inj : ∀ r ∈ J, ∀ r' ∈ J, F r = F r' → F' r = F' r' → r = r') : ∑ r ∈ J, a r * a' r ≤ 1 := by
  obtain ⟨T, s, n, c⟩ := Grp.reps (J := J) F
  obtain ⟨T', s', n', c'⟩ := Grp.reps (J := J) F'
  have := (abs_nonneg _).trans (h.pair h' inj s n c s' n' c' (η := 1 - ∑ r ∈ J, a r * a' r) (by linarith) (P := fun _ => True) (P' := fun _ => True) (fun _ _ _ _ _ => Iff.rfl) fun _ _ _ _ _ => Iff.rfl)
  linarith
end Shapes.Loeb
