import Bend.StatementM
import Bend.Raw2

/-!
# P1099, section 1: members with dependent corners are few; a small movement into general position keeps the others
-/
open Finset Filter Topology
namespace Shapes.Bend
variable {A B X : Type}

/-- all corners -/
def Vec.pt (C : Vec A B X) : A ⊕ B ⊕ X → E5 := Sum.elim C.a (Sum.elim C.b C.x)
def grp : A ⊕ B ⊕ X → Fin 3 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

/-- movement of the coordinates 2 and 3 -/
noncomputable def bump (s t : ℝ) : E5 := WithLp.toLp 2 ![0, 0, s, t, 0]
noncomputable def Vec.mv (C : Vec A B X) (w : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ)) : Vec A B X :=
  ⟨fun i => C.a i + bump (w.1 (.inl i)) (w.2 (.inl i)), fun j => C.b j + bump (w.1 (.inr (.inl j))) (w.2 (.inr (.inl j))), fun k => C.x k + bump (w.1 (.inr (.inr k))) (w.2 (.inr (.inr k)))⟩

lemma bump_ap (s t : ℝ) (l : Fin 5) : bump s t l = ![0, 0, s, t, 0] l := rfl
lemma mv_pt (C : Vec A B X) (w) (i) : (C.mv w).pt i = C.pt i + bump (w.1 i) (w.2 i) := by rcases i with i | i | i <;> rfl

lemma Both.mv {C : Vec A B X} (h : C.Both) (w) : (C.mv w).Both := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
  · simp [Vec.mv, bump_ap, h1]
  · simp [Vec.mv, bump_ap, h2]
  · have := h3 i j; simpa [Vec.mv, bump_ap] using this
  · have := h4 i k; simpa [Vec.mv, bump_ap] using this
  · have := h5 j k; simpa [Vec.mv, bump_ap] using this

/-- the hub as a combination in the first two coordinates -/
noncomputable def cA (C : Vec A B X) (m : A × B × X) : ℝ := (C.x m.2.2 0 - C.b m.2.1 0 * C.x m.2.2 1) / (1 - C.a m.1 1 * C.b m.2.1 0)
noncomputable def cB (C : Vec A B X) (m : A × B × X) : ℝ := (C.x m.2.2 1 - C.a m.1 1 * C.x m.2.2 0) / (1 - C.a m.1 1 * C.b m.2.1 0)

/-- **dependent corners**: at most one member at the hub -/
lemma dep_few [Fintype A] [Fintype B] [Fintype X] {C : Vec A B X} (hB : C.Both) {F : Finset (A × B × X)} (hF : C.Family F) :
    ∃ F1 ⊆ F, #F ≤ #F1 + Fintype.card X ∧ ∀ m ∈ F1, C.x m.2.2 ≠ cA C m • C.a m.1 + cB C m • C.b m.2.1 := by
  classical
  let F2 := F.filter fun m => C.x m.2.2 = cA C m • C.a m.1 + cB C m • C.b m.2.1
  refine ⟨F \ F2, sdiff_subset, ?_, fun m hm h => (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1, h⟩)⟩
  have h1 : #F2 ≤ Fintype.card X := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun m => m.2.2) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' e => ?_
    by_contra ne
    obtain ⟨hm, dm⟩ := mem_filter.mp (mem_coe.mp hm)
    have hm' := (mem_filter.mp (mem_coe.mp hm')).1
    have e : m.2.2 = m'.2.2 := e
    obtain ⟨y, y1, y2, y3, p1, p2, -⟩ := hF.1 m' hm'
    obtain ⟨n1, n2, n3⟩ := hF.2 m hm m' hm' ne
    have a1 : m.1 ≠ m'.1 := fun h => n2 ⟨h, e⟩
    have b1 : m.2.1 ≠ m'.2.1 := fun h => n3 ⟨h, e⟩
    have := congrArg y dm
    rw [e, y3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    have q1 : 0 < cA C m := div_pos (hB.2.2.2.2 _ _) (hB.2.2.1 _ _)
    have q2 : 0 < cB C m := div_pos (hB.2.2.2.1 _ _) (hB.2.2.1 _ _)
    have := mul_pos q1 (p1 _ a1); have := mul_pos q2 (p2 _ b1); linarith
  have h2 := card_sdiff_add_card_eq_card (filter_subset (fun m => C.x m.2.2 = cA C m • C.a m.1 + cB C m • C.b m.2.1) F)
  change #(F \ F2) + #F2 = #F at h2
  omega

/-- **independent members survive small movements** -/
lemma survive [Fintype A] [Fintype B] [Fintype X] {C : Vec A B X} (hB : C.Both) {m : A × B × X} (hm : C.Member m) (ind : C.x m.2.2 ≠ cA C m • C.a m.1 + cB C m • C.b m.2.1) :
    ∀ᶠ w in 𝓝 (0 : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ)), (C.mv w).Member m := by
  obtain ⟨y, y1, y2, y3, p1, p2, p3⟩ := hm
  obtain ⟨α, hα⟩ : ∃ α, α = cA C m := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = cB C m := ⟨_, rfl⟩
  have d0 : 0 < 1 - C.a m.1 1 * C.b m.2.1 0 := hB.2.2.1 _ _
  have αd : α * (1 - C.a m.1 1 * C.b m.2.1 0) = C.x m.2.2 0 - C.b m.2.1 0 * C.x m.2.2 1 := by rw [hα, cA, div_mul_cancel₀ _ d0.ne']
  have βd : β * (1 - C.a m.1 1 * C.b m.2.1 0) = C.x m.2.2 1 - C.a m.1 1 * C.x m.2.2 0 := by rw [hβ, cB, div_mul_cancel₀ _ d0.ne']
  have w0 : C.x m.2.2 0 = α * C.a m.1 0 + β * C.b m.2.1 0 := by
    rw [hB.1]; refine mul_right_cancel₀ d0.ne' ?_; linear_combination -αd - C.b m.2.1 0 * βd
  have w1 : C.x m.2.2 1 = α * C.a m.1 1 + β * C.b m.2.1 1 := by
    rw [hB.2.1]; refine mul_right_cancel₀ d0.ne' ?_; linear_combination -(C.a m.1 1) * αd - βd
  obtain ⟨l, hl⟩ : ∃ l, C.x m.2.2 l ≠ α * C.a m.1 l + β * C.b m.2.1 l := by
    by_contra hc; push Not at hc
    exact ind (by ext l; rw [← hα, ← hβ]; exact hc l)
  -- the corrected form
  let W : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) → E5 := fun w => (C.mv w).x m.2.2 - α • (C.mv w).a m.1 - β • (C.mv w).b m.2.1
  let r : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) → ℝ := fun w => - y (W w) / W w l
  let u : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) → ℝ := fun w => - (y ((C.mv w).a m.1) + r w * (C.mv w).a m.1 l)
  let v : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) → ℝ := fun w => - (y ((C.mv w).b m.2.1) + r w * (C.mv w).b m.2.1 l)
  let q : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) → ℝ := fun w => (v w - C.b m.2.1 0 * u w) / (1 - C.a m.1 1 * C.b m.2.1 0)
  let p : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) → ℝ := fun w => (u w - C.a m.1 1 * v w) / (1 - C.a m.1 1 * C.b m.2.1 0)
  let co : Fin 5 → E5 →ₗ[ℝ] ℝ := fun l => (EuclideanSpace.proj l : E5 →L[ℝ] ℝ).toLinearMap
  have cobz : ∀ l z, co l z = z l := fun l z => rfl
  let Y : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) → E5 →ₗ[ℝ] ℝ := fun w => y + p w • co 0 + q w • co 1 + r w • co l
  have Yz : ∀ w z, Y w z = y z + p w * z 0 + q w * z 1 + r w * z l := fun w z => rfl
  -- continuity
  have cb : Continuous fun st : ℝ × ℝ => bump st.1 st.2 := by
    unfold bump
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    fin_cases l <;> simp <;> fun_prop
  have cm : ∀ (z : E5) (i : A ⊕ B ⊕ X), Continuous fun w : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) => z + bump (w.1 i) (w.2 i) := fun z i => by
    have : Continuous fun w : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ) => (w.1 i, w.2 i) := by fun_prop
    exact continuous_const.add (cb.comp this)
  have cy : Continuous y := y.continuous_of_finiteDimensional
  have ce : ∀ l, Continuous fun z : E5 => z l := fun l => by fun_prop
  have mv0 : C.mv 0 = C := by
    have : bump 0 0 = 0 := by ext l; rw [bump_ap]; fin_cases l <;> rfl
    simp only [Vec.mv, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, this, add_zero]
  have cW : Continuous W := ((cm _ _).sub ((cm _ _).const_smul α)).sub ((cm _ _).const_smul β)
  have W0 : W 0 l ≠ 0 := by
    simp only [W, mv0]; intro h
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h; exact hl (by linarith)
  have yW : y (W 0) = 0 := by simp only [W, mv0, map_sub, map_smul, y1, y2, y3]; simp
  have cr : ContinuousAt r 0 := ((cy.comp cW).neg.continuousAt).div ((ce l).comp cW).continuousAt W0
  have cu : ContinuousAt u 0 := ((cy.comp (cm _ _)).continuousAt.add (cr.mul ((ce l).comp (cm _ _)).continuousAt)).neg
  have cv : ContinuousAt v 0 := ((cy.comp (cm _ _)).continuousAt.add (cr.mul ((ce l).comp (cm _ _)).continuousAt)).neg
  have cq : ContinuousAt q 0 := (cv.sub (continuousAt_const.mul cu)).div_const _
  have cp : ContinuousAt p 0 := (cu.sub (continuousAt_const.mul cv)).div_const _
  have r0 : r 0 = 0 := by simp only [r, yW]; simp
  have u0 : u 0 = 0 := by simp only [u, r0, mv0, y1]; simp
  have v0 : v 0 = 0 := by simp only [v, r0, mv0, y2]; simp
  have q0 : q 0 = 0 := by simp only [q, u0, v0]; simp
  have p0 : p 0 = 0 := by simp only [p, u0, v0]; simp
  have pos : ∀ (z : E5) (i : A ⊕ B ⊕ X), 0 < y z → ∀ᶠ w in 𝓝 0, 0 < Y w (z + bump (w.1 i) (w.2 i)) := fun z i hz => by
    have c : ContinuousAt (fun w => Y w (z + bump (w.1 i) (w.2 i))) 0 := by
      simp only [Yz]
      exact (((cy.comp (cm _ _)).continuousAt.add (cp.mul ((ce 0).comp (cm _ _)).continuousAt)).add (cq.mul ((ce 1).comp (cm _ _)).continuousAt)).add (cr.mul ((ce l).comp (cm _ _)).continuousAt)
    refine c.eventually (lt_mem_nhds ?_)
    have : bump 0 0 = 0 := by ext l; rw [bump_ap]; fin_cases l <;> rfl
    simp only [Yz, p0, q0, r0, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, this, add_zero, zero_mul]; exact hz
  have e1 : ∀ᶠ w in 𝓝 (0 : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ)), W w l ≠ 0 := ((ce l).comp cW).continuousAt.eventually_ne W0
  have e2 : ∀ᶠ w in 𝓝 (0 : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ)), ∀ i, i ≠ m.1 → 0 < Y w ((C.mv w).a i) := eventually_all.mpr fun i => by
    by_cases h : i = m.1
    · exact Eventually.of_forall fun w h' => absurd h h'
    · exact (pos _ (.inl i) (p1 i h)).mono fun w hw _ => hw
  have e3 : ∀ᶠ w in 𝓝 (0 : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ)), ∀ i, i ≠ m.2.1 → 0 < Y w ((C.mv w).b i) := eventually_all.mpr fun i => by
    by_cases h : i = m.2.1
    · exact Eventually.of_forall fun w h' => absurd h h'
    · exact (pos _ (.inr (.inl i)) (p2 i h)).mono fun w hw _ => hw
  have e4 : ∀ᶠ w in 𝓝 (0 : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ)), ∀ i, i ≠ m.2.2 → 0 < Y w ((C.mv w).x i) := eventually_all.mpr fun i => by
    by_cases h : i = m.2.2
    · exact Eventually.of_forall fun w h' => absurd h h'
    · exact (pos _ (.inr (.inr i)) (p3 i h)).mono fun w hw _ => hw
  filter_upwards [e1, e2, e3, e4] with w h1 h2 h3 h4
  have hb := Both.mv hB w
  have a1' : (C.mv w).a m.1 1 = C.a m.1 1 := by simp [Vec.mv, bump_ap]
  have b0' : (C.mv w).b m.2.1 0 = C.b m.2.1 0 := by simp [Vec.mv, bump_ap]
  have x0' : (C.mv w).x m.2.2 0 = C.x m.2.2 0 := by simp [Vec.mv, bump_ap]
  have x1' : (C.mv w).x m.2.2 1 = C.x m.2.2 1 := by simp [Vec.mv, bump_ap]
  have za : Y w ((C.mv w).a m.1) = 0 := by
    rw [Yz, hb.1, a1']
    have : p w + q w * C.a m.1 1 = u w := by simp only [p, q]; field_simp; ring
    simp only [u] at this; linarith
  have zb : Y w ((C.mv w).b m.2.1) = 0 := by
    rw [Yz, hb.2.1, b0']
    have : p w * C.b m.2.1 0 + q w = v w := by simp only [p, q]; field_simp; ring
    simp only [v] at this; linarith
  refine ⟨Y w, za, zb, ?_, h2, h3, h4⟩
  have e : (C.mv w).x m.2.2 = W w + α • (C.mv w).a m.1 + β • (C.mv w).b m.2.1 := by simp only [W]; abel
  rw [e, map_add, map_add, map_smul, map_smul, za, zb, smul_zero, smul_zero, add_zero, add_zero, Yz]
  have W00 : W w 0 = 0 := by
    simp only [W, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, x0', b0', hb.1]; rw [w0, hB.1]; ring
  have W11 : W w 1 = 0 := by
    simp only [W, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, x1', a1', hb.2.1]; rw [w1, hB.2.1]; ring
  rw [W00, W11, mul_zero, mul_zero, add_zero, add_zero]
  simp only [r]; field_simp; ring

/-! ### general position -/
/-- determinant of `z0, z1, w` at three points -/
def dq {ι : Type} (z0 z1 w : ι → ℝ) (i j k : ι) : ℝ := z0 i * (z1 j * w k - z1 k * w j) - z0 j * (z1 i * w k - z1 k * w i) + z0 k * (z1 i * w j - z1 j * w i)

/-- **general position**: for two points of one group and one of another -/
def Gnr (C : Vec A B X) : Prop := (∀ i i' j, i ≠ i' → grp i = grp i' → grp j ≠ grp i → dq (fun i => C.pt i 0) (fun i => C.pt i 1) (fun i => C.pt i 2) i i' j ≠ 0) ∧
  ∀ i i' j k k' m, i ≠ i' → grp i = grp i' → grp j ≠ grp i → k ≠ k' → grp k = grp k' → grp k = grp j → grp m = grp i →
    dq (fun i => C.pt i 0) (fun i => C.pt i 1) (fun i => C.pt i 2) i i' j * dq (fun i => C.pt i 0) (fun i => C.pt i 1) (fun i => C.pt i 3) k k' m ≠
    dq (fun i => C.pt i 0) (fun i => C.pt i 1) (fun i => C.pt i 3) i i' j * dq (fun i => C.pt i 0) (fun i => C.pt i 1) (fun i => C.pt i 2) k k' m

lemma dn {ι : Type} [Fintype ι] {φ : (ι → ℝ) → ℝ} (cφ : Continuous φ) (u : ι → ℝ) {s : ℝ} (hs : s ≠ 0) (h : ∀ w t, φ (w + t • u) = φ w + t * s) : IsOpen {w | φ w ≠ 0} ∧ Dense {w | φ w ≠ 0} := by
  refine ⟨isOpen_ne_fun cφ continuous_const, fun w => ?_⟩
  by_cases hw : φ w = 0
  swap
  · exact subset_closure hw
  have t1 : Tendsto (fun n : ℕ => w + (1 / ((n : ℝ) + 1)) • u) atTop (𝓝 w) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u
    simpa using this.const_add w
  refine mem_closure_of_tendsto t1 (Eventually.of_forall fun n => ?_)
  show φ _ ≠ 0
  rw [h, hw, zero_add]; exact mul_ne_zero (by positivity) hs

/-- **small movements into general position** -/
lemma general [Fintype A] [Fintype B] [Fintype X] {C : Vec A B X} (hB : C.Both) {U : Set ((A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ))} (hU : U ∈ 𝓝 0) : ∃ w ∈ U, Gnr (C.mv w) := by
  classical
  let ι := A ⊕ B ⊕ X
  let z0 : ι → ℝ := fun i => C.pt i 0; let z1 : ι → ℝ := fun i => C.pt i 1; let z2 : ι → ℝ := fun i => C.pt i 2; let z3 : ι → ℝ := fun i => C.pt i 3
  -- points of different groups are independent in the plane
  have ne : ∀ i j : ι, grp i ≠ grp j → z0 i * z1 j - z0 j * z1 i ≠ 0 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB
    intro i j hij
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [grp, Sum.elim_inl, Sum.elim_inr, ne_eq, not_true_eq_false] at hij <;> simp only [z0, z1, Vec.pt, Sum.elim_inl, Sum.elim_inr, h1, h2]
    · have := h3 i j; intro h; linarith
    · have := h4 i j; intro h; linarith
    · have := h3 j i; intro h; linarith
    · have := h5 i j; intro h; linarith
    · have := h4 j i; intro h; linarith
    · have := h5 j i; intro h; linarith
  have cz : ∀ (z : ι → ℝ) (i j k : ι), Continuous fun w : ι → ℝ => dq z0 z1 (z + w) i j k := fun z i j k => by unfold dq; fun_prop
  -- first coordinate 2
  let T1 := {s : ι × ι × ι // s.1 ≠ s.2.1 ∧ grp s.1 = grp s.2.1 ∧ grp s.2.2 ≠ grp s.1}
  have d1 : ∀ s : T1, IsOpen {w : ι → ℝ | dq z0 z1 (z2 + w) s.1.1 s.1.2.1 s.1.2.2 ≠ 0} ∧ Dense {w : ι → ℝ | dq z0 z1 (z2 + w) s.1.1 s.1.2.1 s.1.2.2 ≠ 0} := fun ⟨(i, i', j), h1, h2, h3⟩ => by
    simp only at h1 h2 h3 ⊢
    have ij : i ≠ j := fun h => h3 (by rw [h])
    have i'j : i' ≠ j := fun h => h3 (by rw [h2, h])
    refine dn (cz z2 i i' j) (Pi.single i 1) (s := z0 i' * z1 j - z0 j * z1 i') (ne i' j (by rw [← h2]; exact fun h => h3 h.symm)) fun w t => ?_
    simp only [dq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne ij.symm, smul_eq_mul]; ring
  have D1 : Dense (⋂ s : T1, {w : ι → ℝ | dq z0 z1 (z2 + w) s.1.1 s.1.2.1 s.1.2.2 ≠ 0}) := dense_iInter_of_isOpen (fun s => (d1 s).1) fun s => (d1 s).2
  rw [show (0 : (ι → ℝ) × (ι → ℝ)) = (0, 0) from rfl, nhds_prod_eq] at hU
  obtain ⟨U1, h1, U2, h2, sub⟩ := Filter.mem_prod_iff.mp hU
  obtain ⟨w1, hw1, g1⟩ := mem_closure_iff_nhds.mp (D1 0) U1 h1
  have g1 : ∀ i i' j, i ≠ i' → grp i = grp i' → grp j ≠ grp i → dq z0 z1 (z2 + w1) i i' j ≠ 0 := fun i i' j a b c => Set.mem_iInter.mp g1 ⟨(i, i', j), a, b, c⟩
  -- then coordinate 3
  let T2 := {s : (ι × ι × ι) × ι × ι × ι // (s.1.1 ≠ s.1.2.1 ∧ grp s.1.1 = grp s.1.2.1 ∧ grp s.1.2.2 ≠ grp s.1.1) ∧ s.2.1 ≠ s.2.2.1 ∧ grp s.2.1 = grp s.2.2.1 ∧ grp s.2.1 = grp s.1.2.2 ∧ grp s.2.2.2 = grp s.1.1}
  let φ : T2 → (ι → ℝ) → ℝ := fun s w => dq z0 z1 (z2 + w1) s.1.1.1 s.1.1.2.1 s.1.1.2.2 * dq z0 z1 (z3 + w) s.1.2.1 s.1.2.2.1 s.1.2.2.2 - dq z0 z1 (z3 + w) s.1.1.1 s.1.1.2.1 s.1.1.2.2 * dq z0 z1 (z2 + w1) s.1.2.1 s.1.2.2.1 s.1.2.2.2
  have cφ : ∀ s, Continuous (φ s) := fun s => (continuous_const.mul (cz _ _ _ _)).sub ((cz _ _ _ _).mul continuous_const)
  have d2 : ∀ s : T2, IsOpen {w : ι → ℝ | φ s w ≠ 0} ∧ Dense {w : ι → ℝ | φ s w ≠ 0} := fun ⟨((i, i', j), k, k', m), ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ => by
    simp only at h1 h2 h3 h4 h5 h6 h7
    have gT : dq z0 z1 (z2 + w1) k k' m ≠ 0 := g1 k k' m h4 h5 (by rw [h7, h6]; exact fun h => h3 h.symm)
    have ij : i ≠ j := fun h => h3 (by rw [h])
    have i'j : i' ≠ j := fun h => h3 (by rw [h2, h])
    have ik : i ≠ k := fun h => h3 (by rw [← h6, h])
    have ik' : i ≠ k' := fun h => h3 (by rw [← h6, h5, h])
    have i'k : i' ≠ k := fun h => h3 (by rw [← h6, h2, h])
    have i'k' : i' ≠ k' := fun h => h3 (by rw [← h6, h5, h2, h])
    by_cases him : i = m
    · have i'm : i' ≠ m := fun h => h1 (him.trans h.symm)
      refine dn (cφ _) (Pi.single i' 1) (s := (z0 i * z1 j - z0 j * z1 i) * dq z0 z1 (z2 + w1) k k' m) (mul_ne_zero (ne i j fun h => h3 h.symm) gT) fun w t => ?_
      simp only [φ, dq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne i'j.symm, Pi.single_eq_of_ne i'k.symm, Pi.single_eq_of_ne i'k'.symm, Pi.single_eq_of_ne i'm.symm, smul_eq_mul]; ring
    · refine dn (cφ _) (Pi.single i 1) (s := -(z0 i' * z1 j - z0 j * z1 i') * dq z0 z1 (z2 + w1) k k' m) (mul_ne_zero (neg_ne_zero.mpr (ne i' j (by rw [← h2]; exact fun h => h3 h.symm))) gT) fun w t => ?_
      simp only [φ, dq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne ij.symm, Pi.single_eq_of_ne ik.symm, Pi.single_eq_of_ne ik'.symm, Pi.single_eq_of_ne (Ne.symm him), smul_eq_mul]; ring
  have D2 : Dense (⋂ s : T2, {w : ι → ℝ | φ s w ≠ 0}) := dense_iInter_of_isOpen (fun s => (d2 s).1) fun s => (d2 s).2
  obtain ⟨w2, hw2, g2⟩ := mem_closure_iff_nhds.mp (D2 0) U2 h2
  refine ⟨(w1, w2), sub ⟨hw1, hw2⟩, ?_⟩
  have q0 : (fun i => (C.mv (w1, w2)).pt i 0) = z0 := funext fun i => by rw [mv_pt]; simp [bump_ap, z0]
  have q1 : (fun i => (C.mv (w1, w2)).pt i 1) = z1 := funext fun i => by rw [mv_pt]; simp [bump_ap, z1]
  have q2 : (fun i => (C.mv (w1, w2)).pt i 2) = z2 + w1 := funext fun i => by rw [mv_pt]; simp [bump_ap, z2]
  have q3 : (fun i => (C.mv (w1, w2)).pt i 3) = z3 + w2 := funext fun i => by rw [mv_pt]; simp [bump_ap, z3]
  unfold Gnr; rw [q0, q1, q2, q3]
  exact ⟨g1, fun i i' j k k' m a b c d e f g h => Set.mem_iInter.mp g2 ⟨((i, i', j), k, k', m), ⟨a, b, c⟩, d, e, f, g⟩ (sub_eq_zero.mpr h)⟩
end Shapes.Bend
