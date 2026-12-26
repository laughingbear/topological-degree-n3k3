import MThree.Grids
import Grid.Final

/-!
# P833, Corollary 11: a complete grid of members has common heights, so it would be a grid that the grid theorem (P926) excludes
-/
open Finset TwoPolygons
namespace Shapes.MThree
open Shapes.Curve Shapes.Grid

section abstract
variable {ι G : Type} (φ : ι → V4) (h : ι → ℝ) (t : G → Fin 3 → ι) (Λ : G → V4 →ₗ[ℝ] ℝ)

lemma lam_comb (g : G) (w : Fin 3 → ℝ) (t' : Fin 3 → ι) : Λ g (comb w fun i => φ (t' i)) = ∑ i, w i * Λ g (φ (t' i)) := by
  unfold comb; rw [map_sum]; simp

variable {φ h t Λ}
variable (H0 : ∀ g i, Λ g (φ (t g i)) = - h (t g i)) (H1 : ∀ g a, (∀ i, t g i ≠ a) → - h a < Λ g (φ a))

include H0 in
lemma own_eq (g : G) (w : Fin 3 → ℝ) : Λ g (comb w fun i => φ (t g i)) = - ∑ i, w i * h (t g i) := by
  rw [lam_comb, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [H0]; ring

include H0 H1 in
lemma all_ge (g : G) (a : ι) : - h a ≤ Λ g (φ a) := by
  by_cases e : ∃ i, t g i = a
  · obtain ⟨i, rfl⟩ := e; exact (H0 g i).ge
  · push Not at e; exact (H1 g a e).le

include H0 H1 in
lemma other_ge (g : G) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (t' : Fin 3 → ι) : - ∑ i, w i * h (t' i) ≤ Λ g (comb w fun i => φ (t' i)) := by
  rw [lam_comb, ← sum_neg_distrib]
  exact sum_le_sum fun i _ => by have := mul_le_mul_of_nonneg_left (all_ge H0 H1 g (t' i)) (hw i); linarith

include H0 H1 in
lemma other_gt (g : G) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (t' : Fin 3 → ι) (hs : ∃ i, 0 < w i ∧ ∀ j, t g j ≠ t' i) :
    - ∑ i, w i * h (t' i) < Λ g (comb w fun i => φ (t' i)) := by
  obtain ⟨i0, p, q⟩ := hs
  rw [lam_comb, ← sum_neg_distrib]
  refine sum_lt_sum (fun i _ => by have := mul_le_mul_of_nonneg_left (all_ge H0 H1 g (t' i)) (hw i); linarith) ⟨i0, mem_univ _, ?_⟩
  have := mul_lt_mul_of_pos_left (H1 g _ q) p; linarith

lemma nc {g : G} {a : ι} (hc : ¬ Corner (φ a) fun i => φ (t g i)) : ∀ j, t g j ≠ a := fun j e => hc ⟨j, 1, one_pos, by simp [e]⟩

include H0 H1 in
/-- common heights: no two members cross -/
lemma no_cross (g g' : G) : ¬ Cross (fun i => φ (t g i)) fun i => φ (t g' i) := by
  rintro ⟨w, z, hw, hz, e, i, p, q⟩
  have a1 := own_eq H0 g w
  have a2 := own_eq H0 g' z
  have a3 := other_ge H0 H1 g z hz (t g')
  have a4 := other_gt H0 H1 g' w hw (t g) ⟨i, p, nc q⟩
  rw [e] at a1 a4; linarith

include H0 H1 in
/-- common heights: no three members overlap in a circle -/
lemma no_circle (g1 g2 g3 : G) : ¬ Circle (fun i => φ (t g1 i)) (fun i => φ (t g2 i)) fun i => φ (t g3 i) := by
  rintro ⟨v, x1, z1, x2, z2, x3, z3, ⟨hx1, hz1, hx2, hz2, hx3, hz3⟩, e1, e2, e3, u⟩
  -- one step: `v = x - z`, `x` over `g`, `z` over `g'`
  have step : ∀ (g g' : G) (x z : Fin 3 → ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ z i) → v = comb x (fun i => φ (t g i)) - comb z (fun i => φ (t g' i)) →
      Λ g v ≤ Λ g' v ∧ (Uses x (fun i => φ (t g i)) z (fun i => φ (t g' i)) → Λ g v < Λ g' v) := by
    intro g g' x z hx hz e
    have a1 := own_eq H0 g x
    have a2 := own_eq H0 g' z
    have a3 := other_ge H0 H1 g z hz (t g')
    have a4 := other_ge H0 H1 g' x hx (t g)
    rw [e, map_sub, map_sub]
    refine ⟨by linarith, ?_⟩
    rintro (⟨i, p, q⟩ | ⟨i, p, q⟩)
    · have := other_gt H0 H1 g' x hx (t g) ⟨i, p, nc q⟩; linarith
    · have := other_gt H0 H1 g z hz (t g') ⟨i, p, nc q⟩; linarith
  obtain ⟨b1, c1⟩ := step g1 g2 x1 z2 hx1 hz2 e1
  obtain ⟨b2, c2⟩ := step g2 g3 x2 z3 hx2 hz3 e2
  obtain ⟨b3, c3⟩ := step g3 g1 x3 z1 hx3 hz1 e3
  rcases u with u | u | u
  · have := c1 u; linarith
  · have := c2 u; linarith
  · have := c3 u; linarith

include H0 H1 in
/-- different corners of members give different rays -/
lemma ray_inj (ti : ∀ g, Function.Injective (t g)) (R : ∀ g, LinearIndependent ℝ fun i => φ (t g i)) {g g' : G} {i j : Fin 3}
    (hs : SameRay (φ (t g i)) (φ (t g' j))) : t g i = t g' j := by
  by_contra hne
  obtain ⟨c, c0, e⟩ := hs
  -- in one common member: against independence
  have indep : ∀ k a b, a ≠ b → φ (t k a) ≠ c • φ (t k b) := fun k a b hab h' => by
    have h1 := (linearIndependent_iff'.mp (R k)) {a, b} (fun x => if x = a then 1 else - c) (by
      rw [sum_pair hab, if_pos rfl, if_neg hab.symm, one_smul, h', neg_smul, add_neg_cancel]) a (by simp)
    simp at h1
  by_cases A : ∃ b, t g b = t g' j
  · obtain ⟨b, hb⟩ := A
    exact indep g i b (fun h => hne (by rw [h, hb])) (by rw [hb]; exact e)
  by_cases B : ∃ b, t g' b = t g i
  · obtain ⟨b, hb⟩ := B
    exact indep g' b j (fun h => hne (by rw [← hb, h])) (by rw [hb]; exact e)
  push Not at A B
  have a1 := H1 g _ A
  have a2 := H1 g' _ B
  have b1 := H0 g i
  have b2 := H0 g' j
  rw [e, map_smul, smul_eq_mul] at b1 a2
  rw [b2] at a2
  have := mul_lt_mul_of_pos_left a1 c0
  linarith
end abstract

/-! ### the vectors of a plane configuration -/
variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X]

/-- the vector in `ℝ^5` of a corner: `(1,0,p)`, `(0,1,q)`, `(1,1,w)` -/
def vec (K : Plane P Q X) : P ⊕ Q ⊕ X → ℝ × ℝ × Aff := Sum.elim (fun i => (1, 0, K.1 i)) (Sum.elim (fun j => (0, 1, K.2.1 j)) fun x => (1, 1, K.2.2 x))

/-- the linear function of a member that is seen at `v` -/
def lin (α β : ℝ) (v : ℝ × ℝ) (z : ℝ × ℝ × Aff) : ℝ := - α * z.1 - β * z.2.1 + ev z.2.2 v

/-- the sum of all vectors -/
noncomputable def tot (K : Plane P Q X) : ℝ × ℝ × Aff := ∑ a, vec K a

lemma lin_sum (α β : ℝ) (v : ℝ × ℝ) {T : Type} (s : Finset T) (f : T → ℝ × ℝ × Aff) : lin α β v (∑ a ∈ s, f a) = ∑ a ∈ s, lin α β v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin, ev]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; simp only [lin, ev, Prod.fst_add, Prod.snd_add]; ring

/-- the projection along `tot` -/
noncomputable def prj (u z : ℝ × ℝ × Aff) : V4 := ![z.2.1 - u.2.1 / u.1 * z.1, z.2.2.1 - u.2.2.1 / u.1 * z.1, z.2.2.2.1 - u.2.2.2.1 / u.1 * z.1, z.2.2.2.2 - u.2.2.2.2 / u.1 * z.1]

/-- the three corners of a member, the hub first -/
def trip (m : P × Q × X) : Fin 3 → P ⊕ Q ⊕ X := ![Sum.inr (Sum.inr m.2.2), Sum.inl m.1, Sum.inr (Sum.inl m.2.1)]

omit [Fintype P] [Fintype Q] [Fintype X] in
lemma trip_ne {m m' : P × Q × X} {i j : Fin 3} (h : trip m i = trip m' j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [trip] at h <;> rfl

omit [Fintype P] [Fintype Q] [Fintype X] in
lemma trip_inj (m : P × Q × X) : Function.Injective (trip m) := fun _ _ h => trip_ne h

section member
variable {K : Plane P Q X} {m : P × Q × X} {v : ℝ × ℝ}
  (h1 : ∀ i, i ≠ m.1 → ev (K.1 m.1) v < ev (K.1 i) v) (h2 : ∀ j, j ≠ m.2.1 → ev (K.2.1 m.2.1) v < ev (K.2.1 j) v)
  (h3 : ev (K.1 m.1) v + ev (K.2.1 m.2.1) v - ev (K.2.2 m.2.2) v = 0)
  (h4 : ∀ y, y ≠ m.2.2 → ev (K.1 m.1) v + ev (K.2.1 m.2.1) v - ev (K.2.2 y) v < 0)

omit [Fintype P] [Fintype Q] [Fintype X] in
include h3 in
lemma lin_corner (i : Fin 3) : lin (ev (K.1 m.1) v) (ev (K.2.1 m.2.1) v) v (vec K (trip m i)) = 0 := by
  fin_cases i
  · simp [trip, vec, lin]; linarith
  · simp [trip, vec, lin]
  · simp [trip, vec, lin]

omit [Fintype P] [Fintype Q] [Fintype X] in
include h1 h2 h4 in
lemma lin_pos (a : P ⊕ Q ⊕ X) (ha : ∀ i, trip m i ≠ a) : 0 < lin (ev (K.1 m.1) v) (ev (K.2.1 m.2.1) v) v (vec K a) := by
  rcases a with i | j | x
  · have := h1 i fun h => ha 1 (by rw [h]; rfl)
    simp [vec, lin]; linarith
  · have := h2 j fun h => ha 2 (by rw [h]; rfl)
    simp [vec, lin]; linarith
  · have := h4 x fun h => ha 0 (by rw [h]; rfl)
    simp [vec, lin]; linarith

include h1 h2 h3 h4 in
lemma lin_tot (two : ∃ i, i ≠ m.1) : 0 < lin (ev (K.1 m.1) v) (ev (K.2.1 m.2.1) v) v (tot K) := by
  unfold tot
  rw [lin_sum]
  obtain ⟨i, hi⟩ := two
  refine sum_pos' (fun a _ => ?_) ⟨Sum.inl i, mem_univ _, lin_pos h1 h2 h4 _ fun k hk => ?_⟩
  · by_cases e : ∃ k, trip m k = a
    · obtain ⟨k, rfl⟩ := e; exact (lin_corner h3 k).ge
    · push Not at e; exact (lin_pos h1 h2 h4 a e).le
  · fin_cases k <;> simp [trip] at hk
    exact hi hk.symm
end member

lemma tot_pos (K : Plane P Q X) (i : P) : 0 < (tot K).1 := by
  have e : (tot K).1 = ∑ a, (vec K a).1 := by unfold tot; rw [Prod.fst_sum]
  rw [e]
  refine sum_pos' (fun a _ => ?_) ⟨Sum.inl i, mem_univ _, by simp [vec]⟩
  rcases a with i | j | x <;> simp [vec]

/-- the linear function of a member on `ℝ^4` -/
noncomputable def Lam (L β : ℝ) (v : ℝ × ℝ) : V4 →ₗ[ℝ] ℝ :=
  L⁻¹ • ((-β) • LinearMap.proj 0 + v.1 • LinearMap.proj 1 + v.2 • LinearMap.proj 2 + LinearMap.proj 3)

lemma Lam_prj {α β : ℝ} {v : ℝ × ℝ} {u : ℝ × ℝ × Aff} (u0 : u.1 ≠ 0) (hL : lin α β v u ≠ 0) (z : ℝ × ℝ × Aff) :
    Lam (lin α β v u) β v (prj u z) = lin α β v z / lin α β v u - z.1 / u.1 := by
  have e : lin α β v z - z.1 / u.1 * lin α β v u = -β * (z.2.1 - u.2.1 / u.1 * z.1) + v.1 * (z.2.2.1 - u.2.2.1 / u.1 * z.1) + v.2 * (z.2.2.2.1 - u.2.2.2.1 / u.1 * z.1)
      + (z.2.2.2.2 - u.2.2.2.2 / u.1 * z.1) := by simp only [lin, ev]; field_simp; ring
  have : Lam (lin α β v u) β v (prj u z) = (lin α β v u)⁻¹ * (lin α β v z - z.1 / u.1 * lin α β v u) := by
    rw [e]; simp [Lam, prj]; ring
  rw [this]; field_simp

/-- **Corollary 11, the geometric part**: no family of members contains a complete grid of the size that the grid theorem excludes -/
theorem no_grid : ∃ N : ℕ, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Plane P Q X) (M : Finset (P × Q × X)), (∀ m ∈ M, PMember K m) → Disj M →
    (∀ m ∈ M, K.1 m.1 + K.2.1 m.2.1 ≠ K.2.2 m.2.2) → ¬ Sys.HasGrid M N := by
  classical
  obtain ⟨N0, hN0⟩ := grid_theorem
  refine ⟨N0 + 2, fun P Q X _ _ _ K M hM hD nd ⟨p, q, x, g1, g2, g3⟩ => ?_⟩
  set N := N0 + 2 with hN
  choose v v1 v2 v3 v4 using fun m : M => hM m.1 m.2
  have two : ∀ m : M, ∃ i, i ≠ m.1.1 := fun m => by
    by_contra hh; push Not at hh
    have := g2 0 (by omega) 1 (by omega) ((hh _).trans (hh _).symm); omega
  have u0 : (tot K).1 ≠ 0 := (tot_pos K (p 0)).ne'
  let l : M → ℝ × ℝ × Aff → ℝ := fun m => lin (ev (K.1 m.1.1) (v m)) (ev (K.2.1 m.1.2.1) (v m)) (v m)
  have lt : ∀ m, 0 < l m (tot K) := fun m => lin_tot (v1 m) (v2 m) (v3 m) (v4 m) (two m)
  let φ : P ⊕ Q ⊕ X → V4 := fun a => prj (tot K) (vec K a)
  let h : P ⊕ Q ⊕ X → ℝ := fun a => (vec K a).1 / (tot K).1
  let t : M → Fin 3 → P ⊕ Q ⊕ X := fun m => trip m.1
  let Λ : M → V4 →ₗ[ℝ] ℝ := fun m => Lam (l m (tot K)) (ev (K.2.1 m.1.2.1) (v m)) (v m)
  have val : ∀ m a, Λ m (φ a) = l m (vec K a) / l m (tot K) - h a := fun m a => Lam_prj u0 (lt m).ne' _
  have H0 : ∀ m i, Λ m (φ (t m i)) = - h (t m i) := fun m i => by
    rw [val, show l m (vec K (t m i)) = 0 from lin_corner (v3 m) i]; simp
  have H1 : ∀ m a, (∀ i, t m i ≠ a) → - h a < Λ m (φ a) := fun m a ha => by
    rw [val]
    have := div_pos (lin_pos (v1 m) (v2 m) (v4 m) a ha) (lt m)
    show - h a < l m (vec K a) / l m (tot K) - h a
    linarith [show 0 < l m (vec K a) / l m (tot K) from this]
  have R : ∀ m, LinearIndependent ℝ fun i => φ (t m i) := fun m => by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrFun hg 0; have e1 := congrFun hg 1; have e2 := congrFun hg 2; have e3 := congrFun hg 3
    have c0 : ∀ z : ℝ × ℝ × Aff, prj (tot K) z 0 = z.2.1 - (tot K).2.1 / (tot K).1 * z.1 := fun _ => rfl
    have c1 : ∀ z : ℝ × ℝ × Aff, prj (tot K) z 1 = z.2.2.1 - (tot K).2.2.1 / (tot K).1 * z.1 := fun _ => rfl
    have c2 : ∀ z : ℝ × ℝ × Aff, prj (tot K) z 2 = z.2.2.2.1 - (tot K).2.2.2.1 / (tot K).1 * z.1 := fun _ => rfl
    have c3 : ∀ z : ℝ × ℝ × Aff, prj (tot K) z 3 = z.2.2.2.2 - (tot K).2.2.2.2 / (tot K).1 * z.1 := fun _ => rfl
    have w0 : vec K (t m 0) = (1, 1, K.2.2 m.1.2.2) := rfl
    have w1 : vec K (t m 1) = (1, 0, K.1 m.1.1) := rfl
    have w2 : vec K (t m 2) = (0, 1, K.2.1 m.1.2.1) := rfl
    rw [Finset.sum_apply, Fin.sum_univ_three] at e0 e1 e2 e3
    simp only [φ, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c0, c1, c2, c3, w0, w1, w2] at e0 e1 e2 e3
    -- `κ` = the multiple of `tot`
    set κ := (g 0 + g 1) / (tot K).1 with hκ
    have k1 : κ * (tot K).1 = g 0 + g 1 := div_mul_cancel₀ _ u0
    have f : ∀ c : ℝ, c / (tot K).1 * (g 0 + g 1) = κ * c := fun c => by rw [hκ]; ring
    have f0 : g 0 + g 2 = κ * (tot K).2.1 := by rw [← f]; linarith
    have f1 : g 0 * (K.2.2 m.1.2.2).1 + g 1 * (K.1 m.1.1).1 + g 2 * (K.2.1 m.1.2.1).1 = κ * (tot K).2.2.1 := by rw [← f]; linarith
    have f2 : g 0 * (K.2.2 m.1.2.2).2.1 + g 1 * (K.1 m.1.1).2.1 + g 2 * (K.2.1 m.1.2.1).2.1 = κ * (tot K).2.2.2.1 := by rw [← f]; linarith
    have f3 : g 0 * (K.2.2 m.1.2.2).2.2 + g 1 * (K.1 m.1.1).2.2 + g 2 * (K.2.1 m.1.2.1).2.2 = κ * (tot K).2.2.2.2 := by rw [← f]; linarith
    clear_value κ
    have k0 : κ = 0 := by
      have z : κ * l m (tot K) = 0 := by
        have := v3 m
        have e : κ * l m (tot K) = g 0 * (ev (K.2.2 m.1.2.2) (v m) - ev (K.1 m.1.1) (v m) - ev (K.2.1 m.1.2.1) (v m)) := by
          have F : g 0 * ev (K.2.2 m.1.2.2) (v m) + g 1 * ev (K.1 m.1.1) (v m) + g 2 * ev (K.2.1 m.1.2.1) (v m) = κ * ev (tot K).2.2 (v m) := by
            simp only [ev]; linear_combination (v m).1 * f1 + (v m).2 * f2 + f3
          simp only [l, lin]
          linear_combination (-(ev (K.1 m.1.1) (v m))) * k1 + (ev (K.2.1 m.1.2.1) (v m)) * f0 - F
        rw [e, show ev (K.2.2 m.1.2.2) (v m) - ev (K.1 m.1.1) (v m) - ev (K.2.1 m.1.2.1) (v m) = 0 by linarith, mul_zero]
      exact (mul_eq_zero.mp z).resolve_right (lt m).ne'
    rw [k0, zero_mul] at k1 f0 f1 f2 f3
    have z0 : g 0 = 0 := by
      by_contra hne
      refine nd m.1 m.2 (Prod.ext ?_ (Prod.ext ?_ ?_))
      · refine mul_left_cancel₀ hne ?_; show g 0 * ((K.1 m.1.1).1 + (K.2.1 m.1.2.1).1) = _; linear_combination (K.1 m.1.1).1 * (-k1) + (K.2.1 m.1.2.1).1 * f0 - f1
      · refine mul_left_cancel₀ hne ?_; show g 0 * ((K.1 m.1.1).2.1 + (K.2.1 m.1.2.1).2.1) = _; linear_combination (K.1 m.1.1).2.1 * (-k1) + (K.2.1 m.1.2.1).2.1 * f0 - f2
      · refine mul_left_cancel₀ hne ?_; show g 0 * ((K.1 m.1.1).2.2 + (K.2.1 m.1.2.1).2.2) = _; linear_combination (K.1 m.1.1).2.2 * (-k1) + (K.2.1 m.1.2.1).2.2 * f0 - f3
    intro i; fin_cases i
    · exact z0
    · show g 1 = 0; linarith
    · show g 2 = 0; linarith
  -- the names of page P926
  let a : ℤ → V4 := fun z => φ (Sum.inr (Sum.inr (x (z + (N - 1 : ℕ)).toNat)))
  let b : ℕ → V4 := fun r => φ (Sum.inl (p r))
  let c : ℕ → V4 := fun k => φ (Sum.inr (Sum.inl (q (N - 1 - k))))
  have nm : ∀ r < N, ∀ k < N, ∃ m : M, m.1 = (p r, q (N - 1 - k), x (r + (N - 1 - k))) ∧ member a b c (r, k) = fun i => φ (t m i) := fun r hr k hk => by
    refine ⟨⟨_, g1 r hr (N - 1 - k) (by omega)⟩, rfl, funext fun i => ?_⟩
    have e : ((r : ℤ) - k + ((N - 1 : ℕ) : ℤ)).toNat = r + (N - 1 - k) := by omega
    fin_cases i
    · show φ (Sum.inr (Sum.inr (x ((r : ℤ) - k + ((N - 1 : ℕ) : ℤ)).toNat))) = _; rw [e]; rfl
    · rfl
    · rfl
  have le : N0 ≤ N := by omega
  refine hN0 a b c ⟨fun z hz => ?_, fun z hz z' hz' hne => ?_, fun z hz z' hz' z'' hz'' _ _ _ => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_product.mp hz
    obtain ⟨m, _, e⟩ := nm z.1 (by have := mem_range.mp h1; omega) z.2 (by have := mem_range.mp h2; omega)
    show LinearIndependent ℝ (member a b c z); rw [show z = (z.1, z.2) from rfl, e]; exact R m
  · obtain ⟨h1, h2⟩ := mem_product.mp hz
    obtain ⟨h1', h2'⟩ := mem_product.mp hz'
    have r1 := mem_range.mp h1; have r2 := mem_range.mp h2; have r1' := mem_range.mp h1'; have r2' := mem_range.mp h2'
    obtain ⟨m, em, e⟩ := nm z.1 (by omega) z.2 (by omega)
    obtain ⟨m', em', e'⟩ := nm z'.1 (by omega) z'.2 (by omega)
    rw [show z = (z.1, z.2) from rfl, show z' = (z'.1, z'.2) from rfl, e, e']
    refine ⟨?_, no_cross H0 H1 m m'⟩
    rintro ⟨i, j, hij, ⟨i', s1⟩, j', s2⟩
    have s1 := ray_inj H0 H1 (fun m => trip_inj m.1) R s1
    have s2 := ray_inj H0 H1 (fun m => trip_inj m.1) R s2
    have i1 := trip_ne s1; subst i1
    have i2 := trip_ne s2; subst i2
    have dm : m.1 ≠ m'.1 := fun h => hne (by
      rw [em, em'] at h
      have e1 := g2 _ (by omega) _ (by omega) (Prod.mk.inj h).1
      have e2 := g3 _ (by omega) _ (by omega) (Prod.mk.inj (Prod.mk.inj h).2).1
      exact Prod.ext e1 (by omega))
    obtain ⟨d1, d2, d3⟩ := hD m.1 m.2 m'.1 m'.2 dm
    fin_cases i <;> fin_cases j <;> simp [t, trip] at s1 s2 hij
    · exact d2 ⟨s2, s1⟩
    · exact d3 ⟨s2, s1⟩
    · exact d2 ⟨s1, s2⟩
    · exact d1 ⟨s1, s2⟩
    · exact d3 ⟨s1, s2⟩
    · exact d1 ⟨s2, s1⟩
  · obtain ⟨h1, h2⟩ := mem_product.mp hz
    obtain ⟨h1', h2'⟩ := mem_product.mp hz'
    obtain ⟨h1'', h2''⟩ := mem_product.mp hz''
    have r1 := mem_range.mp h1; have r2 := mem_range.mp h2; have r1' := mem_range.mp h1'; have r2' := mem_range.mp h2'
    have r1'' := mem_range.mp h1''; have r2'' := mem_range.mp h2''
    obtain ⟨m, _, e⟩ := nm z.1 (by omega) z.2 (by omega)
    obtain ⟨m', _, e'⟩ := nm z'.1 (by omega) z'.2 (by omega)
    obtain ⟨m'', _, e''⟩ := nm z''.1 (by omega) z''.2 (by omega)
    rw [show z = (z.1, z.2) from rfl, show z' = (z'.1, z'.2) from rfl, show z'' = (z''.1, z''.2) from rfl, e, e', e'']
    exact no_circle H0 H1 m m' m''

end Shapes.MThree
#print axioms Shapes.MThree.no_grid
