import LeanShapes.HoleCount

/-!
# Winding numbers at an edge (Lemma 1.7 of Addendum 55)
`v u` is an edge.  Modulo the plane of the images of `v` and `u` every tetrahedron at the edge gives a cone in a plane.
The signed number of these cones that contain a general vector `w` does not depend on `w`: it is counted by the hole
tetrahedra at `u`.
-/
open Finset TwoPolygons Function

namespace Shapes

/-- `w` lies in the cone of `a, b` modulo the plane of `P, Q` -/
def Cov2 (P Q a b w : V4) : Prop := ∃ ω μ α β : ℝ, 0 < α ∧ 0 < β ∧ w = ω • P + μ • Q + α • a + β • b

lemma cov2_iff {P Q a b w : V4} {ω μ α β : ℝ} (h0 : D P Q a b ≠ 0) (h : w = ω • P + μ • Q + α • a + β • b) :
    Cov2 P Q a b w ↔ 0 < α ∧ 0 < β := by
  constructor
  · rintro ⟨ω', μ', α', β', h1, h2, h'⟩
    have e2 := mul_right_cancel₀ h0 ((coef2 h).symm.trans (coef2 h'))
    have e3 := mul_right_cancel₀ h0 ((coef3 h).symm.trans (coef3 h'))
    rw [e2, e3]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨ω, μ, α, β, h1, h2, h⟩

lemma cov2_comm (P Q a b w : V4) : Cov2 P Q b a w ↔ Cov2 P Q a b w := by
  constructor <;> rintro ⟨ω, μ, α, β, h1, h2, h⟩ <;> exact ⟨ω, μ, β, α, h2, h1, by rw [h]; abel⟩

/-- A cone in a plane contains at most one of `w`, `-w`. -/
lemma cov2_not_both {P Q a b w : V4} (h0 : D P Q a b ≠ 0) (h1 : Cov2 P Q a b w) (h2 : Cov2 P Q a b (-w)) : False := by
  obtain ⟨ω, μ, α, β, a1, a2, h⟩ := id h1
  have h' : -w = (-ω) • P + (-μ) • Q + (-α) • a + (-β) • b := by rw [h]; module
  have := ((cov2_iff h0 h').mp h2).1
  linarith

open Classical in
/-- signed indicator of the cone of `a, b` modulo `P, Q` -/
noncomputable def phi2 (P Q a b w : V4) : ℤ := (SignType.sign (D P Q a b) : ℤ) * if Cov2 P Q a b w then 1 else 0

lemma phi2_swap (P Q a b w : V4) : phi2 P Q b a w = - phi2 P Q a b w := by
  classical
  unfold phi2; rw [D_swap34, sgn_neg]; simp only [cov2_comm]; ring

open Classical in
/-- **Three vectors modulo a plane**: the signed number of their three cones that contain `w`. -/
lemma tri3 {P Q f1 f2 f3 w : V4} (h23 : D P Q f2 f3 ≠ 0) (h13 : D P Q f1 f3 ≠ 0) (h12 : D P Q f1 f2 ≠ 0)
    (k1 : D P Q w f1 ≠ 0) (k2 : D P Q w f2 ≠ 0) (k3 : D P Q w f3 ≠ 0) :
    phi2 P Q f2 f3 w - phi2 P Q f1 f3 w + phi2 P Q f1 f2 w
      = (if 0 < D P Q f2 f3 ∧ D P Q f1 f3 < 0 ∧ 0 < D P Q f1 f2 then 1 else 0)
        - (if D P Q f2 f3 < 0 ∧ 0 < D P Q f1 f3 ∧ D P Q f1 f2 < 0 then 1 else 0) := by
  obtain ⟨ω, μ, c1, c2, hw⟩ := exists_coef h12 w
  set δ : Fin 3 → ℝ := ![D P Q f2 f3, - D P Q f1 f3, D P Q f1 f2] with hδ
  set c : Fin 3 → ℝ := ![c1, c2, 0] with hc
  have rel : (0 : V4) = D Q f1 f2 f3 • P + (- D P f1 f2 f3) • Q + D P Q f2 f3 • f1 + (- D P Q f1 f3) • f2 + D P Q f1 f2 • f3 := by
    funext i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D_eq]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
  have d0 : δ 0 ≠ 0 := h23
  have d1 : δ 1 ≠ 0 := neg_ne_zero.mpr h13
  have d2 : δ 2 ≠ 0 := h12
  have rep : ∀ t : ℝ, w = (ω - t * D Q f1 f2 f3) • P + (μ - t * (- D P f1 f2 f3)) • Q + (c 0 - t * δ 0) • f1
      + (c 1 - t * δ 1) • f2 + (c 2 - t * δ 2) • f3 := by
    intro t
    have e : w = w - t • (0 : V4) := by rw [smul_zero, sub_zero]
    rw [e, rel]; nth_rewrite 1 [hw]
    change _ = _ + (c1 - t * D P Q f2 f3) • f1 + (c2 - t * (- D P Q f1 f3)) • f2 + ((0 : ℝ) - t * D P Q f1 f2) • f3
    module
  have z : ∀ i, δ i ≠ 0 → c i - c i / δ i * δ i = 0 := fun i hi => by rw [div_mul_cancel₀ _ hi, sub_self]
  have r0 := rep (c 0 / δ 0)
  have r1 := rep (c 1 / δ 1)
  have r2 := rep (c 2 / δ 2)
  rw [z 0 d0, zero_smul, add_zero] at r0
  rw [z 1 d1, zero_smul, add_zero] at r1
  rw [z 2 d2, zero_smul, add_zero] at r2
  have sw : ∀ a, D P Q w a ≠ 0 → D P Q a w ≠ 0 := fun a h => by rw [D_swap34]; exact neg_ne_zero.mpr h
  have L : ∀ {x y w : ℝ}, x ≠ 0 → x = y * w → y ≠ 0 := fun hx e hy => hx (by rw [e, hy, zero_mul])
  have hne : ∀ i j, j ≠ i → c j - c i / δ i * δ j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · exact L k3 (coef2 r0)
    · exact L (sw _ k2) (coef3 r0)
    · exact L k3 (coef2 r1)
    · exact L (sw _ k1) (coef3 r1)
    · exact L k2 (coef2 r2)
    · exact L (sw _ k1) (coef3 r2)
  have hδ0 : ∀ i, δ i ≠ 0 := by intro i; fin_cases i; exacts [d0, d1, d2]
  have key := pencil_count hδ0 hne
  have q0 : PC δ c 0 ↔ Cov2 P Q f2 f3 w := by rw [cov2_iff h23 r0]; simp [PC, Fin.forall_fin_succ]
  have q1 : PC δ c 1 ↔ Cov2 P Q f1 f3 w := by rw [cov2_iff h13 r1]; simp [PC, Fin.forall_fin_succ]
  have q2 : PC δ c 2 ↔ Cov2 P Q f1 f2 w := by rw [cov2_iff h12 r2]; simp [PC, Fin.forall_fin_succ]
  rw [Fin.sum_univ_three] at key
  simp only [q0, q1, q2] at key
  have s1 : (SignType.sign (δ 1) : ℤ) = - (SignType.sign (D P Q f1 f3) : ℤ) := sgn_neg _
  have e : phi2 P Q f2 f3 w - phi2 P Q f1 f3 w + phi2 P Q f1 f2 w = kap δ := by
    rw [← key, s1]
    change _ = (SignType.sign (D P Q f2 f3) : ℤ) * _ + _ + (SignType.sign (D P Q f1 f2) : ℤ) * _
    unfold phi2; ring
  rw [e]
  have f1' : (∀ i, 0 < δ i) ↔ 0 < D P Q f2 f3 ∧ D P Q f1 f3 < 0 ∧ 0 < D P Q f1 f2 := by simp [δ, Fin.forall_fin_succ]
  have f2' : (∀ i, δ i < 0) ↔ D P Q f2 f3 < 0 ∧ 0 < D P Q f1 f3 ∧ D P Q f1 f2 < 0 := by simp [δ, Fin.forall_fin_succ]
  unfold kap; simp only [f1', f2']

/-! ## The three triangles at the first corner -/

open Classical in
/-- `1` if the three triangles at corner 0 have not the property, `-1` if all three have it, `0` otherwise -/
noncomputable def w3 (N : Fin 4 → Prop) : ℤ :=
  (if ¬ N 1 ∧ ¬ N 2 ∧ ¬ N 3 then 1 else 0) - (if N 1 ∧ N 2 ∧ N 3 then 1 else 0)

/-- (e) of the text for one hole tetrahedron -/
lemma w3_oth (N : Fin 4 → Prop) : (if Odd (oth N 0) then (1 : ℤ) else 0) = 2 - oth N 0 - 2 * w3 N := by
  classical
  rw [oth_zero_eq]; unfold w3
  by_cases a : N 1 <;> by_cases b : N 2 <;> by_cases c : N 3 <;> simp [a, b, c] <;> decide

namespace Surface
variable {α : Type*} [DecidableEq α] {K K' : Surface α}

section
variable (o : Orient K) (o' : Orient K') {v : α}
  (H1 : ∀ f, K.IsFlag f → (∀ i, f i ≠ v) → K'.IsFlag f ∧ sg o' f = sg o f)
  (H2 : ∀ f, K'.IsFlag f → ∀ i, f i ≠ v)
include H1 H2

/-- A signed sum over the triangles of the hole is a signed sum over the tetrahedra at `v`. -/
lemma signed_sum (C : α → V4) (r : α → α → α → ℤ) :
    ∑ f ∈ newFlags K K', r (f 1) (f 2) (f 3) * tsg o' C v f 0
      = ∑ f ∈ K.flags.filter (fun f => f 0 = v), r (f 1) (f 2) (f 3) * ss o C f := by
  classical
  have : ∑ f ∈ (newFlags K K').filter (fun f => Inn K v f 0), r (f 1) (f 2) (f 3) * tsg o' C v f 0 = 0 := by
    refine sum_involution (fun f _ => nb K' f) ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨h1, _⟩ := mem_filter.mp hf
      rw [tsg_nb o' (mem_new.mp h1).1, nb_1, nb_2, nb_3]; ring
    · intro f hf _ e
      obtain ⟨h1, _⟩ := mem_filter.mp hf
      exact opp_ne (mem_new.mp h1).1 (congrFun e 0)
    · intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.mp hf
      have h3 := (inn_iff o o' H1 H2 h1).mp h2
      refine mem_filter.mpr ⟨h3, (inn_iff o o' H1 H2 h3).mpr ?_⟩
      rw [nb_nb (mem_new.mp h1).1]; exact h1
    · intro f hf
      exact nb_nb (mem_new.mp (mem_filter.mp hf).1).1
  rw [← sum_filter_add_sum_filter_not (newFlags K K') (fun f => Inn K v f 0), this, zero_add]
  exact border_sum o o' H1 H2 C fun a b c s => r a b c * s

open Classical in
/-- **The winding number at the edge `v u`**, counted in the hole and at the edge: for every `w` in general position. -/
lemma fan_wind {C : α → V4} (g : GenV K' C v) {u : α} {w : V4}
    (gw : ∀ f, K'.IsFlag f → f 0 = u → D (C v) (C u) w (C (f 1)) ≠ 0) :
    ∑ f ∈ newFlags K K', (if f 0 = u then w3 (Neg o' C v f) else 0)
      = 3 * ∑ f ∈ K.flags.filter (fun f => f 0 = v),
          (if f 1 = u ∧ Cov2 (C v) (C u) (C (f 2)) (C (f 3)) w then ss o C f else 0) := by
  let ψ : α → α → ℤ := fun a b => phi2 (C v) (C u) (C a) (C b) w
  have psw : ∀ a b, ψ b a = - ψ a b := fun a b => phi2_swap _ _ _ _ _
  -- one hole tetrahedron
  have one : ∀ f ∈ newFlags K K', (if f 0 = u then w3 (Neg o' C v f) else 0)
      = - (if f 0 = u then sg o' f * ψ (f 2) (f 3) else 0) + (if f 0 = u then sg o' f * ψ (f 1) (f 3) else 0)
        - (if f 0 = u then sg o' f * ψ (f 1) (f 2) else 0) := by
    intro f hf
    by_cases hu : f 0 = u
    swap; · simp [hu]
    simp only [hu, ite_true]
    have hf' := (mem_new.mp hf).1
    have q1 := g _ (hf'.perm (Equiv.swap 0 1))
    have q2 := g _ (hf'.perm (Equiv.swap 0 2))
    have q3 := g _ (hf'.perm (Equiv.swap 0 3))
    change D (C v) (C (f 0)) (C (f 2)) (C (f 3)) ≠ 0 at q1
    change D (C v) (C (f 1)) (C (f 0)) (C (f 3)) ≠ 0 at q2
    change D (C v) (C (f 1)) (C (f 2)) (C (f 0)) ≠ 0 at q3
    rw [D_swap23] at q2
    rw [D_swap34, D_swap23, neg_neg] at q3
    rw [hu] at q1 q2 q3
    have q2 := neg_ne_zero.mp q2
    have k1 := gw f hf' hu
    have k2 := gw _ (hf'.perm (Equiv.swap 1 2)) hu
    have k3 := gw _ (hf'.perm (Equiv.swap 1 3)) hu
    change D (C v) (C u) w (C (f 2)) ≠ 0 at k2
    change D (C v) (C u) w (C (f 3)) ≠ 0 at k3
    have t := tri3 q1 q2 q3 k1 k2 k3
    have t1 : tsg o' C v f 1 = - (sg o' f * (SignType.sign (D (C v) (C u) (C (f 2)) (C (f 3))) : ℤ)) := by
      change sg o' f * (SignType.sign (D (C (f 0)) (C v) (C (f 2)) (C (f 3))) : ℤ) = _
      rw [D_swap12, sgn_neg, hu]; ring
    have t2 : tsg o' C v f 2 = sg o' f * (SignType.sign (D (C v) (C u) (C (f 1)) (C (f 3))) : ℤ) := by
      change sg o' f * (SignType.sign (D (C (f 0)) (C (f 1)) (C v) (C (f 3))) : ℤ) = _
      rw [D_swap23, D_swap12, neg_neg, hu]
    have t3 : tsg o' C v f 3 = - (sg o' f * (SignType.sign (D (C v) (C u) (C (f 1)) (C (f 2))) : ℤ)) := by
      change sg o' f * (SignType.sign (D (C (f 0)) (C (f 1)) (C (f 2)) (C v)) : ℤ) = _
      rw [D_swap34, D_swap23, D_swap12, neg_neg, sgn_neg, hu]; ring
    have goal' : w3 (Neg o' C v f) = - (sg o' f * (ψ (f 2) (f 3) - ψ (f 1) (f 3) + ψ (f 1) (f 2))) := by
      simp only [ψ]
      rw [t]
      unfold w3 Neg
      rw [t1, t2, t3]
      rcases sg_sq o' hf' with s | s <;> rw [s] <;>
        rcases sgn_cases q1 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases sgn_cases q2 with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
        rcases sgn_cases q3 with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rw [a', b', c'] <;>
        simp [a, b, c, a.le, b.le, c.le, not_lt.mpr a.le, not_lt.mpr b.le, not_lt.mpr c.le]
    rw [goal']; ring
  -- the three sums are equal
  have m2 : ∑ f ∈ newFlags K K', (if f 0 = u then sg o' f * ψ (f 1) (f 3) else 0)
      = - ∑ f ∈ newFlags K K', (if f 0 = u then sg o' f * ψ (f 2) (f 3) else 0) := by
    rw [← sum_reorder newFlags_closed (Equiv.swap 1 2) fun f => if f 0 = u then sg o' f * ψ (f 2) (f 3) else 0,
      ← sum_neg_distrib]
    refine sum_congr rfl fun f _ => ?_
    change _ = - (if f 0 = u then o'.sgn (f 0) (f 2) (f 1) (f 3) * ψ (f 1) (f 3) else 0)
    rw [o'.swap23]; unfold sg; split_ifs <;> ring
  have m3 : ∑ f ∈ newFlags K K', (if f 0 = u then sg o' f * ψ (f 1) (f 2) else 0)
      = ∑ f ∈ newFlags K K', (if f 0 = u then sg o' f * ψ (f 2) (f 3) else 0) := by
    rw [← sum_reorder newFlags_closed (Equiv.swap 1 3) fun f => if f 0 = u then sg o' f * ψ (f 2) (f 3) else 0]
    refine sum_congr rfl fun f _ => ?_
    change _ = (if f 0 = u then o'.sgn (f 0) (f 3) (f 2) (f 1) * ψ (f 2) (f 1) else 0)
    rw [o'.swap23, o'.swap34, o'.swap23, psw]; unfold sg; split_ifs <;> ring
  have m1 : - ∑ f ∈ newFlags K K', (if f 0 = u then sg o' f * ψ (f 2) (f 3) else 0)
      = ∑ f ∈ newFlags K K', (if f 1 = u ∧ Cov2 (C v) (C u) (C (f 2)) (C (f 3)) w then 1 else 0) * tsg o' C v f 0 := by
    rw [← sum_reorder newFlags_closed (Equiv.swap 0 1) fun f => if f 0 = u then sg o' f * ψ (f 2) (f 3) else 0,
      ← sum_neg_distrib]
    refine sum_congr rfl fun f _ => ?_
    change - (if f 1 = u then sg o' (f ∘ Equiv.swap 0 1) * ψ (f 2) (f 3) else 0) = _
    rw [sg_01]
    by_cases hu : f 1 = u
    · have : tsg o' C v f 0 = sg o' f * (SignType.sign (D (C v) (C (f 1)) (C (f 2)) (C (f 3))) : ℤ) := rfl
      rw [this, hu]
      simp only [ψ, phi2, true_and, ite_true]
      ring
    · simp [hu]
  rw [sum_congr rfl one, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, m2, m3]
  have s := signed_sum o o' H1 H2 C fun a b c => if a = u ∧ Cov2 (C v) (C u) (C b) (C c) w then 1 else 0
  rw [← m1] at s
  have e : ∑ f ∈ K.flags.filter (fun f => f 0 = v),
      (if f 1 = u ∧ Cov2 (C v) (C u) (C (f 2)) (C (f 3)) w then ss o C f else 0)
      = ∑ f ∈ K.flags.filter (fun f => f 0 = v),
      (if f 1 = u ∧ Cov2 (C v) (C u) (C (f 2)) (C (f 3)) w then 1 else 0) * ss o C f :=
    sum_congr rfl fun f _ => by split_ifs <;> ring
  rw [e, ← s]; ring

end

/-! ## A good direction -/

section
variable (o : Orient K) {v u : α} {C : α → V4}

open Classical in
/-- the ordered tetrahedra that begin with `v, u` -/
noncomputable def edgeF (K : Surface α) (v u : α) : Finset (Fin 4 → α) := K.flags.filter fun f => f 0 = v ∧ f 1 = u

lemma mem_edgeF {f : Fin 4 → α} : f ∈ edgeF K v u ↔ K.IsFlag f ∧ f 0 = v ∧ f 1 = u := by
  classical
  unfold edgeF; rw [mem_filter, mem_flags]

lemma ss_perm (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) : ss o C (f ∘ σ) = ss o C f := sg_dsg_perm o C σ f f

open Classical in
/-- **(f) of the text**: for a good choice of `w`, the cones that contain `w` or `-w` number at most
(positive tetrahedra at the edge) - 1, signs counted (here in ordered tetrahedra, two for each). -/
lemma good_direction (S : Finset α) (hS : ∀ f, K.IsFlag f → ∀ i, f i ∈ S)
    (gen : ∀ a ∈ S, ∀ b ∈ S, a ≠ v → a ≠ u → b ≠ v → b ≠ u → a ≠ b → D (C v) (C u) (C a) (C b) ≠ 0)
    (hne : (edgeF K v u).Nonempty) (hss : ∀ f ∈ edgeF K v u, ss o C f = 1 ∨ ss o C f = -1) :
    ∃ w : V4, (∀ a ∈ S, a ≠ v → a ≠ u → D (C v) (C u) w (C a) ≠ 0) ∧
      (∑ f ∈ edgeF K v u, (if Cov2 (C v) (C u) (C (f 2)) (C (f 3)) w then ss o C f else 0))
      + (∑ f ∈ edgeF K v u, (if Cov2 (C v) (C u) (C (f 2)) (C (f 3)) (-w) then ss o C f else 0))
      ≤ ∑ f ∈ edgeF K v u, (if ss o C f = 1 then 1 else 0) - 2 := by
  -- the chosen tetrahedron: a positive one if there is any
  obtain ⟨g, hg, hgood⟩ : ∃ g ∈ edgeF K v u, ss o C g = 1 ∨ ∀ f ∈ edgeF K v u, ss o C f = -1 := by
    by_cases h : ∃ g ∈ edgeF K v u, ss o C g = 1
    · obtain ⟨g, h1, h2⟩ := h; exact ⟨g, h1, Or.inl h2⟩
    · push Not at h
      obtain ⟨g, hg⟩ := hne
      exact ⟨g, hg, Or.inr fun f hf => (hss f hf).resolve_left (h f hf)⟩
  obtain ⟨hgf, g0, g1⟩ := mem_edgeF.mp hg
  have ginj := hgf.inj
  have n2v : g 2 ≠ v := fun h => absurd (ginj (h.trans g0.symm)) (by decide)
  have n2u : g 2 ≠ u := fun h => absurd (ginj (h.trans g1.symm)) (by decide)
  have n3v : g 3 ≠ v := fun h => absurd (ginj (h.trans g0.symm)) (by decide)
  have n3u : g 3 ≠ u := fun h => absurd (ginj (h.trans g1.symm)) (by decide)
  have n23 : g 2 ≠ g 3 := ginj.ne (by decide)
  have m2 := hS g hgf 2
  have m3 := hS g hgf 3
  set P := C v
  set Q := C u
  -- `ε = -1` avoids the cone of `g`, `ε = 1` meets it
  set ε : ℝ := if ss o C g = 1 then -1 else 1 with hε
  have hε0 : ε ≠ 0 := by rw [hε]; split_ifs <;> norm_num
  obtain ⟨r, hr, hrb⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset
    (S.image fun a => - D P Q (C (g 2)) (C a) / (ε * D P Q (C (g 3)) (C a)))
  have hr : 0 < r := hr
  have wdef : ∀ a, D P Q (C (g 2) + (ε * r) • C (g 3)) (C a) = D P Q (C (g 2)) (C a) + ε * r * D P Q (C (g 3)) (C a) := by
    intro a; simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have self0 : ∀ a : V4, D P Q a a = 0 := fun a => by simp only [D_eq]; ring
  set w : V4 := C (g 2) + (ε * r) • C (g 3) with hw
  have h23 := gen _ m2 _ m3 n2v n2u n3v n3u n23
  have w1 : ∀ a ∈ S, a ≠ v → a ≠ u → D P Q w (C a) ≠ 0 := by
    intro a ha hav hau h0
    rw [wdef] at h0
    by_cases e3 : a = g 3
    · rw [e3, self0, mul_zero, add_zero] at h0; exact h23 h0
    have hd := gen _ m3 _ ha n3v n3u hav hau (Ne.symm e3)
    apply hrb
    refine mem_image.mpr ⟨a, ha, ?_⟩
    rw [div_eq_iff (mul_ne_zero hε0 hd)]; linarith
  refine ⟨w, w1, ?_⟩
  -- the second order of the same tetrahedron
  set g' := g ∘ Equiv.swap 2 3 with hg'
  have g'f : g' ∈ edgeF K v u := mem_edgeF.mpr ⟨hgf.perm _, g0, g1⟩
  have gne : g' ≠ g := fun h => n23 (by have := congrFun h 3; exact this)
  have sg' : ss o C g' = ss o C g := ss_perm o g _
  have wrep : w = (0 : ℝ) • P + (0 : ℝ) • Q + (1 : ℝ) • C (g 2) + (ε * r) • C (g 3) := by rw [hw]; module
  have wrep' : -w = (0 : ℝ) • P + (0 : ℝ) • Q + (-1 : ℝ) • C (g 2) + (-(ε * r)) • C (g 3) := by rw [hw]; module
  have cg := cov2_iff h23 wrep
  have cg' := cov2_iff h23 wrep'
  have two : ∑ f ∈ edgeF K v u, ((if f = g then (1 : ℤ) else 0) + (if f = g' then 1 else 0)) = 2 := by
    rw [sum_add_distrib, sum_ite_eq' _ g, sum_ite_eq' _ g', ite_eq_left hg, ite_eq_left g'f]; norm_num
  rw [← two, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun f hf => ?_
  obtain ⟨hff, f0, f1⟩ := mem_edgeF.mp hf
  have finj := hff.inj
  have hd : D P Q (C (f 2)) (C (f 3)) ≠ 0 := gen _ (hS f hff 2) _ (hS f hff 3)
    (fun h => absurd (finj (h.trans f0.symm)) (by decide)) (fun h => absurd (finj (h.trans f1.symm)) (by decide))
    (fun h => absurd (finj (h.trans f0.symm)) (by decide)) (fun h => absurd (finj (h.trans f1.symm)) (by decide))
    (finj.ne (by decide))
  have nb : ¬ (Cov2 P Q (C (f 2)) (C (f 3)) w ∧ Cov2 P Q (C (f 2)) (C (f 3)) (-w)) := fun h => cov2_not_both hd h.1 h.2
  by_cases hfg : f = g ∨ f = g'
  · -- the chosen tetrahedron
    have hc : (Cov2 P Q (C (f 2)) (C (f 3)) w ↔ 0 < ε * r) ∧ ¬ Cov2 P Q (C (f 2)) (C (f 3)) (-w) := by
      rcases hfg with rfl | rfl
      · rw [cg, cg']; norm_num
      · change (Cov2 P Q (C (g 3)) (C (g 2)) w ↔ _) ∧ ¬ Cov2 P Q (C (g 3)) (C (g 2)) (-w)
        rw [cov2_comm P Q (C (g 2)) (C (g 3)) w, cov2_comm P Q (C (g 2)) (C (g 3)) (-w), cg, cg']; norm_num
    have hs : ss o C f = ss o C g := by rcases hfg with rfl | rfl; exacts [rfl, sg']
    have h1 : (if f = g then (1 : ℤ) else 0) + (if f = g' then 1 else 0) = 1 := by
      rcases hfg with rfl | rfl
      · rw [ite_eq_left rfl, ite_eq_right gne.symm]; rfl
      · rw [ite_eq_right gne, ite_eq_left rfl]; rfl
    rw [h1, hs, ite_eq_right hc.2]
    rcases hss g hg with e | e
    · have : ¬ 0 < ε * r := by rw [hε, ite_eq_left e]; linarith
      rw [ite_eq_right (mt hc.1.mp this), ite_eq_left e]; norm_num
    · have e' : ¬ ss o C g = 1 := by rw [e]; norm_num
      have : 0 < ε * r := by rw [hε, ite_eq_right e']; linarith
      rw [ite_eq_left (hc.1.mpr this), ite_eq_right e', e]; norm_num
  · push Not at hfg
    rw [ite_eq_right hfg.1, ite_eq_right hfg.2]
    by_cases a : Cov2 P Q (C (f 2)) (C (f 3)) w <;> by_cases b : Cov2 P Q (C (f 2)) (C (f 3)) (-w)
    · exact absurd ⟨a, b⟩ nb
    all_goals
      simp only [a, b, ite_true, ite_false]
      rcases hss f hf with e | e <;> rw [e] <;> norm_num

end

end Surface
end Shapes
