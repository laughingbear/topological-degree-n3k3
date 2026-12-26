import LeanShapes.Winding
import LeanShapes.Sixth

/-!
# (O) for every closed oriented surface (Proposition 1.11 of Addendum 55)
`K` is a finite list of tetrahedra in which every triangle lies in exactly two tetrahedra, with an orientation.  Nothing about
convexity, links, connectedness or Euler's relation is used.  With `F` tetrahedra, `q` of them negative, `E` edges, `Even` of
them of even degree:  `8 d ≤ 4F - E - Even + 5q`.
-/
open Finset TwoPolygons Function Filter Topology

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K : Surface α}

/-! ## The winding number at an edge does not depend on the direction -/

section wind
variable (o : Orient K) {v u : α} {C : α → V4}

open Classical in
/-- signed number of ordered tetrahedra at the edge `v u` whose cone modulo the plane of the edge contains `w` -/
noncomputable def Rw (o : Orient K) (C : α → V4) (v u : α) (w : V4) : ℤ :=
  ∑ f ∈ edgeF K v u, (if Cov2 (C v) (C u) (C (f 2)) (C (f 3)) w then ss o C f else 0)

lemma edge_chain0 (ψ : α → ℤ) : ∑ f ∈ edgeF K v u, sg o f * ψ (f 3) = 0 ∧ ∑ f ∈ edgeF K v u, sg o f * ψ (f 2) = 0 := by
  classical
  constructor
  · have h := chain0 o fun a b c => if b = v ∧ a = u then ψ c else 0
    have e : ∑ f ∈ edgeF K v u, sg o f * ψ (f 3) = - ∑ f ∈ K.flags, sg o f * (if f 2 = v ∧ f 1 = u then ψ (f 3) else 0) := by
      unfold edgeF
      rw [sum_filter, ← sum_reorder flags_closed (Equiv.swap 0 2), ← sum_neg_distrib]
      refine sum_congr rfl fun f _ => ?_
      change (if f 2 = v ∧ f 1 = u then sg o (f ∘ Equiv.swap 0 2) * ψ (f 3) else 0) = _
      rw [sg_02]; split_ifs <;> ring
    rw [e, h, neg_zero]
  · have h := chain0 o fun a b c => if c = v ∧ a = u then ψ b else 0
    have e : ∑ f ∈ edgeF K v u, sg o f * ψ (f 2) = - ∑ f ∈ K.flags, sg o f * (if f 3 = v ∧ f 1 = u then ψ (f 2) else 0) := by
      unfold edgeF
      rw [sum_filter, ← sum_reorder flags_closed (Equiv.swap 0 3), ← sum_neg_distrib]
      refine sum_congr rfl fun f _ => ?_
      change (if f 3 = v ∧ f 1 = u then sg o (f ∘ Equiv.swap 0 3) * ψ (f 2) else 0) = _
      rw [sg_03]; split_ifs <;> ring
    rw [e, h, neg_zero]

/-- all determinants of the two ends of the edge with two other corners are different from 0 -/
def GenE (C : α → V4) (v u : α) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ v → a ≠ u → b ≠ v → b ≠ u → a ≠ b → D (C v) (C u) (C a) (C b) ≠ 0

/-- the direction `w` is general for the edge `v u` -/
def GenW (C : α → V4) (v u : α) (S : Finset α) (w : V4) : Prop := ∀ a ∈ S, a ≠ v → a ≠ u → D (C v) (C u) w (C a) ≠ 0

lemma edgeF_ne {S : Finset α} (hS : ∀ f, K.IsFlag f → ∀ i, f i ∈ S) {f : Fin 4 → α} (hf : f ∈ edgeF K v u) :
    (f 2 ∈ S ∧ f 2 ≠ v ∧ f 2 ≠ u) ∧ (f 3 ∈ S ∧ f 3 ≠ v ∧ f 3 ≠ u) ∧ f 2 ≠ f 3 := by
  obtain ⟨h, h0, h1⟩ := mem_edgeF.mp hf
  have i := h.inj
  exact ⟨⟨hS f h 2, fun e => absurd (i (e.trans h0.symm)) (by decide), fun e => absurd (i (e.trans h1.symm)) (by decide)⟩,
    ⟨hS f h 3, fun e => absurd (i (e.trans h0.symm)) (by decide), fun e => absurd (i (e.trans h1.symm)) (by decide)⟩,
    i.ne (by decide)⟩

lemma Rw_indep {S : Finset α} (hS : ∀ f, K.IsFlag f → ∀ i, f i ∈ S) (g : GenE C v u S) {w w' : V4} (h : GenW C v u S w)
    (h' : GenW C v u S w') : Rw o C v u w = Rw o C v u w' := by
  classical
  rcases (edgeF K v u).eq_empty_or_nonempty with h0 | ⟨g0, hg0⟩
  · unfold Rw; rw [h0]; simp
  obtain ⟨⟨m2, a2, b2⟩, ⟨m3, a3, b3⟩, n23⟩ := edgeF_ne hS hg0
  set P := C v
  set Q := C u
  -- an extra vector in general position with everything
  obtain ⟨r, _, hrb⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset
    ((S.image fun a => - D P Q (C (g0 2)) (C a) / D P Q (C (g0 3)) (C a)) ∪
      {- D P Q w (C (g0 2)) / D P Q w (C (g0 3)), - D P Q w' (C (g0 2)) / D P Q w' (C (g0 3))})
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hrb
  obtain ⟨r1, r2, r3⟩ := hrb
  set x : V4 := C (g0 2) + r • C (g0 3) with hx
  have self0 : ∀ a : V4, D P Q a a = 0 := fun a => by simp only [D_eq]; ring
  have h23 := g _ m2 _ m3 a2 b2 a3 b3 n23
  have x1 : ∀ a ∈ S, a ≠ v → a ≠ u → D P Q x (C a) ≠ 0 := by
    intro a ha hav hau h0
    have e : D P Q x (C a) = D P Q (C (g0 2)) (C a) + r * D P Q (C (g0 3)) (C a) := by
      simp only [hx, D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at h0
    by_cases e3 : a = g0 3
    · rw [e3, self0, mul_zero, add_zero] at h0; exact h23 h0
    refine r1 (mem_image.mpr ⟨a, ha, ?_⟩)
    rw [div_eq_iff (g _ m3 _ ha a3 b3 hav hau (Ne.symm e3))]; linarith
  have x2 : ∀ y : V4, GenW C v u S y → r ≠ - D P Q y (C (g0 2)) / D P Q y (C (g0 3)) → D P Q y x ≠ 0 := by
    intro y hy hr h0
    have e : D P Q y x = D P Q y (C (g0 2)) + r * D P Q y (C (g0 3)) := by
      simp only [hx, D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at h0
    apply hr
    rw [eq_div_iff (hy _ m3 a3 b3)]; linarith
  let κ : (Fin 4 → α) → ℤ := fun f =>
    (if 0 < D P Q (C (f 2)) (C (f 3)) ∧ D P Q x (C (f 3)) < 0 ∧ 0 < D P Q x (C (f 2)) then 1 else 0)
        - (if D P Q (C (f 2)) (C (f 3)) < 0 ∧ 0 < D P Q x (C (f 3)) ∧ D P Q x (C (f 2)) < 0 then 1 else 0)
  have main : ∀ y : V4, GenW C v u S y → D P Q y x ≠ 0 → Rw o C v u y = ∑ f ∈ edgeF K v u, sg o f * κ f := by
    intro y hy hyx
    obtain ⟨c1, _⟩ := edge_chain0 o (v := v) (u := u) fun a => phi2 P Q x (C a) y
    obtain ⟨_, c2⟩ := edge_chain0 o (v := v) (u := u) fun a => phi2 P Q x (C a) y
    have e : ∀ f ∈ edgeF K v u, (if Cov2 P Q (C (f 2)) (C (f 3)) y then ss o C f else 0)
        = sg o f * κ f + sg o f * phi2 P Q x (C (f 3)) y - sg o f * phi2 P Q x (C (f 2)) y := by
      intro f hf
      obtain ⟨⟨k2, k2v, k2u⟩, ⟨k3, k3v, k3u⟩, k23⟩ := edgeF_ne hS hf
      have t := tri3 (g _ k2 _ k3 k2v k2u k3v k3u k23) (x1 _ k3 k3v k3u) (x1 _ k2 k2v k2u) hyx (hy _ k2 k2v k2u)
        (hy _ k3 k3v k3u)
      change _ = κ f at t
      obtain ⟨_, h0, h1⟩ := mem_edgeF.mp hf
      have e1 : (if Cov2 P Q (C (f 2)) (C (f 3)) y then ss o C f else 0) = sg o f * phi2 P Q (C (f 2)) (C (f 3)) y := by
        unfold ss phi2; rw [h0, h1]; split_ifs <;> ring
      rw [e1, ← t]; ring
    unfold Rw
    rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, c1, c2]; ring
  rw [main w h (x2 w h r2), main w' h' (x2 w' h' r3)]

/-- the swap of the last two corners shows that the count is even -/
lemma two_dvd_Rw (w : V4) : (2 : ℤ) ∣ Rw o C v u w := by
  classical
  have key : ((Rw o C v u w : ℤ) : ZMod 2) = 0 := ?_
  · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp key
  unfold Rw
  push_cast
  refine sum_involution (fun f _ => f ∘ Equiv.swap 2 3) ?_ ?_ ?_ ?_
  · intro f _
    rw [ss_perm, show (f ∘ Equiv.swap 2 3) 2 = f 3 from rfl, show (f ∘ Equiv.swap 2 3) 3 = f 2 from rfl]
    simp only [cov2_comm (C v) (C u) (C (f 2)) (C (f 3)) w]
    exact CharTwo.add_self_eq_zero _
  · intro f hf _ e
    exact absurd ((mem_edgeF.mp hf).1.inj (congrFun e 3)) (by decide)
  · intro f hf
    obtain ⟨h, h0, h1⟩ := mem_edgeF.mp hf
    exact mem_edgeF.mpr ⟨h.perm _, h0, h1⟩
  · intro f _; funext i; simp

lemma card_edgeF (huv : v ≠ u) : ((edgeF K v u).card : ℤ) = 2 * K.deg {v, u} := by
  classical
  have := flags_at2 K huv
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at this
  rw [← this]; unfold edgeF; congr!

/-- **At one edge**: `W(z) + W(-z) ≤ k - 1`, and `≤ k - 2` if the degree `k` is even (two orders for each tetrahedron). -/
lemma edge_bound {S : Finset α} (hS : ∀ f, K.IsFlag f → ∀ i, f i ∈ S) (g : GenE C v u S) {z : V4} (hz : GenW C v u S z)
    (hne : (edgeF K v u).Nonempty) (hss : ∀ f ∈ edgeF K v u, ss o C f = 1 ∨ ss o C f = -1) :
    Rw o C v u z + Rw o C v u (-z) ≤ 2 * K.deg {v, u} - 2 - (if Odd (K.deg {v, u}) then 0 else 2) := by
  classical
  obtain ⟨g0, hg0⟩ := id hne
  have huv : v ≠ u := by
    obtain ⟨h, h0, h1⟩ := mem_edgeF.mp hg0
    rw [← h0, ← h1]; exact h.inj.ne (by decide)
  obtain ⟨w, w1, w2⟩ := good_direction o (C := C) S hS g hne hss
  change Rw o C v u w + Rw o C v u (-w) ≤ _ at w2
  have neg : ∀ y, GenW C v u S y → GenW C v u S (-y) := fun y hy a ha h1 h2 => by
    rw [show D (C v) (C u) (-y) (C a) = - D (C v) (C u) y (C a) by simp only [D_eq, Pi.neg_apply]; ring]
    exact neg_ne_zero.mpr (hy a ha h1 h2)
  have i1 := Rw_indep o hS g hz w1
  have i2 := Rw_indep o hS g (neg z hz) (neg w w1)
  have i3 := Rw_indep o hS g w1 (neg w w1)
  rw [i1, i2]
  have hc := card_edgeF (K := K) huv
  have pn := card_filter_add_card_filter_not (s := edgeF K v u) (fun f => ss o C f = 1)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at w2
  have pn' : (((edgeF K v u).filter fun f => ss o C f = 1).card : ℤ) + ((edgeF K v u).filter fun f => ¬ ss o C f = 1).card
      = 2 * K.deg {v, u} := by rw [← hc]; exact_mod_cast pn
  -- negative orders come in pairs
  have two : ((edgeF K v u).filter fun f => ¬ ss o C f = 1).card = 0 ∨
      2 ≤ ((edgeF K v u).filter fun f => ¬ ss o C f = 1).card := by
    rcases ((edgeF K v u).filter fun f => ¬ ss o C f = 1).eq_empty_or_nonempty with h0 | ⟨f, hf⟩
    · left; rw [h0]; rfl
    · right
      obtain ⟨h1, h2⟩ := mem_filter.mp hf
      obtain ⟨a, b, c⟩ := mem_edgeF.mp h1
      have hne : f ∘ Equiv.swap 2 3 ≠ f := fun h => absurd (a.inj (congrFun h 3)) (by decide)
      rw [← card_pair hne]
      refine card_le_card fun f' hf' => ?_
      simp only [mem_insert, mem_singleton] at hf'
      rcases hf' with rfl | rfl
      · exact mem_filter.mpr ⟨mem_edgeF.mpr ⟨a.perm _, b, c⟩, by rw [ss_perm]; exact h2⟩
      · exact hf
  obtain ⟨m, hm⟩ := two_dvd_Rw o (C := C) (v := v) (u := u) w
  rw [← i3, hm] at w2 ⊢
  split_ifs with ho
  · omega
  · obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ho
    rw [hr] at pn' ⊢
    push_cast at pn' ⊢
    omega

end wind

/-! ## One tetrahedron: corners against edges -/

/-- `2 C(m,3) - 2 C(m,2) + ...`: the sum over all 24 orders vanishes for every pattern of signs -/
lemma order_sum : ∀ b : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
    (2 * ((if b (σ 1) ∧ b (σ 2) ∧ b (σ 3) then (1 : ℤ) else 0) + (if ¬ b (σ 1) ∧ ¬ b (σ 2) ∧ ¬ b (σ 3) then 1 else 0))
      - 3 * ((if b (σ 2) ∧ b (σ 3) then 1 else 0) + (if ¬ b (σ 2) ∧ ¬ b (σ 3) then 1 else 0)) + 1) = 0 := by
  decide +kernel

open Classical in
/-- sum of the edge counts over all ordered tetrahedra -/
noncomputable def EE (o : Orient K) (C : α → V4) (z : V4) : ℤ :=
  ∑ f ∈ K.flags, (if Cov2 (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) z then ss o C f else 0)

/-- **The identity**: `Σ_v (W_v(z) + W_v(-z)) = Σ_e (W_e(z) + W_e(-z)) - 2(p - q)`. -/
lemma corner_edge_identity (o : Orient K) {C : α → V4} {z : V4}
    (h : ∀ f, K.IsFlag f → D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0)
    (hz : ∀ f, K.IsFlag f → D z (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0) :
    2 * (AA o C z + AA o C (-z)) = 3 * (EE o C z + EE o C (-z)) - ∑ f ∈ K.flags, ss o C f := by
  classical
  let G : (Fin 4 → α) → ℤ := fun f => ss o C f *
    (2 * ((if Cov3 (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) z then 1 else 0)
        + (if Cov3 (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) (-z) then 1 else 0))
      - 3 * ((if Cov2 (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) z then 1 else 0)
        + (if Cov2 (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) (-z) then 1 else 0)) + 1)
  have e : 2 * (AA o C z + AA o C (-z)) - 3 * (EE o C z + EE o C (-z)) + ∑ f ∈ K.flags, ss o C f = ∑ f ∈ K.flags, G f := by
    unfold AA EE
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    simp only [G]
    unfold phi ss
    split_ifs <;> ring
  have s : ∑ σ : Equiv.Perm (Fin 4), ∑ f ∈ K.flags, G (f ∘ σ) = 24 * ∑ f ∈ K.flags, G f := by
    rw [sum_congr rfl fun σ _ => sum_reorder flags_closed σ G, sum_const, card_univ, Fintype.card_perm]
    simp [Nat.factorial]
  have t : ∑ σ : Equiv.Perm (Fin 4), ∑ f ∈ K.flags, G (f ∘ σ) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun f hf => ?_
    have hf := mem_flags.mp hf
    obtain ⟨c0, c1, c2, c3, hu⟩ := exists_coef (h f hf) z
    set c : Fin 4 → ℝ := ![c0, c1, c2, c3] with hc
    have rep : z = ∑ i, c i • C (f i) := by
      rw [hu, Fin.sum_univ_four]; rfl
    have repσ : ∀ σ : Equiv.Perm (Fin 4), z = c (σ 0) • C (f (σ 0)) + c (σ 1) • C (f (σ 1)) + c (σ 2) • C (f (σ 2))
        + c (σ 3) • C (f (σ 3)) := by
      intro σ
      rw [← Fin.sum_univ_four (fun i => c (σ i) • C (f (σ i))), Equiv.sum_comp σ fun i => c i • C (f i)]; exact rep
    have cne : ∀ i, c i ≠ 0 := by
      intro i h0
      have r := repσ (Equiv.swap 0 i)
      have d := coef0 r
      have k := hz _ (hf.perm (Equiv.swap 0 i))
      rw [Equiv.swap_apply_left, h0, zero_mul] at d
      exact k d
    let b : Fin 4 → Bool := fun i => decide (0 < c i)
    have term : ∀ σ : Equiv.Perm (Fin 4), G (f ∘ σ) = ss o C f *
        (2 * ((if b (σ 1) ∧ b (σ 2) ∧ b (σ 3) then (1 : ℤ) else 0) + (if ¬ b (σ 1) ∧ ¬ b (σ 2) ∧ ¬ b (σ 3) then 1 else 0))
        - 3 * ((if b (σ 2) ∧ b (σ 3) then 1 else 0) + (if ¬ b (σ 2) ∧ ¬ b (σ 3) then 1 else 0)) + 1) := by
      intro σ
      have hd : D (C (f (σ 0))) (C (f (σ 1))) (C (f (σ 2))) (C (f (σ 3))) ≠ 0 := h _ (hf.perm σ)
      have r := repσ σ
      have r' : -z = (- c (σ 0)) • C (f (σ 0)) + (- c (σ 1)) • C (f (σ 1)) + (- c (σ 2)) • C (f (σ 2))
        + (- c (σ 3)) • C (f (σ 3)) := by nth_rewrite 1 [r]; module
      have hb : ∀ i, (b i = true) ↔ 0 < c i := fun i => by simp [b]
      have hb' : ∀ i, 0 < - c i ↔ ¬ 0 < c i := fun i => by
        rw [not_lt, neg_pos]; exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (cne i)⟩
      have g1 := cov3_iff hd r
      have g2 := cov3_iff hd r'
      have g3 := cov2_iff hd r
      have g4 := cov2_iff hd r'
      simp only [G, ss_perm, comp_apply]
      simp only [g1, g2, g3, g4, hb', hb]
    rw [sum_congr rfl fun σ _ => term σ, ← mul_sum, order_sum b, mul_zero]
  rw [t] at s
  have : ∑ f ∈ K.flags, G f = 0 := by linarith
  linarith

/-! ## The sum over the edges -/

/-- the ordered edges -/
def ordE (K : Surface α) : Finset (α × α) := (K.verts ×ˢ K.verts).filter fun p => ({p.1, p.2} : Finset α) ∈ K.edges

lemma mem_ordE {p : α × α} : p ∈ ordE K ↔ ({p.1, p.2} : Finset α) ∈ K.edges := by
  unfold ordE
  rw [mem_filter, mem_product, and_iff_right_iff_imp]
  intro h
  obtain ⟨t, ht, hs, _⟩ := mem_edges.mp h
  exact ⟨mem_verts.mpr ⟨t, ht, hs (by simp)⟩, mem_verts.mpr ⟨t, ht, hs (by simp)⟩⟩

/-- every edge has two orders -/
lemma sum_ordE (G : Finset α → ℤ) : ∑ p ∈ ordE K, G {p.1, p.2} = 2 * ∑ e ∈ K.edges, G e := by
  rw [← sum_fiberwise_of_maps_to (t := K.edges) (g := fun p : α × α => ({p.1, p.2} : Finset α)) fun p hp => mem_ordE.mp hp,
    mul_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (edges_card he)
  have : (ordE K).filter (fun p => ({p.1, p.2} : Finset α) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_ordE, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h⟩
      have h1 : a ∈ ({x, y} : Finset α) := h ▸ (by simp)
      have h2 : b ∈ ({x, y} : Finset α) := h ▸ (by simp)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hab
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨he, rfl⟩
      · exact ⟨by rw [pair_comm]; exact he, pair_comm _ _⟩
  rw [this, sum_pair (by simp [hab]), pair_comm b a]; ring

lemma sum_edgeF (G : (Fin 4 → α) → ℤ) : ∑ f ∈ K.flags, G f = ∑ p ∈ ordE K, ∑ f ∈ edgeF K p.1 p.2, G f := by
  classical
  have hm : ∀ f ∈ K.flags, (f 0, f 1) ∈ ordE K := by
    intro f hf
    have hf := mem_flags.mp hf
    refine mem_ordE.mpr (mem_edges.mpr ⟨_, hf, ?_, card_pair (hf.inj.ne (by decide))⟩)
    intro w; simp; tauto
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun p _ => sum_congr ?_ fun _ _ => rfl
  ext f
  rw [mem_filter, mem_edgeF, mem_flags, Prod.ext_iff]

/-- the number of edges of even degree -/
def evenE (K : Surface α) : ℕ := (K.edges.filter fun e => ¬ Odd (K.deg e)).card

/-- the corners and the point `z` are in general position (all corners, not only those of one tetrahedron), and `x` is an
extra point -/
structure TotS (S : Finset α) (C : α → V4) (x z : V4) : Prop where
  t4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → D (C a) (C b) (C c) (C d) ≠ 0
  tz : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → D z (C a) (C b) (C c) ≠ 0
  tx : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → D x (C a) (C b) (C c) ≠ 0
  txz : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D x z (C a) (C b) ≠ 0

lemma flag_verts {f : Fin 4 → α} (hf : K.IsFlag f) (i : Fin 4) : f i ∈ K.verts :=
  mem_verts.mpr ⟨_, hf, by fin_cases i <;> simp⟩

/-- (O) in total general position -/
lemma closed_O_tot (o : Orient K) {C : α → V4} {x z : V4} (T : TotS K.verts C x z) :
    192 * degree o C z ≤ 96 * K.facets.card - 24 * K.edges.card - 24 * evenE K + 5 * negF o C := by
  classical
  have g0 : ∀ f, K.IsFlag f → D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0 := fun f hf => by
    have m := flag_verts hf
    have i := hf.inj
    exact T.t4 _ (m 0) _ (m 1) _ (m 2) _ (m 3) (i.ne (by decide)) (i.ne (by decide)) (i.ne (by decide)) (i.ne (by decide))
      (i.ne (by decide)) (i.ne (by decide))
  have gz : ∀ f, K.IsFlag f → D z (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0 := fun f hf => by
    have m := flag_verts hf
    have i := hf.inj
    exact T.tz _ (m 1) _ (m 2) _ (m 3) (i.ne (by decide)) (i.ne (by decide)) (i.ne (by decide))
  have gx : ∀ y, TotS K.verts C x y → Gx K C x y := by
    intro y T
    have h : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ K.facets → (a ∈ K.verts ∧ b ∈ K.verts ∧ c ∈ K.verts ∧ d ∈ K.verts) ∧
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
      intro a b c d hf
      have m := flag_verts (f := ![a, b, c, d]) hf
      exact ⟨⟨m 0, m 1, m 2, m 3⟩, facet_ne hf⟩
    constructor <;> intro a b c d hf <;> obtain ⟨⟨m1, m2, m3, m4⟩, n1, n2, n3, n4, n5, n6⟩ := h a b c d hf
    · exact T.t4 a m1 b m2 c m3 d m4 n1 n2 n3 n4 n5 n6
    · exact T.tx a m1 b m2 c m3 n1 n2 n4
    · exact T.tz a m1 b m2 c m3 n1 n2 n4
    · exact T.txz a m1 b m2 n1
  have Tn : TotS K.verts C x (-z) := by
    refine ⟨T.t4, fun a ha b hb c hc h1 h2 h3 => ?_, T.tx, fun a ha b hb h1 => ?_⟩
    · rw [D_neg1]; exact neg_ne_zero.mpr (T.tz a ha b hb c hc h1 h2 h3)
    · rw [D_neg2]; exact neg_ne_zero.mpr (T.txz a ha b hb h1)
  have dd : degree o C (-z) = degree o C z := degree_indep o (gx _ Tn) (gx _ T)
  have pb := point_bound o g0 gz
  rw [dd] at pb
  have idt := corner_edge_identity o g0 gz
  have ssum := sum_ss o g0
  have cf := card_flags (K := K)
  -- the edges
  have eb : EE o C z + EE o C (-z) ≤ ∑ p ∈ ordE K, (2 * (K.deg {p.1, p.2} : ℤ) - 2 - (if Odd (K.deg {p.1, p.2}) then 0 else 2)) := by
    unfold EE
    rw [sum_edgeF, sum_edgeF, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hne : (edgeF K p.1 p.2).Nonempty := by
      have he := mem_ordE.mp hp
      have h3 := three_le_deg he
      have hp12 : p.1 ≠ p.2 := fun h => by
        have := edges_card he; rw [h] at this; simp at this
      have := card_edgeF (K := K) hp12
      rw [← card_pos]; omega
    obtain ⟨g1, hg1⟩ := id hne
    obtain ⟨q1, q2, q3⟩ := mem_edgeF.mp hg1
    have m0 : p.1 ∈ K.verts := q2 ▸ flag_verts q1 0
    have m1 : p.2 ∈ K.verts := q3 ▸ flag_verts q1 1
    have h01 : p.1 ≠ p.2 := by rw [← q2, ← q3]; exact q1.inj.ne (by decide)
    have := edge_bound o (C := C) (v := p.1) (u := p.2) (S := K.verts) (fun f hf => flag_verts hf)
      (fun a ha b hb h1 h2 h3 h4 h5 => T.t4 _ m0 _ m1 _ ha _ hb h01 h1.symm h3.symm h2.symm h4.symm h5)
      (z := z) (fun a ha h1 h2 => by
        rw [D_swap23, D_swap12, neg_neg]
        exact T.tz _ m0 _ m1 _ ha h01 h1.symm h2.symm) hne
      (fun f hf => ss_cases o (mem_edgeF.mp hf).1 (g0 f (mem_edgeF.mp hf).1))
    convert this using 2 <;>
    · unfold Rw
      refine sum_congr rfl fun f hf => ?_
      obtain ⟨_, r1, r2⟩ := mem_edgeF.mp hf
      rw [r1, r2]
  rw [sum_ordE fun e => 2 * (K.deg e : ℤ) - 2 - (if Odd (K.deg e) then 0 else 2)] at eb
  have e1 : ∑ e ∈ K.edges, (2 * (K.deg e : ℤ) - 2 - (if Odd (K.deg e) then 0 else 2))
      = 12 * K.facets.card - 2 * K.edges.card - 2 * evenE K := by
    have a := sum_deg (K := K)
    have a' : ∑ e ∈ K.edges, (K.deg e : ℤ) = 6 * K.facets.card := by exact_mod_cast a
    have b : ∑ e ∈ K.edges, (if Odd (K.deg e) then (0 : ℤ) else 2) = 2 * evenE K := by
      unfold evenE
      rw [card_filter]; push_cast; rw [mul_sum]
      exact sum_congr rfl fun e _ => by by_cases h : Odd (K.deg e) <;> simp [h]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, a', b, sum_const, nsmul_eq_mul]; ring
  rw [e1] at eb
  rw [ssum, cf] at idt
  linarith

end Surface
end Shapes
