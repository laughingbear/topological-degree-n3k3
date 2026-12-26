import LeanShapes.ClosedSurface

/-!
# (O) for every closed oriented surface and every general map
The map is moved a little into total general position; degree and signs do not change.
-/
open Finset TwoPolygons Function Filter Topology

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α]

section generic
variable {S : Finset α}

/-- parameters: the images of the corners in `S`, and the extra point -/
abbrev PS (S : Finset α) := (S → V4) × V4

/-- the vertex map given by a parameter -/
def mapS (θ : PS S) (a : α) : V4 := if h : a ∈ S then θ.1 ⟨a, h⟩ else 0

lemma mapS_mem (θ : PS S) {a : α} (h : a ∈ S) : mapS θ a = θ.1 ⟨a, h⟩ := dif_pos h

lemma an_mapS (a : α) : An (fun θ : PS S => mapS θ a) := by
  by_cases h : a ∈ S
  · simp only [mapS_mem _ h]; exact An.lin (by fun_prop) fun _ _ _ => rfl
  · have : (fun θ : PS S => mapS θ a) = fun _ => 0 := by funext θ; exact dif_neg h
    rw [this]; exact ⟨continuous_const, fun _ _ _ _ => analyticAt_const⟩

lemma an_xS : An (fun θ : PS S => θ.2) := An.lin (by fun_prop) fun _ _ _ => rfl
lemma an_cS (z : V4) : An (fun _ : PS S => z) := ⟨continuous_const, fun _ _ _ _ => analyticAt_const⟩

/-- general maps are dense -/
lemma OD_totS {z p q r : V4} (hz : D z p q r ≠ 0) : OD {θ : PS S | TotS S (mapS θ) θ.2 z} := by
  have wit : ∀ g : α → V4, ∀ w : V4, ∀ a ∈ S, mapS ((fun a : S => g a), w) a = g a := fun g w a ha => by
    rw [mapS_mem _ ha]
  have e4 : D e0 TwoPolygons.e1 TwoPolygons.e2 e3 ≠ 0 := by
    simp [D_eq, e0, TwoPolygons.e1, TwoPolygons.e2, e3]
  have s1 : OD {θ : PS S | ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      D (mapS θ a) (mapS θ b) (mapS θ c) (mapS θ d) ≠ 0} := by
    refine OD_ball S fun a ha => OD_ball S fun b hb => OD_ball S fun c hc => OD_ball S fun d hd => ?_
    refine OD_imp fun h1 => OD_imp fun h2 => OD_imp fun h3 => OD_imp fun h4 => OD_imp fun h5 => OD_imp fun h6 => ?_
    let g : α → V4 := fun x => if x = a then e0 else if x = b then TwoPolygons.e1 else if x = c then TwoPolygons.e2 else e3
    refine OD_D (an_mapS a) (an_mapS b) (an_mapS c) (an_mapS d) ⟨((fun a : S => g a), 0), ?_⟩
    rw [wit g 0 a ha, wit g 0 b hb, wit g 0 c hc, wit g 0 d hd]
    simpa [g, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm] using e4
  have s2 : OD {θ : PS S | ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      D z (mapS θ a) (mapS θ b) (mapS θ c) ≠ 0} := by
    refine OD_ball S fun a ha => OD_ball S fun b hb => OD_ball S fun c hc => ?_
    refine OD_imp fun h1 => OD_imp fun h2 => OD_imp fun h3 => ?_
    let g : α → V4 := fun x => if x = a then p else if x = b then q else r
    refine OD_D (an_cS z) (an_mapS a) (an_mapS b) (an_mapS c) ⟨((fun a : S => g a), 0), ?_⟩
    rw [wit g 0 a ha, wit g 0 b hb, wit g 0 c hc]
    simpa [g, h1.symm, h2.symm, h3.symm] using hz
  have s3 : OD {θ : PS S | ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      D θ.2 (mapS θ a) (mapS θ b) (mapS θ c) ≠ 0} := by
    refine OD_ball S fun a ha => OD_ball S fun b hb => OD_ball S fun c hc => ?_
    refine OD_imp fun h1 => OD_imp fun h2 => OD_imp fun h3 => ?_
    let g : α → V4 := fun x => if x = a then p else if x = b then q else r
    refine OD_D an_xS (an_mapS a) (an_mapS b) (an_mapS c) ⟨((fun a : S => g a), z), ?_⟩
    rw [wit g z a ha, wit g z b hb, wit g z c hc]
    simpa [g, h1.symm, h2.symm, h3.symm] using hz
  have s4 : OD {θ : PS S | ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D θ.2 z (mapS θ a) (mapS θ b) ≠ 0} := by
    refine OD_ball S fun a ha => OD_ball S fun b hb => OD_imp fun h1 => ?_
    let g : α → V4 := fun x => if x = a then q else r
    refine OD_D an_xS (an_cS z) (an_mapS a) (an_mapS b) ⟨((fun a : S => g a), p), ?_⟩
    rw [wit g p a ha, wit g p b hb]
    have : D p z q r ≠ 0 := by rw [D_swap12]; exact neg_ne_zero.mpr hz
    simpa [g, h1.symm] using this
  have := s1.inter (s2.inter (s3.inter s4))
  convert this using 1
  ext θ
  exact ⟨fun h => ⟨h.t4, h.tz, h.tx, h.txz⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end generic

variable {K : Surface α}

lemma sign_of_nb {a b c d a' b' c' d' : V4} (h : D a b c d ≠ 0) (h' : D a' b' c' d' ≠ 0)
    (e : TwoPolygons.nb a b c d = TwoPolygons.nb a' b' c' d') :
    (SignType.sign (D a b c d) : ℤ) = (SignType.sign (D a' b' c' d') : ℤ) := by
  unfold TwoPolygons.nb at e
  rcases sgn_cases h with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases sgn_cases h' with ⟨p', q'⟩ | ⟨p', q'⟩ <;> rw [q, q']
  · simp [p', not_lt.mpr p.le] at e
  · simp [p, not_lt.mpr p'.le] at e

/-- **(O) for every closed oriented triangulated surface** (each triangle in exactly two tetrahedra) and every map for which
the four images of each tetrahedron are independent and `z` lies on no span of three of them:
`8 d ≤ 4F - E - Even + 5q` (times 24; `negF` is 24 times the number `q` of negative tetrahedra). -/
theorem closed_O (o : Orient K) {C : α → V4} {z : V4}
    (hC : ∀ f, K.IsFlag f → Reg (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) z) :
    192 * degree o C z ≤ 96 * K.facets.card - 24 * K.edges.card - 24 * evenE K + 5 * negF o C := by
  classical
  rcases K.facets.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
  · have e1 : K.edges = ∅ := by unfold edges; rw [h0]; rfl
    have e2 : degree o C z = 0 := by unfold degree; rw [h0]; rfl
    have e3 : evenE K = 0 := by unfold evenE; rw [e1]; rfl
    rw [e2, h0, e1, e3]; simp
  obtain ⟨w, _, hw⟩ := exists_enum ht
  have hz := (hC w (by unfold IsFlag; rw [hw]; exact ht)).h1
  let S := K.verts
  let θ0 : PS S := ((fun a : S => C a), 0)
  have e0 : ∀ a ∈ S, mapS θ0 a = C a := fun a ha => by rw [mapS_mem _ ha]
  have hmem : ∀ f ∈ K.flags, ∀ i, f i ∈ S := fun f hf i => flag_verts (mem_flags.mp hf) i
  have ev : ∀ᶠ θ in 𝓝 θ0, ∀ f ∈ K.flags,
      cov (mapS θ (f 0)) (mapS θ (f 1)) (mapS θ (f 2)) (mapS θ (f 3)) z
        = cov (mapS θ0 (f 0)) (mapS θ0 (f 1)) (mapS θ0 (f 2)) (mapS θ0 (f 3)) z ∧
      (D (mapS θ (f 0)) (mapS θ (f 1)) (mapS θ (f 2)) (mapS θ (f 3)) ≠ 0 ∧
        TwoPolygons.nb (mapS θ (f 0)) (mapS θ (f 1)) (mapS θ (f 2)) (mapS θ (f 3))
        = TwoPolygons.nb (mapS θ0 (f 0)) (mapS θ0 (f 1)) (mapS θ0 (f 2)) (mapS θ0 (f 3))) := by
    rw [Filter.eventually_all_finset]
    intro f hf
    have r : Reg (mapS θ0 (f 0)) (mapS θ0 (f 1)) (mapS θ0 (f 2)) (mapS θ0 (f 3)) z := by
      rw [e0 _ (hmem f hf 0), e0 _ (hmem f hf 1), e0 _ (hmem f hf 2), e0 _ (hmem f hf 3)]
      exact hC f (mem_flags.mp hf)
    exact (cov_stable' (an_mapS _) (an_mapS _) (an_mapS _) (an_mapS _) r).and
      (nb_ev (an_mapS _) (an_mapS _) (an_mapS _) (an_mapS _) r.h0)
  obtain ⟨θ, h1, h2⟩ := ((mem_closure_iff_frequently.mp ((OD_totS (S := S) hz).2 θ0)).and_eventually ev).exists
  have main := closed_O_tot o h1
  have a := degree_flags o (mapS θ) z
  have b := degree_flags o C z
  have c : ∑ f ∈ K.flags, Q o (mapS θ) z f = ∑ f ∈ K.flags, Q o C z f := by
    refine sum_congr rfl fun f hf => ?_
    unfold Q
    rw [(h2 f hf).1, e0 _ (hmem f hf 0), e0 _ (hmem f hf 1), e0 _ (hmem f hf 2), e0 _ (hmem f hf 3)]
  rw [c, ← b] at a
  have d : degree o (mapS θ) z = degree o C z := by linarith
  have e : negF o (mapS θ) = negF o C := by
    unfold negF
    congr 1
    refine filter_congr fun f hf => ?_
    obtain ⟨_, k1, k2⟩ := h2 f hf
    rw [e0 _ (hmem f hf 0), e0 _ (hmem f hf 1), e0 _ (hmem f hf 2), e0 _ (hmem f hf 3)] at k2
    have := sign_of_nb k1 (hC f (mem_flags.mp hf)).h0 k2
    unfold ss; rw [this]
  rw [d, e] at main
  exact main

/-- The form of the text, with Euler's relation `E = F + V` as a hypothesis (it holds for closed 3-manifolds):
`8 d ≤ 2E - 4V + Odd + 5q`. -/
theorem closed_O_euler (o : Orient K) {C : α → V4} {z : V4}
    (hC : ∀ f, K.IsFlag f → Reg (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) z)
    (hE : K.edges.card = K.facets.card + K.verts.card) :
    192 * degree o C z ≤ 48 * K.edges.card - 96 * K.verts.card
      + 24 * (K.edges.filter fun e => Odd (K.deg e)).card + 5 * negF o C := by
  have a := closed_O o hC
  have b := card_filter_add_card_filter_not (s := K.edges) (fun e => Odd (K.deg e))
  have b' : ((K.edges.filter fun e => Odd (K.deg e)).card : ℤ) + evenE K = K.edges.card := by
    unfold evenE; exact_mod_cast b
  have hE' : (K.edges.card : ℤ) = K.facets.card + K.verts.card := by exact_mod_cast hE
  linarith

end Surface
end Shapes
