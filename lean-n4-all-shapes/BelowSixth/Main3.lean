import BelowSixth.Main2

/-!
# P707, section 6: the induction, and the bound for a real part from the checked lists
-/
open Finset TwoPolygons Auto
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q p0 q0 a b c d : V5} {ω : ℝ} {tp tq : V5 → V5 → Prop} {L : NL} {U V : Finset (Finset V5)}

section
variable {SP SR : List Shp} (cx : Cx X C p0 q0 U SP SR)
include cx

open Classical in
/-- open ends at one tetrahedron = glued faces without neighbour in `U` -/
lemma opc_sum (h : Fm ω X p q a b c d) (hR : Role X C p0 q0 p q tp tq) (R : Rel X C p q tp tq a b c d L)
    (hSU : ({a, b, c, d} : Finset V5) ∈ U) (n1 : L.f1 ≠ 0) (n2 : L.f2 ≠ 0) (n3 : L.f3 ≠ 0)
    (h0 : L.f0 = 0 → ∃ v, v ≠ d ∧ insert v {a, b, c} ∈ U) :
    (opc X p0 q0 U {a, b, c, d} : ℤ) = ∑ f ∈ (glu (vw L)).toFinset, if Opn X p0 q0 U (ft a b c d f) then 1 else 0 := by
  have h8 : 8 ≤ X.card := le_trans (by omega) cx.h20
  obtain ⟨_, _, hpq⟩ := hR.ends cx.hp cx.hq cx.hpq
  have b4 : ∀ S ∈ ball X p0 q0, S.card = 4 := fun S hS => cx.tr.c4 S hS
  -- an open end is at a glued face
  have key : ∀ f < 4, Opn X p0 q0 U (ft a b c d f) → f ∈ glu (vw L) := by
    rintro f hf ⟨S', s1, s2, s3⟩
    obtain ⟨v, v1, _, rfl⟩ := ex_cap (ft_card h.card hf) (b4 S' s1) s3
    have hv : v ≠ fw a b c d f := fun e => by rw [e, ft_ins h.card hf] at s2; exact s2 hSU
    have hb := fun k => nb_brd cx.hX h8 cx.hall h hpq R hf k hv (by rw [hR.ball]; exact s1)
    refine glu_mem.mpr ⟨hf, ?_⟩
    by_contra hk
    have : (vw L).f f = 0 := by
      by_contra k0; exact hb (by omega)
    interval_cases f
    · obtain ⟨w, w1, w2⟩ := h0 this
      have := nb_one cx.hX h8 cx.hall h hpq (f := 0) (by omega) hv (v := w) w1 (by rw [hR.ball]; exact s1) (by rw [hR.ball]; exact cx.hU w2)
      rw [this] at s2; exact s2 w2
    · exact n1 this
    · exact n2 this
    · exact n3 this
  have e : (({a, b, c, d} : Finset V5).filter fun x => ∃ S' ∈ ball X p0 q0, S' ∉ U ∧ ({a, b, c, d} : Finset V5).erase x ⊆ S') =
      ((glu (vw L)).toFinset.filter fun f => Opn X p0 q0 U (ft a b c d f)).image (fw a b c d) := by
    ext x
    simp only [mem_filter, mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨f, hf, rfl⟩ := fw_all h1
      rw [ft_erase h.card hf] at h2
      exact ⟨f, ⟨key f hf h2, h2⟩, rfl⟩
    · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
      have hf := (glu_mem.mp h1).1
      refine ⟨fw_mem hf, ?_⟩
      rw [ft_erase h.card hf]; exact h2
  unfold opc
  rw [e, card_image_of_injOn, card_filter]
  · push_cast; rfl
  · intro f hf g hg k
    simp only [coe_filter, Set.mem_setOf_eq, List.mem_toFinset] at hf hg
    exact fw_inj h.card (glu_mem.mp hf.1).1 (glu_mem.mp hg.1).1 k

/-- **one tetrahedron with everything behind its glued faces** -/
theorem node_all (ih : BrC X C p0 q0 U SP V.card) (hw : ω * ω = 1) (h : Fm ω X p q a b c d) (hR : Role X C p0 q0 p q tp tq) (R : Rel X C p q tp tq a b c d L)
    (ok : okL L = true) (br : Br U V {a, b, c, d}) (n1 : L.f1 ≠ 0) (n2 : L.f2 ≠ 0) (n3 : L.f3 ≠ 0)
    (hin : ∀ N ∈ U, N ≠ {a, b, c, d} → (({a, b, c, d} : Finset V5) ∩ N).card = 3 → N ∈ V ∨ L.f0 = 0 ∧ ({a, b, c} : Finset V5) ⊆ N)
    (h0 : L.f0 = 0 → ∃ v, v ≠ d ∧ insert v {a, b, c} ∈ U ∧ insert v {a, b, c} ∉ V) :
    ∃ (s : ℕ → ℕ) (k : ℕ → ℤ) (B : ℕ → Finset (Finset V5)), Bch X C p q a b c d L V s B ∧ (∀ f ∈ glu (vw L), Der (FormsOf (SP.map Shp.g)) (cbf L f) (s f) (k f)) ∧
      Tw X C p0 q0 U V = wN L + ((glu (vw L)).map k).sum := by
  classical
  have h8 : 8 ≤ X.card := le_trans (by omega) cx.h20
  obtain ⟨_, _, hpq⟩ := hR.ends cx.hp cx.hq cx.hpq
  have hSU : ({a, b, c, d} : Finset V5) ∈ U := br.sub br.mem
  have b4 : ∀ S ∈ ball X p0 q0, S.card = 4 := fun S hS => cx.tr.c4 S hS
  have H := fun f hf => face_br cx ih h hR R ok br hin (f := f) hf
  choose! s k B g1 g2 g3 g4 g5 g6 g7 using H
  have dis : ∀ f ∈ glu (vw L), ∀ g ∈ glu (vw L), f ≠ g → Disjoint (B f) (B g) := by
    intro f hf g hg hne
    rcases (B f).eq_empty_or_nonempty with e | e
    · rw [e]; exact disjoint_empty_left _
    rcases (B g).eq_empty_or_nonempty with e' | e'
    · rw [e']; exact disjoint_empty_right _
    obtain ⟨v, v1, v2, v3⟩ := g7 f hf e
    obtain ⟨w, w1, w2, w3⟩ := g7 g hg e'
    have f4 := (glu_mem.mp hf).1; have g4' := (glu_mem.mp hg).1
    obtain ⟨m1, m2⟩ := nb_adj h.card f4 v1 (b4 _ (cx.hU (br.sub v2)))
    obtain ⟨l1, l2⟩ := nb_adj h.card g4' w1 (b4 _ (cx.hU (br.sub w2)))
    rw [v3, w3]
    refine beh_disj cx.tr cx.hU br v2 m1 m2 w2 l1 l2 fun e => ?_
    -- the same neighbour across two faces would be the tetrahedron itself
    have : ({a, b, c, d} : Finset V5) ⊆ insert v (ft a b c d f) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := fw_all hx
      by_cases hif : i = f
      · rw [e]; refine mem_insert_of_mem ?_
        rw [← ft_erase h.card g4']; exact mem_erase.mpr ⟨fun k => hne (hif ▸ fw_inj h.card hi g4' k), hx⟩
      · refine mem_insert_of_mem ?_
        rw [← ft_erase h.card f4]; exact mem_erase.mpr ⟨fun k => hif (fw_inj h.card hi f4 k), hx⟩
    exact m1 (eq_of_subset_of_card_le this (by rw [h.card, b4 _ (cx.hU (br.sub v2))])).symm
  refine ⟨s, k, B, ⟨br.mem, fun S hS => b4 S (cx.hU (br.sub hS)), fun f hf => ⟨g3 f hf, g4 f hf⟩, dis, g2⟩, g1, ?_⟩
  -- the part is the tetrahedron and its branches
  have cov : V = insert {a, b, c, d} ((glu (vw L)).toFinset.biUnion B) := by
    ext A
    simp only [mem_insert, mem_biUnion, List.mem_toFinset]
    constructor
    · intro hA
      rcases beh_cover br A hA with e | ⟨N, m1, m2, m3, m4⟩
      · exact Or.inl e
      right
      have hN := br.sub m1
      obtain ⟨f, hf, u, u1, rfl⟩ := nb_face h.card (b4 _ (cx.hU hN)) m3
      have hb := fun k => nb_brd cx.hX h8 cx.hall h hpq R hf k u1 (by rw [hR.ball]; exact cx.hU hN)
      have hg : f ∈ glu (vw L) := by
        refine glu_mem.mpr ⟨hf, ?_⟩
        by_contra hk
        have : (vw L).f f = 0 := by
          by_contra k0; exact hb (by omega)
        interval_cases f
        · obtain ⟨w, w1, w2, w3⟩ := h0 this
          have := nb_one cx.hX h8 cx.hall h hpq (f := 0) (by omega) u1 (v := w) w1 (by rw [hR.ball]; exact cx.hU hN) (by rw [hR.ball]; exact cx.hU w2)
          rw [this] at m1; exact w3 m1
        · exact n1 this
        · exact n2 this
        · exact n3 this
      exact ⟨f, hg, by rw [g6 f hg u u1 m1]; exact m4⟩
    · rintro (rfl | ⟨f, hf, hA⟩)
      · exact br.mem
      · exact g3 f hf hA
  have cl := hR.clean (cx.cl _ hSU)
  have nw : nWt X C p0 q0 {a, b, c, d} = wN L := by
    rw [← hR.nWt]
    exact node_wt cx.hX h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR h R cl (fun e => by
      obtain ⟨v, v1, v2, _⟩ := h0 e; exact ⟨v, v1, by rw [hR.ball]; exact cx.hU v2⟩) n1 n2 n3
  have oc := opc_sum cx h hR R hSU n1 n2 n3 fun e => by obtain ⟨v, v1, v2, _⟩ := h0 e; exact ⟨v, v1, v2⟩
  rw [← List.sum_toFinset _ (glu_nodup _)]
  conv_lhs => rw [cov]
  unfold Tw
  rw [sum_insert (by simp only [mem_biUnion, List.mem_toFinset, not_exists, not_and]; exact fun f hf => g4 f hf),
    sum_biUnion (fun f hf g hg hne => dis f (by simpa using hf) g (by simpa using hg) hne), nw, oc, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun f hf => ?_
  rw [g5 f (by simpa using hf)]
  unfold Tw
  split_ifs <;> ring

omit cx in
/-- the glued faces of a form found in the list -/
lemma form_faces {sh : Shp} (hs : shpOk PO RT ER sh = true) (hv : sh.v = vw L) {i : ℕ × List (ℕ × ℕ)} (hi : i.2.map Prod.fst = cbs L) {P : Form → Prop} {s : ℕ → ℕ} {k : ℕ → ℤ}
    (hd : ∀ f ∈ glu (vw L), Der P (cbf L f) (s f) (k f)) : Fill P (sh.g.form i).faces (Sx s 0 (glu (vw L))) (((glu (vw L)).map k).sum) := by
  simp only [shpOk, Bool.and_eq_true] at hs
  have := eqL_iff hs.2
  show Fill P (List.zipWith (fun k x => (k, x.1)) sh.g.pos i.2) _ _
  rw [this, hv, glu_pos.1, List.range_eq_range']
  exact fill_list hd hi 0

/-- **the induction over all branches** -/
theorem branches : ∀ n, BrC X C p0 q0 U SP n := by
  have h8 : 8 ≤ X.card := le_trans (by omega) cx.h20
  intro n
  induction n with
  | zero => intro V a b c d u p q ω tp tq hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro V a b c d u p q ω tp tq hn hw h hR ht br hu hNU hNV hex
    have ih' : BrC X C p0 q0 U SP V.card := fun V' a b c d u p q ω tp tq hn' => ih V' a b c d u p q ω tp tq (by omega)
    obtain ⟨hp', hq', hpq⟩ := hR.ends cx.hp cx.hq cx.hpq
    have hSU : ({a, b, c, d} : Finset V5) ∈ U := br.sub br.mem
    have cl := hR.clean (cx.cl _ hSU)
    obtain ⟨L, R, ok, f0, f1, f2, f3, l0⟩ := rel_exists_entry cx.hX h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR hw h cl ht
    obtain ⟨s, k, B, bc, der, tw⟩ := node_all cx ih' hw h hR R ok br f1 f2 f3 (fun N a1 a2 a3 => by
      by_cases e : N = insert u {a, b, c}
      · exact Or.inr ⟨f0, by rw [e]; exact subset_insert _ _⟩
      · exact Or.inl (hex N a1 a2 a3 e)) fun _ => ⟨u, hu, hNU, hNV⟩
    have hb1 := hR.bad (cx.hb _ (singleton_subset_iff.mpr hSU))
    have ty := ty_ok cx.hX cx.h20 cx.hall cx.gn cx.hpq hR hw h R ok cl (cx.hb _ (singleton_subset_iff.mpr hSU))
    obtain ⟨sh, h1, h2, h3, i, h4, h5, h6⟩ := cx.cp L ok ty R.nrm f0 f1 f2 f3 l0
    have hs := cx.sp sh h1
    have VU : V ⊆ ball X p q := by rw [hR.ball]; exact br.sub.trans cx.hU
    have nf := forb_no cx.hX cx.gn hpq h8 cx.hall hp' hq' cx.pc VU (fun A hA => hR.bad (cx.hb A (hA.trans br.sub))) hw h R ok cl bc hs h2
    have D := Der.node (sh.g.form i) (Sx s 0 (glu (vw L))) _ ⟨sh.g, List.mem_map_of_mem h1, i, h4, rfl⟩ (form_faces hs h2 h6 der) nf
    refine ⟨L, evs sh.g.own sh.g.cond (Sx s 0 (glu (vw L))), (sh.g.wp : ℤ) - sh.g.wm + ((glu (vw L)).map k).sum, R, f0, by rw [← h5]; exact D, evs_ev cx.hX cx.gn hpq hw h R ok cl bc hs h2, ?_⟩
    rw [tw, h3]

/-- **a real part is a tree of forms** -/
theorem real_star (hne : U.Nonempty) (hc : Conn U) : Star (FormsOf (SP.map Shp.g)) (FormsOf (SR.map Shp.g)) (Tw X C p0 q0 U U) := by
  have h8 : 8 ≤ X.card := le_trans (by omega) cx.h20
  obtain ⟨S, hS⟩ := hne
  obtain ⟨ω, a, b, c, d, hw, rfl, h⟩ := exists_frame cx.hX h8 cx.hall cx.hpq (cx.hU hS)
  have hR : Role X C p0 q0 p0 q0 (TP X C p0 q0) (TQ X p0 q0) := Or.inl ⟨rfl, rfl, rfl, rfl⟩
  have cl := cx.cl _ hS
  obtain ⟨L, R, ok, f0, f1, f2, f3⟩ := rel_exists cx.hX h8 cx.hall cx.gn cx.hp cx.hq cx.hpq hR hw h cl
  have br : Br U U {a, b, c, d} := ⟨subset_rfl, hc, hS, fun _ _ _ A' hA' _ => hA'⟩
  obtain ⟨s, k, B, bc, der, tw⟩ := node_all cx (branches cx _) hw h hR R ok br f1 f2 f3 (fun N a1 _ _ => Or.inl a1) fun e => absurd e f0
  have ty := ty_ok cx.hX cx.h20 cx.hall cx.gn cx.hpq hR hw h R ok cl (cx.hb _ (singleton_subset_iff.mpr hS))
  obtain ⟨sh, h1, h2, h3, i, h4, _, h6⟩ := cx.cr L ok ty R.nrm f0 f1 f2 f3
  have hs := cx.sr sh h1
  have nf := forb_no cx.hX cx.gn cx.hpq h8 cx.hall cx.hp cx.hq cx.pc cx.hU cx.hb hw h R ok cl bc hs h2
  exact ⟨sh.g.form i, Sx s 0 (glu (vw L)), _, ⟨sh.g, List.mem_map_of_mem h1, i, h4, rfl⟩, form_faces hs h2 h6 der, nf, by rw [tw, h3]; rfl⟩

end
end Shapes.P707
#print axioms Shapes.P707.real_star
