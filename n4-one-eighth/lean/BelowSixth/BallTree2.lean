import BelowSixth.BallTree

/-!
# P707, step 2, part 13: the ball is connected, a tree; its corners are the ring corners
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {p q : V5}

lemma mem_sideTri {e τ : Finset V5} : τ ∈ sideTri X p q e ↔ (τ ⊆ X ∧ τ.card = 3) ∧ e ⊆ τ ∧ FanTri X p q τ := by
  classical
  unfold sideTri; rw [mem_filter, mem_powersetCard]

lemma nf_hole (hX : Config X) (h6 : 6 ≤ X.card) (hp : p ∈ X) {T : Finset V5} (hT : T ∈ tets (X.erase p)) :
    T ∈ hole X p ↔ nf (X.erase p) T p < 0 := by
  have hX' := hX.mono (erase_subset p X)
  have h5' := erase_card5 h6 hp
  have ft := mem_tets.mp hT
  obtain ⟨n1, n2, _⟩ := nf_spec hX' h5' ft
  constructor
  · intro h; by_contra hn
    exact beyond_not_facet h6 hX (mem_hole.mp h) (facet_pos hX hp ft.1 ft.2.1 n1 n2
      (lt_of_le_of_ne (not_lt.mp hn) (ne_at hX hp h6 ft.1 ft.2.1 n1 n2).symm))
  · intro h; exact mem_hole.mpr (facet_neg hX hp ft.1 ft.2.1 n1 n2 h)

/-- the facet across a triangle, recognised -/
lemma across_eq (hX : Config X) (h5 : 5 ≤ X.card) {t t' : Finset V5} (ht : IsFacet X t) {x : V5} (hx : x ∈ t)
    (ht' : IsFacet X t') (hs : t.erase x ⊆ t') (hne : t' ≠ t) : across X t x = t' := by
  obtain ⟨a1, a2, a3, _⟩ := across_spec hX h5 ht hx
  obtain ⟨u, v, _, _, _, h⟩ := facets_at_face hX h5 (ht.face hX (erase_subset x t) (by rw [card_erase_of_mem hx, ht.2.1]))
  have m1 := (h _).mp ⟨ht, erase_subset _ _⟩
  have m2 := (h _).mp ⟨a1, a2⟩
  have m3 := (h _).mp ⟨ht', hs⟩
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases m3 with m3 | m3
  · exact m2.trans m3.symm
  · exact absurd (m2.trans m1.symm) a3
  · exact absurd (m3.trans m1.symm) hne
  · exact m2.trans m3.symm
  · exact m2.trans m3.symm
  · exact absurd (m3.trans m1.symm) hne
  · exact absurd (m2.trans m1.symm) a3
  · exact m2.trans m3.symm

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
  (hk : edgeDeg X p q ≠ 3)
include hX h8 hall hp hq hpq hk

lemma FanTri.sym {τ : Finset V5} : FanTri X p q τ ↔ FanTri X q p τ := or_comm

/-- a closed part that covers one triangle of the fan at `(p,q)` covers all of them -/
lemma cov_fan {A : Finset (Finset V5)} (hA : A ⊆ ball X p q)
    (hcl : ∀ S ∈ A, ∀ S' ∈ ball X p q, (S ∩ S').card = 3 → S' ∈ A) {τ τ' : Finset V5} (h3 : τ.card = 3) (h3' : τ'.card = 3)
    (hF : q ∉ τ ∧ insert q τ ∈ hole X p) (hF' : q ∉ τ' ∧ insert q τ' ∈ hole X p) (hc : Cov A τ) : Cov A τ' := by
  classical
  have hX' := hX.mono (erase_subset p X)
  have h5' := erase_card5 (by omega) hp
  let K := (fan X p q).filter fun T => Cov A (T.erase q)
  have mt : ∀ {T}, T ∈ hole X p → T ∈ tets (X.erase p) := fun h => (tets_erase hX hp (by omega)).mpr (Or.inr h)
  have key : insert q τ' ∈ K := by
    refine vis_conn hX' h5' (s := {q}) (g := p) (A := K) ⟨insert q τ, mem_filter.mpr ⟨mem_fan.mpr ⟨hF.2, mem_insert_self _ _⟩,
      by rw [erase_insert hF.1]; exact hc⟩⟩ ?_ ?_ (mem_tets.mp (mt hF'.2)) (by simp)
      ((nf_hole hX (by omega) hp (mt hF'.2)).mp hF'.2)
    · intro T hT
      obtain ⟨h1, _⟩ := mem_filter.mp hT
      obtain ⟨h2, h4⟩ := mem_fan.mp h1
      exact ⟨mem_tets.mp (mt h2), by simpa using h4, (nf_hole hX (by omega) hp (mt h2)).mp h2⟩
    · intro T hT x hx hneg
      obtain ⟨h1, h2⟩ := mem_filter.mp hT
      obtain ⟨h4, h5⟩ := mem_fan.mp h1
      obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
      have x2 : x ≠ q := by simpa using x2
      have ft := mem_tets.mp (mt h4)
      obtain ⟨a1, a2, a3, a4⟩ := across_spec hX' h5' ft x1
      set T' := across (X.erase p) T x with hT'
      have hT'h : T' ∈ hole X p := (nf_hole hX (by omega) hp (mem_tets.mpr a1)).mpr hneg
      have qT' : q ∈ T' := a2 (mem_erase.mpr ⟨x2.symm, h5⟩)
      have pT : p ∉ T := ((mem_hole_iff hX).mp h4).2.2.2.1
      have pT' : p ∉ T' := ((mem_hole_iff hX).mp hT'h).2.2.2.1
      refine mem_filter.mpr ⟨mem_fan.mpr ⟨hT'h, qT'⟩, ?_⟩
      have e2' : ((T.erase x).erase q).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨x2.symm, h5⟩), card_erase_of_mem x1, ft.2.1]
      have sT : ∀ {R : Finset V5}, R ∈ hole X p → q ∈ R → (T.erase x).erase q ⊆ R.erase q →
          R.erase q ∈ sideTri X p q ((T.erase x).erase q) := fun {R} h h' hs =>
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans (hole_sub h), by
          rw [card_erase_of_mem h', (mem_hole.mp h).2.1]⟩, hs, Or.inl ⟨notMem_erase _ _, by rwa [insert_erase h']⟩⟩
      exact cov_side hX h8 hall hp hq hpq hk hA hcl e2' (fun h => pT (mem_erase.mp (mem_erase.mp h).2).2) (notMem_erase _ _)
        (((erase_subset _ _).trans (erase_subset _ _)).trans (hole_sub h4))
        (sT h4 h5 (erase_subset_erase _ (erase_subset _ _))) (sT hT'h qT' (erase_subset_erase _ a2)) h2
  have := (mem_filter.mp key).2
  rwa [erase_insert hF'.1] at this

/-- some surface tetrahedron at the edge gives a fan triangle of each fan on the same side -/
lemma link_side : ∃ e : Finset V5, e.card = 2 ∧ p ∉ e ∧ q ∉ e ∧ e ⊆ X ∧ (∃ τ ∈ sideTri X p q e, q ∉ τ ∧ insert q τ ∈ hole X p) ∧
    ∃ τ ∈ sideTri X p q e, p ∉ τ ∧ insert p τ ∈ hole X q := by
  classical
  obtain ⟨T, hT, h1, _⟩ := hall p hp q hq hpq
  have pT : p ∈ T := h1 (by simp)
  have qT : q ∈ T := h1 (by simp)
  set e := (T.erase p).erase q with he
  have qT' : q ∈ T.erase p := mem_erase.mpr ⟨hpq.symm, qT⟩
  have c2 : e.card = 2 := by rw [he, card_erase_of_mem qT', card_erase_of_mem pT, hT.2.1]
  have pe : p ∉ e := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have qe : q ∉ e := notMem_erase _ _
  have eX : e ⊆ X := ((erase_subset _ _).trans (erase_subset _ _)).trans hT.1
  have eT : insert p (insert q e) = T := by rw [he, insert_erase qT', insert_erase pT]
  have one : ∀ r s : V5, r ∈ X → s ∈ X → r ≠ s → r ∉ e → s ∉ e → insert r (insert s e) = T → edgeDeg X r s ≠ 3 →
      ∃ τ : Finset V5, τ.card = 3 ∧ τ ⊆ X ∧ e ⊆ τ ∧ s ∉ τ ∧ insert s τ ∈ hole X r := by
    intro r s hr hs hrs re se eT hk'
    have cs := caps_spec hX hr (by omega) (τ := insert s e)
      (insert_subset (mem_erase.mpr ⟨hrs.symm, hs⟩) (subset_erase.mpr ⟨eX, re⟩)) (by rw [card_insert_of_notMem se, c2])
    rw [eT, ite_eq_left (mem_tets.mpr hT)] at cs
    obtain ⟨a, a1, a2, a3⟩ := cs
    have m : a ∈ caps X r (insert s e) := by rw [a3]; exact mem_singleton_self a
    have h4 := (mem_sdiff.mp (mem_filter.mp m).1).2
    rw [mem_insert, not_or] at h4
    have c3 : (insert a e).card = 3 := by rw [card_insert_of_notMem h4.2, c2]
    have := (side_caps hX h8 hall hr hs hrs hk' c2 re se c3 (subset_insert _ _)).mpr ⟨a, m, rfl⟩
    exact ⟨_, c3, insert_subset a1 eX, subset_insert _ _, this⟩
  obtain ⟨τ, t1, t2, t3, t4⟩ := one p q hp hq hpq pe qe eT hk
  obtain ⟨σ, s1, s2, s3, s4⟩ := one q p hq hp hpq.symm qe pe (by rw [insert_comm, eT]) (by rwa [← edgeDeg_comm hX h8 hp hq hpq])
  exact ⟨e, c2, pe, qe, eX, ⟨τ, mem_sideTri.mpr ⟨⟨t2, t1⟩, t3, Or.inl t4⟩, t4⟩,
    σ, mem_sideTri.mpr ⟨⟨s2, s1⟩, s3, Or.inr s4⟩, s4⟩

/-- **A closed part covers all fan triangles or none.** -/
lemma cov_all {A : Finset (Finset V5)} (hA : A ⊆ ball X p q)
    (hcl : ∀ S ∈ A, ∀ S' ∈ ball X p q, (S ∩ S').card = 3 → S' ∈ A) {τ τ' : Finset V5} (h3 : τ.card = 3) (h3' : τ'.card = 3)
    (hF : FanTri X p q τ) (hF' : FanTri X p q τ') (hc : Cov A τ) : Cov A τ' := by
  have hk' : edgeDeg X q p ≠ 3 := by rwa [← edgeDeg_comm hX h8 hp hq hpq]
  have hA' : A ⊆ ball X q p := by rwa [ball_comm]
  have hcl' : ∀ S ∈ A, ∀ S' ∈ ball X q p, (S ∩ S').card = 3 → S' ∈ A := by rwa [ball_comm]
  obtain ⟨e, e1, e2, e3, e4, ⟨σ, s1, s2⟩, ρ, r1, r2⟩ := link_side hX h8 hall hp hq hpq hk
  have sc : σ.card = 3 := (mem_sideTri.mp s1).1.2
  have rc : ρ.card = 3 := (mem_sideTri.mp r1).1.2
  rcases hF with hF | hF <;> rcases hF' with hF' | hF'
  · exact cov_fan hX h8 hall hp hq hpq hk hA hcl h3 h3' hF hF' hc
  · have a := cov_fan hX h8 hall hp hq hpq hk hA hcl h3 sc hF s2 hc
    have b := cov_side hX h8 hall hp hq hpq hk hA hcl e1 e2 e3 e4 s1 r1 a
    exact cov_fan hX h8 hall hq hp hpq.symm hk' hA' hcl' rc h3' r2 hF' b
  · have a := cov_fan hX h8 hall hq hp hpq.symm hk' hA' hcl' h3 rc hF r2 hc
    have b := cov_side hX h8 hall hp hq hpq hk hA hcl e1 e2 e3 e4 r1 s1 a
    exact cov_fan hX h8 hall hp hq hpq hk hA hcl sc h3' s2 hF' b
  · exact cov_fan hX h8 hall hq hp hpq.symm hk' hA' hcl' h3 h3' hF hF' hc

lemma ball_facet {S : Finset V5} (hS : S ∈ ball X p q) : S ∈ tets ((X.erase p).erase q) :=
  (tets_erase (hX.mono (erase_subset _ _)) (mem_erase.mpr ⟨hpq.symm, hq⟩) (by rw [card_erase_of_mem hp]; omega)).mpr
    (Or.inr ((hole_erase hX hp hpq).mpr (Or.inr hS)))

/-- **The ball between the two fans is connected.** -/
theorem ball_conn : Conn (ball X p q) := by
  classical
  intro A hA hne hcl
  by_contra hAB
  -- the complement is closed, too
  set V := ball X p q \ A with hV
  have hVne : V.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    exact hAB (subset_antisymm hA (sdiff_eq_empty_iff_subset.mp h))
  have hVcl : ∀ S ∈ V, ∀ S' ∈ ball X p q, (S ∩ S').card = 3 → S' ∈ V := by
    intro S hS S' hS' h
    obtain ⟨s1, s2⟩ := mem_sdiff.mp hS
    refine mem_sdiff.mpr ⟨hS', fun h' => s2 (hcl S' h' S s1 (by rwa [inter_comm]))⟩
  -- one of the two covers no fan triangle
  obtain ⟨e, _, _, _, _, ⟨σ, s1, s2⟩, _⟩ := link_side hX h8 hall hp hq hpq hk
  have sc : σ.card = 3 := (mem_sideTri.mp s1).1.2
  have sF : FanTri X p q σ := Or.inl s2
  obtain ⟨B, hB, hBne, hBcl, hBn⟩ : ∃ B ⊆ ball X p q, B.Nonempty ∧ (∀ S ∈ B, ∀ S' ∈ ball X p q, (S ∩ S').card = 3 → S' ∈ B) ∧
      ¬ Cov B σ := by
    by_cases h : Cov A σ
    · refine ⟨V, sdiff_subset, hVne, hVcl, fun h' => ?_⟩
      obtain ⟨a, _, a2⟩ := h
      obtain ⟨b, _, b2⟩ := h'
      have := fan_one hX h8 hall hp hq hpq hk sc sF (hA a2) (sdiff_subset b2) (subset_insert _ _) (subset_insert _ _)
      exact (mem_sdiff.mp b2).2 (this ▸ a2)
    · exact ⟨A, hA, hne, hcl, h⟩
  -- so all its triangles are glued: it is closed in the surface of `X - p - q`
  set Y := (X.erase p).erase q with hY
  have hq' := mem_erase.mpr ⟨hpq.symm, hq⟩
  have hX' := hX.mono (erase_subset p X)
  have hXY : Config Y := hX'.mono (erase_subset q _)
  have hY5 : 5 ≤ Y.card := by rw [hY, card_erase_of_mem hq', card_erase_of_mem hp]; omega
  have all : tets Y ⊆ B := by
    intro t ht
    refine star_conn hXY hY5 (s := ∅) hBne (fun S hS => ⟨mem_tets.mp (ball_facet hX h8 hall hp hq hpq hk (hB hS)), empty_subset _⟩) ?_
      (mem_tets.mp ht) (empty_subset _)
    intro S hS x hx
    have x1 := (mem_sdiff.mp hx).1
    have c4 := ball4 hX h8 hall hp hq hpq hk (hB hS)
    have c3 : (S.erase x).card = 3 := by rw [card_erase_of_mem x1, c4.1]
    rcases fan_or_glued hX h8 hall hp hq hpq hk (hB hS) x1 with ⟨hF, _⟩ | ⟨_, S', h1, h2, h3⟩
    · exact absurd (cov_all hX h8 hall hp hq hpq hk hB hBcl c3 sc hF sF ⟨x, notMem_erase _ _, by rwa [insert_erase x1]⟩) hBn
    · rw [across_eq hXY hY5 (mem_tets.mp (ball_facet hX h8 hall hp hq hpq hk (hB hS))) x1
        (mem_tets.mp (ball_facet hX h8 hall hp hq hpq hk h1)) h3 h2]
      exact hBcl S hS S' h1 (adj_of c3 c4.1 (ball4 hX h8 hall hp hq hpq hk h1).1 (erase_subset _ _) h3 h2.symm).1
  -- too many tetrahedra
  have c1 := card_le_card (all.trans hB)
  have c2 := card_ball hX h8 hp hq hpq hall
  have c3 : edgeDeg X p q ≤ ((tets X).filter fun T => q ∈ T).card := by
    rw [edgeDeg_eq hX h8 hp hq hpq]
    exact card_le_card fun T hT => mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.2⟩
  have c4 := card_star hall hX (by omega) hq
  have c5 := card_tets ((hall.erase hX (by omega) hp).erase hX' (by rw [card_erase_of_mem hp]; omega) hq') hXY hY5
  have c6 : (Y.card : ℤ) = X.card - 2 := by
    rw [hY, card_erase_of_mem hq', card_erase_of_mem hp]; omega
  change 2 * ((tets Y).card : ℤ) = (Y.card : ℤ) ^ 2 - 3 * Y.card at c5
  rw [c6] at c5
  have c7 : ((tets Y).card : ℤ) ≤ 2 * X.card - 9 := by omega
  have c8 : (8 : ℤ) ≤ X.card := by exact_mod_cast h8
  nlinarith

/-! ## Sums over the border -/

open Classical in
/-- sum over the triangles of the ball that belong to one fan = sum over this fan -/
lemma sum_border (f : Finset V5 → ℤ) :
    ∑ S ∈ ball X p q, ∑ a ∈ S, (if insert q (S.erase a) ∈ fan X p q then f (insert q (S.erase a)) else 0)
      = ∑ T ∈ fan X p q, f T := by
  have e : ∀ S ∈ ball X p q, ∑ a ∈ S, (if insert q (S.erase a) ∈ fan X p q then f (insert q (S.erase a)) else 0)
      = ∑ a ∈ S.filter (fun a => insert q (S.erase a) ∈ fan X p q), f (insert q (S.erase a)) := fun S _ => (sum_filter _ _).symm
  rw [sum_congr rfl e, sum_sigma']
  have fb : ∀ x : (Σ _ : Finset V5, V5), x ∈ (ball X p q).sigma (fun S => S.filter fun a => insert q (S.erase a) ∈ fan X p q) ↔
      x.1 ∈ ball X p q ∧ x.2 ∈ x.1 ∧ insert q (x.1.erase x.2) ∈ fan X p q := fun x => by rw [mem_sigma, mem_filter]
  refine sum_bij (fun x _ => insert q (x.1.erase x.2)) (fun x hx => ((fb x).mp hx).2.2) ?_ ?_ (fun _ _ => rfl)
  · intro x hx y hy exy
    obtain ⟨x1, x2, x3⟩ := (fb x).mp hx
    obtain ⟨y1, y2, y3⟩ := (fb y).mp hy
    have bx := ball4 hX h8 hall hp hq hpq hk x1
    have bY := ball4 hX h8 hall hp hq hpq hk y1
    have qx : q ∉ x.1.erase x.2 := fun h => bx.2.2.2 (mem_erase.mp h).2
    have qy : q ∉ y.1.erase y.2 := fun h => bY.2.2.2 (mem_erase.mp h).2
    have exy' : x.1.erase x.2 = y.1.erase y.2 := by
      rw [← erase_insert qx, ← erase_insert qy]; exact congrArg (fun S => S.erase q) exy
    have c3 : (x.1.erase x.2).card = 3 := by rw [card_erase_of_mem x2, bx.1]
    have hF : FanTri X p q (x.1.erase x.2) := Or.inl ⟨qx, (mem_fan.mp x3).1⟩
    have e1 := fan_one hX h8 hall hp hq hpq hk c3 hF x1 y1 (erase_subset _ _) (exy' ▸ erase_subset _ _)
    have e2 : x.2 = y.2 := by
      by_contra hne
      have : x.2 ∈ y.1.erase y.2 := mem_erase.mpr ⟨hne, e1 ▸ x2⟩
      rw [← exy'] at this; exact (mem_erase.mp this).1 rfl
    exact Sigma.ext e1 (heq_of_eq e2)
  · intro T hT
    obtain ⟨t1, t2⟩ := mem_fan.mp hT
    have c3 : (T.erase q).card = 3 := by rw [card_erase_of_mem t2, (mem_hole.mp t1).2.1]
    obtain ⟨a, a1, a2⟩ := fan_cover hX h8 hp hq hpq hall hk c3 (notMem_erase _ _) (by rwa [insert_erase t2])
    refine ⟨⟨insert a (T.erase q), a⟩, (fb _).mpr ⟨a2, mem_insert_self _ _, ?_⟩, ?_⟩
    · change insert q ((insert a (T.erase q)).erase a) ∈ _; rw [erase_insert a1, insert_erase t2]; exact hT
    · change insert q ((insert a (T.erase q)).erase a) = _; rw [erase_insert a1, insert_erase t2]

open Classical in
/-- glued triangles of one tetrahedron = its neighbours -/
lemma glued_card {S : Finset V5} (hS : S ∈ ball X p q) :
    (S.filter fun a => ¬ FanTri X p q (S.erase a)).card = ((ball X p q).filter fun S' => Adj S S').card := by
  have c4 := ball4 hX h8 hall hp hq hpq hk hS
  have gl : ∀ a ∈ S.filter (fun a => ¬ FanTri X p q (S.erase a)), ∃ S' ∈ ball X p q, S' ≠ S ∧ S.erase a ⊆ S' := by
    intro a ha
    obtain ⟨a1, a2⟩ := mem_filter.mp ha
    rcases fan_or_glued hX h8 hall hp hq hpq hk hS a1 with ⟨h, _⟩ | ⟨_, h⟩
    exacts [absurd h a2, h]
  choose! f f1 f2 f3 using gl
  have fI : ∀ a ∈ S.filter (fun a => ¬ FanTri X p q (S.erase a)), Adj S (f a) ∧ S ∩ f a = S.erase a := fun a ha =>
    adj_of (by rw [card_erase_of_mem (mem_filter.mp ha).1, c4.1]) c4.1 (ball4 hX h8 hall hp hq hpq hk (f1 a ha)).1
      (erase_subset _ _) (f3 a ha) (f2 a ha).symm
  refine card_bij (fun a _ => f a) (fun a ha => mem_filter.mpr ⟨f1 a ha, (fI a ha).1⟩) ?_ ?_
  · intro a ha b hb e
    by_contra hne
    have : a ∈ S.erase b := mem_erase.mpr ⟨hne, (mem_filter.mp ha).1⟩
    rw [← (fI b hb).2, ← e, (fI a ha).2] at this
    exact (mem_erase.mp this).1 rfl
  · intro S' hS'
    obtain ⟨s1, s2⟩ := mem_filter.mp hS'
    have c4' := ball4 hX h8 hall hp hq hpq hk s1
    obtain ⟨a, a1, a2, a3⟩ := ex_cap s2 c4.1 inter_subset_left
    have er : S.erase a = S ∩ S' := by
      nth_rewrite 1 [← a3]; rw [erase_insert a1]
    have ne : S' ≠ S := by rintro rfl; unfold Adj at s2; rw [inter_self, c4.1] at s2; omega
    have ha : a ∈ S.filter fun a => ¬ FanTri X p q (S.erase a) := by
      refine mem_filter.mpr ⟨a2, fun hF => ne ?_⟩
      exact fan_one hX h8 hall hp hq hpq hk (by rw [er]; exact s2) hF s1 hS (er ▸ inter_subset_right) (erase_subset _ _)
    refine ⟨a, ha, ?_⟩
    rcases ball_two hX h8 hall hp hq hpq hk (by rw [er]; exact s2) hS (f1 a ha) s1 (erase_subset _ _) (f3 a ha)
      (er ▸ inter_subset_right) with e | e | e
    · exact absurd e.symm (f2 a ha)
    · exact absurd e.symm ne
    · exact e

/-- a triangle is not in both fans -/
lemma not_both {S : Finset V5} (hS : S ∈ ball X p q) {a : V5} (ha : a ∈ S) :
    ¬ (insert q (S.erase a) ∈ fan X p q ∧ insert p (S.erase a) ∈ fan X q p) := by
  rintro ⟨h1, h2⟩
  have c4 := ball4 hX h8 hall hp hq hpq hk hS
  exact no_shared_tri hX h8 hp hq hpq hall hk (τ := S.erase a) (by rw [card_erase_of_mem ha, c4.1])
    (fun h => c4.2.2.1 (mem_erase.mp h).2) (fun h => c4.2.2.2 (mem_erase.mp h).2) (mem_fan.mp h1).1 (mem_fan.mp h2).1

lemma fanTri_iff {S : Finset V5} (hS : S ∈ ball X p q) {a : V5} : FanTri X p q (S.erase a) ↔
    insert q (S.erase a) ∈ fan X p q ∨ insert p (S.erase a) ∈ fan X q p := by
  have c4 := ball4 hX h8 hall hp hq hpq hk hS
  have pn : p ∉ S.erase a := fun h => c4.2.2.1 (mem_erase.mp h).2
  have qn : q ∉ S.erase a := fun h => c4.2.2.2 (mem_erase.mp h).2
  unfold FanTri; rw [mem_fan, mem_fan]
  simp [pn, qn]

open Classical in
/-- number of gluings: `e2 = 2 (k - 4)` -/
lemma ball_e2 : e2 (ball X p q) + 2 = 2 * (ball X p q).card := by
  have hk' : edgeDeg X q p ≠ 3 := by rwa [← edgeDeg_comm hX h8 hp hq hpq]
  have e : (e2 (ball X p q) : ℤ) = ∑ S ∈ ball X p q, (((S.filter fun a => ¬ FanTri X p q (S.erase a)).card : ℕ) : ℤ) := by
    rw [sum_congr rfl fun S hS => by rw [glued_card hX h8 hall hp hq hpq hk hS]]
    unfold e2
    rw [card_filter, sum_product]
    push_cast
    exact sum_congr rfl fun S _ => by rw [card_filter]; push_cast; rfl
  have s1 := sum_border hX h8 hall hp hq hpq hk (fun _ => 1)
  have s2 := sum_border hX h8 hall hq hp hpq.symm hk' (fun _ => 1)
  rw [ball_comm (p := q) (q := p)] at s2
  have each : ∀ S ∈ ball X p q, (((S.filter fun a => ¬ FanTri X p q (S.erase a)).card : ℕ) : ℤ)
      = 4 - (∑ a ∈ S, if insert q (S.erase a) ∈ fan X p q then (1 : ℤ) else 0)
          - ∑ a ∈ S, if insert p (S.erase a) ∈ fan X q p then (1 : ℤ) else 0 := by
    intro S hS
    have c4 := (ball4 hX h8 hall hp hq hpq hk hS).1
    have : (4 : ℤ) = ∑ a ∈ S, 1 := by rw [sum_const, c4]; rfl
    rw [this, ← sum_sub_distrib, ← sum_sub_distrib, card_filter]; push_cast
    refine sum_congr rfl fun a ha => ?_
    have nb := not_both hX h8 hall hp hq hpq hk hS ha
    rw [if_congr (not_congr (fanTri_iff hX h8 hall hp hq hpq hk hS)) rfl rfl]
    by_cases x : insert q (S.erase a) ∈ fan X p q <;> by_cases y : insert p (S.erase a) ∈ fan X q p
    · exact absurd ⟨x, y⟩ nb
    all_goals simp [x, y]
  rw [sum_congr rfl each, sum_sub_distrib, sum_sub_distrib, s1, s2, sum_const, sum_const, sum_const] at e
  simp only [nsmul_eq_mul, mul_one] at e
  have c1 := card_fan hX h8 hp hq hpq hall
  have c2 := card_fan hX h8 hq hp hpq.symm hall
  rw [← edgeDeg_comm hX h8 hp hq hpq] at c2
  have c3 := card_ball hX h8 hp hq hpq hall
  omega

/-- **The ball between the two fans is a tree.** -/
theorem ball_tree : Tree (ball X p q) :=
  ⟨fun S hS => (ball4 hX h8 hall hp hq hpq hk hS).1, ball_conn hX h8 hall hp hq hpq hk, ball_e2 hX h8 hall hp hq hpq hk,
    fun _ h3 _ h _ h' _ h'' t t' t'' => ball_two hX h8 hall hp hq hpq hk h3 h h' h'' t t' t''⟩

/-! ## The ring -/

omit h8 hall hq hpq hk in
open Classical in
/-- the RING of the edge `pq` -/
noncomputable def ring' (X : Finset V5) (p q : V5) : Finset V5 := X.filter fun c => c ≠ p ∧ c ≠ q ∧ ∃ T ∈ tets X, p ∈ T ∧ q ∈ T ∧ c ∈ T

open Classical in
lemma card_ring : (ring' X p q).card = edgeDeg X p q := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := ring' X p q)
    (t := (tets X).filter fun T => p ∈ T ∧ q ∈ T) (fun c T => c ∈ T)
  have a : ∀ c ∈ ring' X p q, (bipartiteAbove (fun c T => c ∈ T) ((tets X).filter fun T => p ∈ T ∧ q ∈ T) c).card = 2 := by
    intro c hc
    obtain ⟨c0, c1, c2, T, hT, h1, h2, h3⟩ := mem_filter.mp hc
    have s3 : ({p, q, c} : Finset V5).card = 3 := by
      rw [card_insert_of_notMem (by simp [hpq, c1.symm]), card_pair c2.symm]
    have sT : ({p, q, c} : Finset V5) ⊆ T := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    obtain ⟨u, v, huv, hu, hv, hf⟩ := facets_at_face hX (by omega) ((mem_tets.mp hT).face hX sT s3)
    have : bipartiteAbove (fun c T => c ∈ T) ((tets X).filter fun T => p ∈ T ∧ q ∈ T) c
        = {insert u {p, q, c}, insert v {p, q, c}} := by
      ext t
      rw [bipartiteAbove, mem_filter, mem_filter, mem_tets, mem_insert, mem_singleton, ← hf t]
      constructor
      · rintro ⟨⟨a1, a2, a3⟩, a4⟩
        exact ⟨a1, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption⟩
      · rintro ⟨a1, a2⟩; exact ⟨⟨a1, a2 (by simp), a2 (by simp)⟩, a2 (by simp)⟩
    rw [this, card_pair]
    intro e
    have : u ∈ insert v ({p, q, c} : Finset V5) := e ▸ mem_insert_self _ _
    exact (mem_insert.mp this).elim huv (mem_sdiff.mp hu).2
  have b : ∀ T ∈ (tets X).filter (fun T => p ∈ T ∧ q ∈ T), (bipartiteBelow (fun c T => c ∈ T) (ring' X p q) T).card = 2 := by
    intro T hT
    obtain ⟨t1, t2, t3⟩ := mem_filter.mp hT
    have : bipartiteBelow (fun c T => c ∈ T) (ring' X p q) T = (T.erase p).erase q := by
      ext c
      rw [bipartiteBelow, mem_filter, mem_erase, mem_erase]
      constructor
      · rintro ⟨a1, a2⟩; obtain ⟨_, a3, a4, _⟩ := mem_filter.mp a1; exact ⟨a4, a3, a2⟩
      · rintro ⟨a1, a2, a3⟩; exact ⟨mem_filter.mpr ⟨(mem_tets.mp t1).1 a3, a2, a1, T, t1, t2, t3, a3⟩, a3⟩
    rw [this, card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, t3⟩), card_erase_of_mem t2, (mem_tets.mp t1).2.1]
  rw [sum_congr rfl a, sum_congr rfl b, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    ← edgeDeg_eq hX h8 hp hq hpq] at h
  omega

/-- ring corners are corners of the ball -/
lemma ring_sub : ring' X p q ⊆ (ball X p q).biUnion id := by
  classical
  intro c hc
  obtain ⟨c0, c1, c2, T, hT, h1, h2, h3⟩ := mem_filter.mp hc
  have ft := mem_tets.mp hT
  -- the fan triangle at `p` on the side of `T`
  have q1 : q ∈ T.erase p := mem_erase.mpr ⟨hpq.symm, h2⟩
  have t3 : (T.erase p).card = 3 := by rw [card_erase_of_mem h1, ft.2.1]
  have cs := caps_spec hX hp (by omega) (erase_subset_erase p ft.1) t3
  rw [insert_erase h1, ite_eq_left hT] at cs
  obtain ⟨a, _, a2, a3⟩ := cs
  have m : a ∈ caps X p (T.erase p) := by rw [a3]; exact mem_singleton_self a
  have hh := (mem_filter.mp m).2
  have qh : q ∈ insert a (T.erase p) := mem_insert_of_mem q1
  have c3 : ((insert a (T.erase p)).erase q).card = 3 := by rw [card_erase_of_mem qh, (mem_hole.mp hh).2.1]
  obtain ⟨b, _, b2⟩ := fan_cover hX h8 hp hq hpq hall hk c3 (notMem_erase _ _) (by rwa [insert_erase qh])
  exact mem_biUnion.mpr ⟨_, b2, mem_insert_of_mem (mem_erase.mpr ⟨c2, mem_insert_of_mem (mem_erase.mpr ⟨c1, h3⟩)⟩)⟩

open Classical in
/-- **Corners of the ball**: only ring corners, and the tetrahedra at each of them are connected. -/
theorem ball_corners : (ball X p q).biUnion id = ring' X p q ∧
    ∀ c ∈ (ball X p q).biUnion id, Conn ((ball X p q).filter fun S => c ∈ S) := by
  have tr := ball_tree hX h8 hall hp hq hpq hk
  set B := ball X p q with hB
  set R := B.biUnion id with hR
  have ne : ∀ c ∈ R, (B.filter fun S => c ∈ S).Nonempty := fun c hc => by
    obtain ⟨S, h1, h2⟩ := mem_biUnion.mp hc; exact ⟨S, mem_filter.mpr ⟨h1, h2⟩⟩
  have le : ∀ c ∈ R, e2 (B.filter fun S => c ∈ S) + 2 ≤ 2 * (B.filter fun S => c ∈ S).card := fun c hc =>
    tr.sub (filter_subset _ _) (ne c hc)
  -- both sides added over all corners
  have s1 : ∑ c ∈ R, (B.filter fun S => c ∈ S).card = 4 * B.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R) (t := B) (fun c S => c ∈ S)
    have b : ∀ S ∈ B, (bipartiteBelow (fun c S => c ∈ S) R S).card = 4 := fun S hS => by
      rw [← tr.c4 S hS]; congr 1; ext c; rw [bipartiteBelow, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨S, hS, h⟩, h⟩⟩
    rw [sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h; exact h
  have s2 : ∑ c ∈ R, e2 (B.filter fun S => c ∈ S) = 3 * e2 B := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R) (t := (B ×ˢ B).filter fun x => Adj x.1 x.2)
      (fun c x => c ∈ x.1 ∧ c ∈ x.2)
    have a : ∀ c ∈ R, (bipartiteAbove (fun c (x : Finset V5 × Finset V5) => c ∈ x.1 ∧ c ∈ x.2)
        ((B ×ˢ B).filter fun x => Adj x.1 x.2) c).card = e2 (B.filter fun S => c ∈ S) := fun c _ => by
      unfold e2; congr 1; ext x; simp only [bipartiteAbove, mem_filter, mem_product]; tauto
    have b : ∀ x ∈ (B ×ˢ B).filter (fun x => Adj x.1 x.2),
        (bipartiteBelow (fun c (x : Finset V5 × Finset V5) => c ∈ x.1 ∧ c ∈ x.2) R x).card = 3 := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      rw [← show (x.1 ∩ x.2).card = 3 from h2]; congr 1; ext c; rw [bipartiteBelow, mem_filter, mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨x.1, (mem_product.mp h1).1, h.1⟩, h⟩⟩
    rw [sum_congr rfl a, sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h; exact h
  have sL := sum_le_sum le
  have e := tr.e
  have k1 := card_ball hX h8 hp hq hpq hall
  have k2 := card_ring hX h8 hall hp hq hpq hk
  have k3 := card_le_card (ring_sub hX h8 hall hp hq hpq hk)
  rw [← hB] at k1 k3
  have sL' := sL
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, s1, s2] at sL
  refine ⟨(eq_of_subset_of_card_le (ring_sub hX h8 hall hp hq hpq hk) ?_).symm, fun c hc => ?_⟩
  · change R.card ≤ _; omega
  · refine tr.conn_of (filter_subset _ _) ?_
    by_contra hne
    have := sum_lt_sum le ⟨c, hc, lt_of_le_of_ne (le c hc) hne⟩
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, s1, s2] at this
    have k3 : (ring' X p q).card ≤ R.card := k3
    omega

end

end Shapes.P707
