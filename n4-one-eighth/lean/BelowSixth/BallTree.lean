import BelowSixth.Fans
import BelowSixth.TreeCount

/-!
# P707, step 2, part 12: the ball between the fans is a tree of `k - 3` tetrahedra
Border = the two fans; its corners are the ring corners; the tetrahedra at one corner are connected.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {p q : V5}

/-- fan triangle of one of the two fans -/
def FanTri (X : Finset V5) (p q : V5) (τ : Finset V5) : Prop :=
  (q ∉ τ ∧ insert q τ ∈ hole X p) ∨ (p ∉ τ ∧ insert p τ ∈ hole X q)

/-- the triangle `τ` lies on a tetrahedron of `A` -/
def Cov (A : Finset (Finset V5)) (τ : Finset V5) : Prop := ∃ a ∉ τ, insert a τ ∈ A

lemma adj_of {τ S S' : Finset V5} (h3 : τ.card = 3) (c : S.card = 4) (c' : S'.card = 4) (h : τ ⊆ S) (h' : τ ⊆ S') (hne : S ≠ S') :
    Adj S S' ∧ S ∩ S' = τ := by
  have h1 : τ ⊆ S ∩ S' := subset_inter h h'
  have h2 : (S ∩ S').card ≤ 3 := by
    by_contra! hh
    have e := eq_of_subset_of_card_le (inter_subset_left (s₁ := S) (s₂ := S')) (by omega)
    have e' := eq_of_subset_of_card_le (inter_subset_right (s₁ := S) (s₂ := S')) (by omega)
    exact hne (e.symm.trans e')
  have := card_le_card h1
  exact ⟨by unfold Adj; omega, (eq_of_subset_of_card_le h1 (by omega)).symm⟩

lemma ex_cap {τ S : Finset V5} (h3 : τ.card = 3) (c : S.card = 4) (h : τ ⊆ S) : ∃ a ∉ τ, a ∈ S ∧ insert a τ = S := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (S \ τ).card by rw [card_sdiff_of_subset h]; omega)
  obtain ⟨a1, a2⟩ := mem_sdiff.mp ha
  exact ⟨a, a2, a1, eq_of_subset_of_card_le (insert_subset a1 h) (by rw [card_insert_of_notMem a2]; omega)⟩

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
  (hk : edgeDeg X p q ≠ 3)
include hX h8 hall hp hq hpq hk

lemma ball4 {S : Finset V5} (hS : S ∈ ball X p q) : S.card = 4 ∧ S ⊆ X ∧ p ∉ S ∧ q ∉ S := by
  obtain ⟨h1, h2, _, h3, _, h4, _⟩ := (mem_ball_iff hX).mp hS
  exact ⟨h2, h1, h3, h4⟩

lemma ball_two {τ : Finset V5} (h3 : τ.card = 3) {S S' S'' : Finset V5} (h : S ∈ ball X p q) (h' : S' ∈ ball X p q)
    (h'' : S'' ∈ ball X p q) (t : τ ⊆ S) (t' : τ ⊆ S') (t'' : τ ⊆ S'') : S = S' ∨ S = S'' ∨ S' = S'' := by
  obtain ⟨a, a1, _, rfl⟩ := ex_cap h3 (ball4 hX h8 hall hp hq hpq hk h).1 t
  obtain ⟨a', a1', _, rfl⟩ := ex_cap h3 (ball4 hX h8 hall hp hq hpq hk h').1 t'
  obtain ⟨a'', a1'', _, rfl⟩ := ex_cap h3 (ball4 hX h8 hall hp hq hpq hk h'').1 t''
  rcases face_cases hX h8 hpq h3 a1 h with ⟨⟨b, _, _, _, u⟩, _⟩ | ⟨_, _, u⟩ | ⟨_, _, u⟩
  · rcases u a' a1' h' with e | e
    · exact Or.inl (by rw [e])
    · rcases u a'' a1'' h'' with e' | e'
      · exact Or.inr (Or.inl (by rw [e']))
      · exact Or.inr (Or.inr (by rw [e, e']))
  · exact Or.inl (by rw [u a' a1' h'])
  · exact Or.inl (by rw [u a' a1' h'])

/-- a fan triangle lies on exactly one tetrahedron of the ball -/
lemma fan_one {τ : Finset V5} (h3 : τ.card = 3) (hF : FanTri X p q τ) {S S' : Finset V5} (h : S ∈ ball X p q)
    (h' : S' ∈ ball X p q) (t : τ ⊆ S) (t' : τ ⊆ S') : S = S' := by
  obtain ⟨a, a1, _, rfl⟩ := ex_cap h3 (ball4 hX h8 hall hp hq hpq hk h).1 t
  obtain ⟨a', a1', _, rfl⟩ := ex_cap h3 (ball4 hX h8 hall hp hq hpq hk h').1 t'
  rcases face_cases hX h8 hpq h3 a1 h with ⟨_, n1, n2⟩ | ⟨_, _, u⟩ | ⟨_, _, u⟩
  · rcases hF with ⟨_, h⟩ | ⟨_, h⟩
    exacts [absurd h n1, absurd h n2]
  · rw [u a' a1' h']
  · rw [u a' a1' h']

lemma fan_cov {τ : Finset V5} (h3 : τ.card = 3) (hF : FanTri X p q τ) : Cov (ball X p q) τ := by
  rcases hF with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact fan_cover hX h8 hp hq hpq hall hk h3 h1 h2
  · rw [ball_comm]
    exact fan_cover hX h8 hq hp hpq.symm hall (by rwa [← edgeDeg_comm hX h8 hp hq hpq]) h3 h1 h2

/-- a triangle of a tetrahedron of the ball is a fan triangle or is glued -/
lemma fan_or_glued {S : Finset V5} (hS : S ∈ ball X p q) {a : V5} (ha : a ∈ S) :
    (FanTri X p q (S.erase a) ∧ ∀ S' ∈ ball X p q, S.erase a ⊆ S' → S' = S) ∨
      (¬ FanTri X p q (S.erase a) ∧ ∃ S' ∈ ball X p q, S' ≠ S ∧ S.erase a ⊆ S') := by
  obtain ⟨c4, sX, pS, qS⟩ := ball4 hX h8 hall hp hq hpq hk hS
  have h3 : (S.erase a).card = 3 := by rw [card_erase_of_mem ha, c4]
  have hS' : insert a (S.erase a) ∈ ball X p q := by rwa [insert_erase ha]
  have pn : p ∉ S.erase a := fun h => pS (mem_erase.mp h).2
  have qn : q ∉ S.erase a := fun h => qS (mem_erase.mp h).2
  rcases face_cases hX h8 hpq h3 (notMem_erase a S) hS' with ⟨⟨b, b1, b2, b3, _⟩, n1, n2⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · refine Or.inr ⟨fun hF => ?_, _, b3, fun e => ?_, subset_insert _ _⟩
    · rcases hF with ⟨_, h⟩ | ⟨_, h⟩
      exacts [n1 h, n2 h]
    · have : b ∈ S := e ▸ mem_insert_self _ _
      exact b1 (mem_erase.mpr ⟨b2, this⟩)
  · have hF : FanTri X p q (S.erase a) := Or.inl ⟨qn, h⟩
    exact Or.inl ⟨hF, fun S' h1 h2 => fan_one hX h8 hall hp hq hpq hk h3 hF h1 hS h2 (erase_subset _ _)⟩
  · have hF : FanTri X p q (S.erase a) := Or.inr ⟨pn, h⟩
    exact Or.inl ⟨hF, fun S' h1 h2 => fan_one hX h8 hall hp hq hpq hk h3 hF h1 hS h2 (erase_subset _ _)⟩

open Classical in
/-- fan triangles on one side `e` -/
noncomputable def sideTri (X : Finset V5) (p q : V5) (e : Finset V5) : Finset (Finset V5) :=
  (X.powersetCard 3).filter fun τ => e ⊆ τ ∧ FanTri X p q τ

/-- triangles of the first fan on the side `e`, by their third corner -/
lemma side_caps {e : Finset V5} (h2 : e.card = 2) (hpe : p ∉ e) (hqe : q ∉ e) {τ : Finset V5}
    (h3 : τ.card = 3) (heτ : e ⊆ τ) : (q ∉ τ ∧ insert q τ ∈ hole X p) ↔ ∃ c ∈ caps X p (insert q e), τ = insert c e := by
  classical
  constructor
  · rintro ⟨h4, h5⟩
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (τ \ e).card by rw [card_sdiff_of_subset heτ]; omega)
    obtain ⟨c1, c2⟩ := mem_sdiff.mp hc
    have et : τ = insert c e := (eq_of_subset_of_card_le (insert_subset c1 heτ) (by rw [card_insert_of_notMem c2]; omega)).symm
    have hcq : c ≠ q := fun h => h4 (h ▸ c1)
    refine ⟨c, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, hole_sub h5 (mem_insert_of_mem c1)⟩, ?_⟩, ?_⟩, et⟩
    · rintro rfl
      exact ((mem_hole_iff hX).mp h5).2.2.2.1 (mem_insert_of_mem c1)
    · rw [mem_insert, not_or]; exact ⟨hcq, c2⟩
    · rw [insert_comm, ← et]; exact h5
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h4, h5⟩ := mem_filter.mp hc
    have := (mem_sdiff.mp h4).2
    rw [mem_insert, not_or] at this
    refine ⟨by rw [mem_insert, not_or]; exact ⟨Ne.symm this.1, hqe⟩, ?_⟩
    rw [insert_comm]; exact h5

/-- **Every side of a fan triangle lies on exactly two fan triangles** (both fans together). -/
lemma side_two {e : Finset V5} (h2 : e.card = 2) (hpe : p ∉ e) (hqe : q ∉ e) (heX : e ⊆ X)
    (hne : (sideTri X p q e).Nonempty) : (sideTri X p q e).card = 2 := by
  classical
  have hk' : edgeDeg X q p ≠ 3 := by rwa [← edgeDeg_comm hX h8 hp hq hpq]
  set P := (caps X p (insert q e)).image fun c => insert c e with hP
  set Q := (caps X q (insert p e)).image fun c => insert c e with hQ
  have c3 : (insert q e).card = 3 := by rw [card_insert_of_notMem hqe, h2]
  have c3' : (insert p e).card = 3 := by rw [card_insert_of_notMem hpe, h2]
  have hs : sideTri X p q e = P ∪ Q := by
    ext τ
    unfold sideTri
    rw [mem_filter, mem_powersetCard, mem_union]
    constructor
    · rintro ⟨⟨_, h3⟩, h4, h5 | h5⟩
      · left; obtain ⟨c, hc, e'⟩ := (side_caps hX h8 hall hp hq hpq hk h2 hpe hqe h3 h4).mp h5
        exact mem_image.mpr ⟨c, hc, e'.symm⟩
      · right; obtain ⟨c, hc, e'⟩ := (side_caps hX h8 hall hq hp hpq.symm hk' h2 hqe hpe h3 h4).mp h5
        exact mem_image.mpr ⟨c, hc, e'.symm⟩
    · have card3 : ∀ {r s c}, c ∈ caps X r (insert s e) → (insert c e).card = 3 ∧ insert c e ⊆ X := by
        intro r s c hc
        obtain ⟨h4, _⟩ := mem_filter.mp hc
        obtain ⟨h5, h6⟩ := mem_sdiff.mp h4
        rw [mem_insert, not_or] at h6
        exact ⟨by rw [card_insert_of_notMem h6.2, h2], insert_subset (mem_erase.mp h5).2 heX⟩
      rintro (h | h)
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp h
        exact ⟨⟨(card3 hc).2, (card3 hc).1⟩, subset_insert _ _,
          Or.inl ((side_caps hX h8 hall hp hq hpq hk h2 hpe hqe (card3 hc).1 (subset_insert _ _)).mpr ⟨c, hc, rfl⟩)⟩
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp h
        exact ⟨⟨(card3 hc).2, (card3 hc).1⟩, subset_insert _ _,
          Or.inr ((side_caps hX h8 hall hq hp hpq.symm hk' h2 hqe hpe (card3 hc).1 (subset_insert _ _)).mpr ⟨c, hc, rfl⟩)⟩
  have d : Disjoint P Q := by
    rw [disjoint_left]; intro τ h1 h1'
    obtain ⟨c, hc, rfl⟩ := mem_image.mp h1
    have c3e : (insert c e).card = 3 := by
      have := (mem_sdiff.mp (mem_filter.mp hc).1).2
      rw [mem_insert, not_or] at this; rw [card_insert_of_notMem this.2, h2]
    obtain ⟨c', hc', e'⟩ := mem_image.mp h1'
    have u := (side_caps hX h8 hall hp hq hpq hk h2 hpe hqe c3e (subset_insert _ _)).mpr ⟨c, hc, rfl⟩
    have v := (side_caps hX h8 hall hq hp hpq.symm hk' h2 hqe hpe c3e (subset_insert _ _)).mpr ⟨c', hc', e'.symm⟩
    exact no_shared_tri hX h8 hp hq hpq hall hk c3e v.1 u.1 u.2 v.2
  have inj : ∀ r s : V5, Set.InjOn (fun c => insert c e) (caps X r (insert s e)) := by
    intro r s a ha b hb hab
    have h1 := (mem_sdiff.mp (mem_filter.mp ha).1).2
    rw [mem_insert, not_or] at h1
    have : a ∈ insert b e := by rw [← show insert a e = insert b e from hab]; exact mem_insert_self _ _
    exact (mem_insert.mp this).resolve_right h1.2
  have cP : P.card = (caps X p (insert q e)).card := card_image_of_injOn (inj _ _)
  have cQ : Q.card = (caps X q (insert p e)).card := card_image_of_injOn (inj _ _)
  have sP := caps_spec hX hp (by omega) (τ := insert q e)
    (insert_subset (mem_erase.mpr ⟨hpq.symm, hq⟩) (subset_erase.mpr ⟨heX, hpe⟩)) c3
  have sQ := caps_spec hX hq (by omega) (τ := insert p e)
    (insert_subset (mem_erase.mpr ⟨hpq, hp⟩) (subset_erase.mpr ⟨heX, hqe⟩)) c3'
  rw [hs, card_union_of_disjoint d, cP, cQ]
  rw [hs] at hne
  by_cases hA : insert p (insert q e) ∈ tets X
  · rw [ite_eq_left hA] at sP
    rw [ite_eq_left (by rwa [insert_comm])] at sQ
    obtain ⟨a, _, _, ea⟩ := sP
    obtain ⟨b, _, _, eb⟩ := sQ
    rw [ea, eb]; rfl
  · rw [ite_eq_right hA] at sP
    rw [ite_eq_right (by rwa [insert_comm])] at sQ
    rcases sP with ea | ⟨a, a', _, _, _, _, ha, ea, _⟩ <;> rcases sQ with eb | ⟨b, b', _, _, _, _, hb, eb, _⟩
    · exfalso
      have : P ∪ Q = ∅ := by rw [hP, hQ, ea, eb]; simp
      rw [this] at hne; exact not_nonempty_empty hne
    · rw [ea, eb, card_pair hb]; rfl
    · rw [ea, eb, card_pair ha]; rfl
    · exfalso
      have m : a ∈ caps X p (insert q e) := by rw [ea]; exact mem_insert_self _ _
      have m' : b ∈ caps X q (insert p e) := by rw [eb]; exact mem_insert_self _ _
      exact no_shared_side hX h8 hp hq hpq hall h2 hpe hqe heX hA ⟨_, (mem_filter.mp m).2, subset_insert _ _⟩
        ⟨_, (mem_filter.mp m').2, subset_insert _ _⟩

open Classical in
/-- **Parity at a side**: a part closed under gluing covers both fan triangles on `e` or none. -/
lemma cov_side {A : Finset (Finset V5)} (hA : A ⊆ ball X p q)
    (hcl : ∀ S ∈ A, ∀ S' ∈ ball X p q, (S ∩ S').card = 3 → S' ∈ A) {e : Finset V5} (h2 : e.card = 2) (hpe : p ∉ e)
    (hqe : q ∉ e) (heX : e ⊆ X) {τ τ' : Finset V5} (h : τ ∈ sideTri X p q e) (h' : τ' ∈ sideTri X p q e) (hc : Cov A τ) :
    Cov A τ' := by
  by_cases hττ : τ = τ'
  · rw [← hττ]; exact hc
  have two := side_two hX h8 hall hp hq hpq hk h2 hpe hqe heX ⟨τ, h⟩
  have S2 : sideTri X p q e = {τ, τ'} := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; rcases mem_insert.mp hx with rfl | hx
      exacts [h, mem_singleton.mp hx ▸ h']
    · rw [two, card_pair hττ]
  by_contra hn
  -- pairs (tetrahedron of `A` at `e`, triangle of it at `e`)
  let Pr : Finset (Σ _ : Finset V5, V5) := (A.filter fun S => e ⊆ S).sigma fun S => S \ e
  have mP : ∀ x : (Σ _ : Finset V5, V5), x ∈ Pr ↔ (x.1 ∈ A ∧ e ⊆ x.1) ∧ x.2 ∈ x.1 ∧ x.2 ∉ e := by
    intro x; rw [mem_sigma, mem_filter, mem_sdiff]
  have facts : ∀ x ∈ Pr, x.1 ∈ ball X p q ∧ x.1.card = 4 ∧ (x.1.erase x.2).card = 3 ∧ e ⊆ x.1.erase x.2 ∧ x.1.erase x.2 ⊆ X := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mP x).mp hx
    obtain ⟨b1, b2, _, _⟩ := ball4 hX h8 hall hp hq hpq hk (hA h1)
    exact ⟨hA h1, b1, by rw [card_erase_of_mem h3, b1], subset_erase.mpr ⟨h2, h4⟩, (erase_subset _ _).trans b2⟩
  have c1 : Pr.card = 2 * (A.filter fun S => e ⊆ S).card := by
    rw [card_sigma, sum_congr rfl fun S hS => by
      obtain ⟨h1, h2'⟩ := mem_filter.mp hS
      rw [card_sdiff_of_subset h2', (ball4 hX h8 hall hp hq hpq hk (hA h1)).1, h2]]
    simp [mul_comm]
  -- exactly one of them is a fan triangle
  have c2 : (Pr.filter fun x => FanTri X p q (x.1.erase x.2)).card = 1 := by
    obtain ⟨a, a1, a2⟩ := hc
    obtain ⟨_, t2, tF⟩ := mem_filter.mp h
    have t3 : τ.card = 3 := (mem_powersetCard.mp (mem_filter.mp h).1).2
    rw [card_eq_one]
    refine ⟨⟨insert a τ, a⟩, ?_⟩
    ext x
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hF⟩
      obtain ⟨f1, f2, f3, f4, f5⟩ := facts x hx
      have m : x.1.erase x.2 ∈ sideTri X p q e := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨f5, f3⟩, f4, hF⟩
      have x1 := (mP x).mp hx
      have cv : Cov A (x.1.erase x.2) := ⟨x.2, notMem_erase _ _, by rw [insert_erase x1.2.1]; exact x1.1.1⟩
      rw [S2, mem_insert, mem_singleton] at m
      rcases m with m | m
      swap
      · exact absurd (m ▸ cv) hn
      have e1 : x.1 = insert a τ := fan_one hX h8 hall hp hq hpq hk t3 tF f1 (hA a2) (m ▸ erase_subset _ _) (subset_insert _ _)
      have e2 : x.2 = a := by
        have : x.2 ∈ insert a τ := e1 ▸ x1.2.1
        refine (mem_insert.mp this).resolve_right fun h => ?_
        rw [← m] at h; exact (mem_erase.mp h).1 rfl
      obtain ⟨x1', x2'⟩ := x
      simp only at e1 e2
      rw [e1, e2]
    · rintro rfl
      refine ⟨(mP _).mpr ⟨⟨a2, t2.trans (subset_insert _ _)⟩, mem_insert_self _ _, fun h => a1 (t2 h)⟩, ?_⟩
      change FanTri X p q ((insert a τ).erase a); rw [erase_insert a1]; exact tF
  -- the others come in pairs
  have c3 : Even (Pr.filter fun x => ¬ FanTri X p q (x.1.erase x.2)).card := by
    have gl : ∀ x ∈ Pr.filter (fun x => ¬ FanTri X p q (x.1.erase x.2)), ∃ y ∈ Pr.filter (fun x => ¬ FanTri X p q (x.1.erase x.2)),
        y ≠ x ∧ y.1 ≠ x.1 ∧ y.1.erase y.2 = x.1.erase x.2 := by
      intro x hx
      obtain ⟨hx, hF⟩ := mem_filter.mp hx
      obtain ⟨f1, f2, f3, f4, f5⟩ := facts x hx
      obtain ⟨⟨m1, m2⟩, m3, m4⟩ := (mP x).mp hx
      rcases fan_or_glued hX h8 hall hp hq hpq hk f1 m3 with ⟨h, _⟩ | ⟨_, S', s1, s2, s3⟩
      · exact absurd h hF
      have b := ball4 hX h8 hall hp hq hpq hk s1
      obtain ⟨b', b1, b2, b3⟩ := ex_cap f3 b.1 s3
      have ad := adj_of f3 f2 b.1 (erase_subset _ _) s3 s2.symm
      have er : S'.erase b' = x.1.erase x.2 := by rw [← b3, erase_insert b1]
      refine ⟨⟨S', b'⟩, mem_filter.mpr ⟨(mP _).mpr ⟨⟨hcl _ m1 _ s1 ad.1, f4.trans s3⟩, b2, fun h => b1 (f4 h)⟩, ?_⟩,
        fun h => s2 (congrArg Sigma.fst h), s2, er⟩
      change ¬ FanTri X p q (S'.erase b'); rw [er]; exact hF
    choose! f f1 f2 f3 f4 using gl
    have inv : ∀ x ∈ Pr.filter (fun x => ¬ FanTri X p q (x.1.erase x.2)), f (f x) = x := by
      intro x hx
      have hy := f1 x hx
      have hz := f1 _ hy
      obtain ⟨xb, xc, x3, _, _⟩ := facts x (mem_filter.mp hx).1
      obtain ⟨yb, yc, _, _, _⟩ := facts _ (mem_filter.mp hy).1
      obtain ⟨zb, zc, _, _, _⟩ := facts _ (mem_filter.mp hz).1
      have z1 := (f4 _ hy).trans (f4 x hx)
      have e1 : (f (f x)).1 = x.1 := by
        rcases ball_two hX h8 hall hp hq hpq hk x3 xb yb zb (erase_subset _ _) (f4 x hx ▸ erase_subset _ _) (z1 ▸ erase_subset _ _) with h | h | h
        · exact absurd h.symm (f3 x hx)
        · exact h.symm
        · exact absurd h.symm (f3 _ hy)
      have m1 := ((mP _).mp (mem_filter.mp hz).1).2.1
      have m2 := ((mP _).mp (mem_filter.mp hx).1).2.1
      have e2 : (f (f x)).2 = x.2 := by
        by_contra hne
        have : (f (f x)).2 ∈ x.1.erase x.2 := mem_erase.mpr ⟨hne, e1 ▸ m1⟩
        rw [← z1] at this; exact (mem_erase.mp this).1 rfl
      exact Sigma.ext e1 (heq_of_eq e2)
    have : ∑ _x ∈ Pr.filter (fun x => ¬ FanTri X p q (x.1.erase x.2)), (1 : ZMod 2) = 0 :=
      sum_involution (fun x _ => f x) (fun _ _ => by decide) (fun x hx _ => f2 x hx) (fun x hx => f1 x hx) (fun x hx => inv x hx)
    rw [sum_const, nsmul_eq_mul, mul_one] at this
    exact (ZMod.natCast_eq_zero_iff_even).mp this
  have c4 := card_filter_add_card_filter_not (s := Pr) (fun x => FanTri X p q (x.1.erase x.2))
  rw [c2, c1] at c4
  obtain ⟨m, hm⟩ := c3
  omega

end

end Shapes.P707
