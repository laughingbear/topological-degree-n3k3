import LeanShapes.HexLemma
import LeanShapes.Bounds

/-!
# An edge with exactly six tetrahedra, when all pairs of corners are edges
Lemma 2.6 of Addendum 55 for shapes with all edges present: at least one of the two fans of an edge of degree 6 contains a tetrahedron
with exactly one negative inner side.  Proof: otherwise each fan has a tetrahedron with three inner sides (parity); then the four
tetrahedra of the fan of `(v,u)` and the six tetrahedra at `v u` are known, and `Ring.same`, `Ring.different` give a contradiction.
-/
open Finset TwoPolygons Function

namespace Shapes

macro "neq" : tactic => `(tactic| first | assumption | (apply Ne.symm; assumption))

/-! ## Statements about sets and surfaces with any kind of corners -/

section general
variable {α : Type*} [DecidableEq α]

lemma six_card {s1 s2 s3 s4 s5 s6 : α} (h : 6 ≤ ({s1, s2, s3, s4, s5, s6} : Finset α).card) :
    s2 ≠ s3 ∧ s4 ≠ s5 ∧ s6 ≠ s1 := by
  have key : ∀ t1 t2 t3 t4 t5 : α, ¬ ({s1, s2, s3, s4, s5, s6} : Finset α) ⊆ {t1, t2, t3, t4, t5} := fun _ _ _ _ _ hh => by
    have := (card_le_card hh).trans card_le_five; omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact key s1 s2 s4 s5 s6 (by intro w; simp only [mem_insert, mem_singleton]; tauto)
  · exact key s1 s2 s3 s4 s6 (by intro w; simp only [mem_insert, mem_singleton]; tauto)
  · exact key s2 s3 s4 s5 s6 (by intro w; simp only [mem_insert, mem_singleton]; tauto)

lemma four_card {u a b c x y z : α} (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xc : x ≠ c) (ya : y ≠ a) (zb : z ≠ b) :
    ({{u, a, b, c}, {x, u, a, b}, {y, u, b, c}, {z, u, c, a}} : Finset (Finset α)).card = 4 := by
  have ne : ∀ (s t : Finset α) (w : α), w ∈ s → w ∉ t → s ≠ t := fun s t w h1 h2 e => h2 (e ▸ h1)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]
    exact ne _ _ b (by simp) (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne _ _ a (by simp) (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq),
      ne _ _ b (by simp) (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne _ _ c (by simp) (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq),
      ne _ _ a (by simp) (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq),
      ne _ _ b (by simp) (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)⟩

/-- the six sets at `v u`, in the order `a x b y c z` around the edge -/
def ringSets (v u a x b y c z : α) : Finset (Finset α) :=
  {{v, u, a, x}, {v, u, x, b}, {v, u, b, y}, {v, u, y, c}, {v, u, c, z}, {v, u, z, a}}

/-- a triangle at `u` of one of the four fan tetrahedra is one of the six border triangles or one of the three inner ones -/
lemma ring_mem {v u a b c x y z w p q : α} (pu : p ≠ u) (qu : q ≠ u) (pq : p ≠ q)
    (h : ({w, u, p, q} : Finset α) ∈ ({{u, a, b, c}, {x, u, a, b}, {y, u, b, c}, {z, u, c, a}} : Finset (Finset α))) :
    ({v, u, p, q} : Finset α) ∈ ringSets v u a x b y c z ∨ ({v, u, p, q} : Finset α) = {v, u, a, b} ∨
      ({v, u, p, q} : Finset α) = {v, u, b, c} ∨ ({v, u, p, q} : Finset α) = {v, u, c, a} := by
  have pm : p ∈ ({w, u, p, q} : Finset α) := by simp
  have qm : q ∈ ({w, u, p, q} : Finset α) := by simp
  simp only [mem_insert, mem_singleton] at h
  unfold ringSets
  simp only [mem_insert, mem_singleton]
  have sw : ∀ p q : α, ({v, u, p, q} : Finset α) = {v, u, q, p} := fun p q => by rw [pair_comm p q]
  rcases h with e | e | e | e <;> rw [e] at pm qm <;> simp only [mem_insert, mem_singleton] at pm qm <;>
    rcases pm with rfl | rfl | rfl | rfl <;> rcases qm with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl pq
      | exact absurd rfl pu
      | exact absurd rfl qu
      | (simp only [true_or, or_true]; done)
      | (rw [sw]; simp only [true_or, or_true]; done)

lemma two_more {t : Finset α} {v u : α} (h4 : t.card = 4) (hv : v ∈ t) (hu : u ∈ t) (huv : u ≠ v) :
    ∃ p q, t = {v, u, p, q} ∧ p ≠ u ∧ q ≠ u ∧ p ≠ q := by
  have hu' : u ∈ t.erase v := mem_erase.mpr ⟨huv, hu⟩
  have c : ((t.erase v).erase u).card = 2 := by rw [card_erase_of_mem hu', card_erase_of_mem hv, h4]
  obtain ⟨p, q, hpq, e⟩ := card_eq_two.mp c
  have hp : p ∈ (t.erase v).erase u := by rw [e]; simp
  have hq : q ∈ (t.erase v).erase u := by rw [e]; simp
  exact ⟨p, q, by rw [← e, insert_erase hu', insert_erase hv], (mem_erase.mp hp).1, (mem_erase.mp hq).1, hpq⟩

namespace Surface
variable {K K' : Surface α} (o : Orient K) (o' : Orient K') {v : α}
  (H1 : ∀ f, K.IsFlag f → (∀ i, f i ≠ v) → K'.IsFlag f ∧ sg o' f = sg o f)
  (H2 : ∀ f, K'.IsFlag f → ∀ i, f i ≠ v)

include H1 H2 in
lemma across_hole {c p q r : α} (h1 : ({c, p, q, r} : Finset α) ∈ K'.facets) (h2 : ({c, p, q, r} : Finset α) ∉ K.facets)
    (hi : ({v, p, q, r} : Finset α) ∉ K.facets) :
    ∃ x, x ≠ c ∧ ({x, p, q, r} : Finset α) ∈ K'.facets ∧ ({x, p, q, r} : Finset α) ∉ K.facets := by
  have hf : ![c, p, q, r] ∈ newFlags K K' := mem_new.mpr ⟨h1, h2⟩
  have hn : Inn K v ![c, p, q, r] 0 := fun hh => hi (isFlag_upd0.mp hh)
  obtain ⟨k1, k2⟩ := mem_new.mp ((inn_iff o o' H1 H2 hf).mp hn)
  exact ⟨_, opp_ne h1, isFlag_upd0.mp k1, fun hh => k2 (isFlag_upd0.mpr hh)⟩

include H1 H2 in
lemma border_hole {p q r : α} (h1 : ({v, p, q, r} : Finset α) ∈ K.facets) :
    ∃ w, ({w, p, q, r} : Finset α) ∈ K'.facets ∧ ({w, p, q, r} : Finset α) ∉ K.facets := by
  obtain ⟨n1, n2, n3, _⟩ := facet_ne h1
  have a1 := opp_ne h1
  have a2 := opp_facet h1
  have a3 : ({K.opp v p q r, p, q, r} : Finset α) ∈ K'.facets := (H1 ![K.opp v p q r, p, q, r] a2 (by
      intro i; fin_cases i; exacts [a1, n1.symm, n2.symm, n3.symm])).1
  have a5 := opp_ne a3
  have a4 := opp_facet a3
  exact ⟨_, a4, fun hh => a5 (opp_unique h1 (H2 ![_, p, q, r] a4 0) hh)⟩

end Surface
end general

section
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) {v : V5} (hv : v ∈ X)

/-- `t` is a tetrahedron of the hole of `v` -/
def Hol (X : Finset V5) (v : V5) (t : Finset V5) : Prop := IsFacet (X.erase v) t ∧ ¬ IsFacet X t

include hX h6 hv in
/-- Behind an inner triangle there is another tetrahedron of the hole. -/
lemma across_hole {c p q r : V5} (h : Hol X v {c, p, q, r}) (hi : ¬ IsFacet X {v, p, q, r}) :
    ∃ x, x ≠ c ∧ Hol X v {x, p, q, r} := by
  have h5 : 5 ≤ X.card := by omega
  obtain ⟨x, a, b, c⟩ := Surface.across_hole (orient X hX h5) (orientE X hX h6 v hv) (K1 hX h5 h6 hv) (K2 hX h6 hv)
    (mem_facets.mpr h.1) (fun hh => h.2 (mem_facets.mp hh)) (fun hh => hi (mem_facets.mp hh))
  exact ⟨x, a, mem_facets.mp b, fun hh => c (mem_facets.mpr hh)⟩

include hX h6 hv in
/-- A triangle that forms a tetrahedron of `X` with `v` lies in a tetrahedron of the hole. -/
lemma border_hole {p q r : V5} (h : IsFacet X {v, p, q, r}) : ∃ w, Hol X v {w, p, q, r} := by
  have h5 : 5 ≤ X.card := by omega
  obtain ⟨w, b, c⟩ := Surface.border_hole (orient X hX h5) (orientE X hX h6 v hv) (K1 hX h5 h6 hv) (K2 hX h6 hv)
    (mem_facets.mpr h)
  exact ⟨w, mem_facets.mp b, fun hh => c (mem_facets.mpr hh)⟩

/-- what is known about the edge `v u` if the fan of `(v,u)` has the middle tetrahedron `u a b c` -/
structure HexAt (X : Finset V5) (v u a x b y c z : V5) : Prop where
  mid : Hol X v {u, a, b, c}
  nab : ¬ IsFacet X {v, u, a, b}
  nbc : ¬ IsFacet X {v, u, b, c}
  nca : ¬ IsFacet X {v, u, c, a}
  only : ∀ t, IsFacet X t → v ∈ t → u ∈ t → t ∈ ringSets v u a x b y c z
  facets : ∀ t ∈ ringSets v u a x b y c z, IsFacet X t
  xy : x ≠ y
  yz : y ≠ z
  zx : z ≠ x
  xc : x ≠ c
  ya : y ≠ a
  zb : z ≠ b

include hX h6 hv in
/-- **The fan with a middle tetrahedron.** -/
lemma hexAt (hall : (surf X hX (by omega)).verts = X) {u a b c : V5} (hu : u ∈ X) (huv : u ≠ v)
    (hd : edgeDeg X {v, u} = 6) (hE : EdgeOf X {v, u}) (hnew : newE X v = ∅) (mid : Hol X v {u, a, b, c})
    (nab : ¬ IsFacet X {v, u, a, b}) (nbc : ¬ IsFacet X {v, u, b, c}) (nca : ¬ IsFacet X {v, u, c, a}) :
    ∃ x y z, HexAt X v u a x b y c z := by
  classical
  have h5 : 5 ≤ X.card := by omega
  set K := surf X hX h5 with hK
  set K' := surfE X hX h6 v hv with hK'
  -- the fan has four tetrahedra
  set H := K'.facets.filter fun t => ¬ t ∈ K.facets ∧ u ∈ t with hH
  have cH : H.card = 4 := by
    have a1 : ∑ f ∈ Surface.newFlags K K', (if f 0 = u then (1 : ℤ) else 0) = 6 * H.card := by
      rw [← Surface.flags_at K' (fun t => ¬ t ∈ K.facets) u]; unfold Surface.newFlags; congr!
    have a2 := fan_card hX h5 h6 hv hall hu huv
    rw [a1, hd, hnew, ite_eq_left hE] at a2
    simp at a2; omega
  have memH : ∀ t, t ∈ H ↔ Hol X v t ∧ u ∈ t := fun t => by
    rw [hH, mem_filter, mem_facets, mem_facets]; unfold Hol; tauto
  -- the three neighbours of the middle one
  obtain ⟨x, xc, hx⟩ := across_hole hX h6 hv (c := c) (p := u) (q := a) (r := b)
    (by convert mid using 1; reord) nab
  obtain ⟨y, ya, hy⟩ := across_hole hX h6 hv (c := a) (p := u) (q := b) (r := c)
    (by convert mid using 1; reord) nbc
  obtain ⟨z, zb, hz⟩ := across_hole hX h6 hv (c := b) (p := u) (q := c) (r := a)
    (by convert mid using 1; reord) nca
  have nm := Surface.facet_ne (K := K') (mem_facets.mpr mid.1)
  have nx := Surface.facet_ne (K := K') (mem_facets.mpr hx.1)
  have ny := Surface.facet_ne (K := K') (mem_facets.mpr hy.1)
  have nz := Surface.facet_ne (K := K') (mem_facets.mpr hz.1)
  obtain ⟨ua, ub, uc, ab, ac, bc⟩ := nm
  obtain ⟨xu, xa, xb, _, _, _⟩ := nx
  obtain ⟨yu, yb, yc, _, _, _⟩ := ny
  obtain ⟨zu, zc, za, _, _, _⟩ := nz
  have HE : ({{u, a, b, c}, {x, u, a, b}, {y, u, b, c}, {z, u, c, a}} : Finset (Finset V5)) = H := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rw [memH]
      rcases ht with rfl | rfl | rfl | rfl
      exacts [⟨mid, by simp⟩, ⟨hx, by simp⟩, ⟨hy, by simp⟩, ⟨hz, by simp⟩]
    · rw [cH, four_card ua ub uc ab ac bc xc ya zb]
  -- the tetrahedra at `v u`
  have only : ∀ t, IsFacet X t → v ∈ t → u ∈ t → t ∈ ringSets v u a x b y c z := by
    intro t ht hvt hut
    obtain ⟨p, q, rfl, pu, qu, pq⟩ := two_more ht.2.1 hvt hut huv
    obtain ⟨w, hw⟩ := border_hole hX h6 hv ht
    have hw' : ({w, u, p, q} : Finset V5) ∈ H := (memH _).mpr ⟨hw, by simp⟩
    rw [← HE] at hw'
    rcases ring_mem (v := v) pu qu pq hw' with h | h | h | h
    · exact h
    · rw [h] at ht; exact absurd ht nab
    · rw [h] at ht; exact absurd ht nbc
    · rw [h] at ht; exact absurd ht nca
  have hF : ringSets v u a x b y c z = (X.powersetCard 4).filter fun t => IsFacet X t ∧ {v, u} ⊆ t := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨_, h1, h2⟩ := mem_filter.mp ht
      exact only t h1 (h2 (by simp)) (h2 (by simp))
    · have : ((X.powersetCard 4).filter fun t => IsFacet X t ∧ {v, u} ⊆ t).card = 6 := by rw [← hd]; unfold edgeDeg; congr!
      rw [this]; exact card_le_six
  have facets : ∀ t ∈ ringSets v u a x b y c z, IsFacet X t := fun t ht => by
    rw [hF] at ht; exact (mem_filter.mp ht).2.1
  have c6 : (ringSets v u a x b y c z).card = 6 := by rw [hF, ← hd]; unfold edgeDeg; congr!
  obtain ⟨d1, d2, d3⟩ := six_card (le_of_eq c6.symm)
  exact ⟨x, y, z, mid, nab, nbc, nca, only, facets, fun e => d1 (by rw [e, pair_comm]), fun e => d2 (by rw [e, pair_comm]),
    fun e => d3 (by rw [e, pair_comm]), xc, ya, zb⟩

include hX h6 hv in
/-- the supporting function of a hole tetrahedron is negative at the removed corner -/
lemma hole_form {u a b c : V5} (h : Hol X v {u, a, b, c}) : ∃ y : Fm, (∀ w ∈ ({u, a, b, c} : Finset V5), y w = 0) ∧ y v < 0 ∧
    ∀ w ∈ X, w ≠ v → w ∉ ({u, a, b, c} : Finset V5) → 0 < y w := by
  obtain ⟨⟨h1, h4, y, z, p⟩, n⟩ := h
  have hvt : v ∉ ({u, a, b, c} : Finset V5) := fun hh => (mem_erase.mp (h1 hh)).1 rfl
  have h1' := h1.trans (erase_subset _ _)
  have p' : ∀ w ∈ X, w ≠ v → w ∉ ({u, a, b, c} : Finset V5) → 0 < y w := fun w hw hwv => p w (mem_erase.mpr ⟨hwv, hw⟩)
  refine ⟨y, z, ?_, p'⟩
  rcases lt_trichotomy (y v) 0 with h | h | h
  · exact h
  · exfalso
    have c5 : (insert v ({u, a, b, c} : Finset V5)).card = 5 := by rw [card_insert_of_notMem hvt, h4]
    have y0 := hX.form_ext (insert_subset hv h1') c5 (y := y) (fun w hw => by
      rcases mem_insert.mp hw with rfl | hw
      exacts [h, z w hw])
    obtain ⟨w, hw⟩ : (X \ insert v ({u, a, b, c} : Finset V5)).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (insert_subset hv h1'), c5]; omega
    obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
    rw [mem_insert, not_or] at hw2
    have := p' w hw1 hw2.1 hw2.2
    rw [y0] at this; exact lt_irrefl _ this
  · exact absurd ⟨h1', h4, y, z, fun w hw hwt => by
      by_cases e : w = v
      · rw [e]; exact h
      · exact p' w hw e hwt⟩ n

lemma triple6 : ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k → j ≠ i + 1 → i ≠ j + 1 → k ≠ j + 1 → j ≠ k + 1 → i ≠ k + 1 → k ≠ i + 1 →
    ({i, j, k} : Finset (Fin 6)) = {0, 2, 4} ∨ ({i, j, k} : Finset (Fin 6)) = {1, 3, 5} := by decide +kernel

include hX h6 in
/-- **Two middle tetrahedra are impossible** if all pairs of corners are edges. -/
theorem no_two_middles (hpairs : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → EdgeOf X {p, q}) (hv : v ∈ X) {u a x b y c z a' x' b' y' c' z' : V5}
    (hu : u ∈ X) (H : HexAt X v u a x b y c z) (H' : HexAt X u v a' x' b' y' c' z') : False := by
  classical
  have h5 : 5 ≤ X.card := by omega
  have F := H.facets
  unfold ringSets at F
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at F
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F
  have nn := fun {p q r s : V5} (h : IsFacet X {p, q, r, s}) => Surface.facet_ne (K := surf X hX h5) (mem_facets.mpr h)
  obtain ⟨vu, va, vx, ua, ux, ax⟩ := nn F1
  obtain ⟨_, _, vb, _, ub, xb⟩ := nn F2
  obtain ⟨_, _, vy, _, uy, byy⟩ := nn F3
  obtain ⟨_, _, vc, _, uc, yc⟩ := nn F4
  obtain ⟨_, _, vz, _, uz, cz⟩ := nn F5
  obtain ⟨_, _, _, _, _, za⟩ := nn F6
  obtain ⟨_, _, _, ab, ac, bc⟩ := Surface.facet_ne (K := surfE X hX h6 v hv) (mem_facets.mpr H.mid.1)
  have xy := H.xy
  have yz := H.yz
  have zx := H.zx
  have xc := H.xc
  have ya := H.ya
  have zb := H.zb
  have aX := F1.1 (show a ∈ _ by simp)
  have xX := F1.1 (show x ∈ _ by simp)
  have bX := F2.1 (show b ∈ _ by simp)
  have yX := F3.1 (show y ∈ _ by simp)
  have cX := F4.1 (show c ∈ _ by simp)
  have zX := F5.1 (show z ∈ _ by simp)
  -- the ring
  have side : ∀ {p q a b c d : V5}, IsFacet X {v, u, p, q} → a ∈ X → b ∈ X → c ∈ X → d ∈ X → a ∉ ({v, u, p, q} : Finset V5) →
      b ∉ ({v, u, p, q} : Finset V5) → c ∉ ({v, u, p, q} : Finset V5) → d ∉ ({v, u, p, q} : Finset V5) → Side v u p q a b c d := by
    intro p q a b c d ⟨_, _, y, h1, h2⟩ ha hb hc hd na nb nc nd
    exact ⟨y, h1 _ (by simp), h1 _ (by simp), h1 _ (by simp), h1 _ (by simp), h2 _ ha na, h2 _ hb nb, h2 _ hc nc, h2 _ hd nd⟩
  have R : Ring v u a x b y c z := by
    constructor
    · obtain ⟨y, hy⟩ := hX.exists_form (S := {v, u}) (insert_subset hv (singleton_subset_iff.mpr hu))
        (card_le_two.trans (by norm_num)) fun w => if w = v then 1 else 0
      exact ⟨y, by rw [hy v (by simp)]; simp, by rw [hy u (by simp)]; simp [vu.symm]⟩
    · obtain ⟨y, hy⟩ := hX.exists_form (S := {v, u}) (insert_subset hv (singleton_subset_iff.mpr hu))
        (card_le_two.trans (by norm_num)) fun w => if w = v then 0 else 1
      exact ⟨y, by rw [hy v (by simp)]; simp, by rw [hy u (by simp)]; simp [vu.symm]⟩
    · exact side F1 bX yX cX zX (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
    · exact side F2 yX cX zX aX (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
    · exact side F3 cX zX aX xX (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
    · exact side F4 zX aX xX bX (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
    · exact side F5 aX xX bX yX (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
    · exact side F6 xX bX yX cX (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
        (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
  have M1 : Mid v u a b c x y z := by
    obtain ⟨h, h0, hn, hp⟩ := hole_form hX h6 hv H.mid
    refine ⟨h, h0 _ (by simp), h0 _ (by simp), h0 _ (by simp), h0 _ (by simp), hn, hp _ xX vx.symm ?_, hp _ yX vy.symm ?_,
      hp _ zX vz.symm ?_⟩ <;> simp only [mem_insert, mem_singleton, not_or] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> neq
  -- the functions of the edges
  have ed : ∀ {p q a b c d : V5}, p ∈ X → q ∈ X → p ≠ q → a ∈ X → b ∈ X → c ∈ X → d ∈ X → v ≠ p → v ≠ q → u ≠ p → u ≠ q →
      a ≠ p → a ≠ q → b ≠ p → b ≠ q → c ≠ p → c ≠ q → d ≠ p → d ≠ q → ∃ f : Fm, IsEd f p q v u a b c d := by
    intro p q a b c d hp hq hpq ha hb hc hd n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12
    obtain ⟨t, ht, het, _⟩ := hpairs p hp q hq hpq
    obtain ⟨f, f0, f1⟩ := hX.sub_facet ht het
    have g : ∀ w ∈ X, w ≠ p → w ≠ q → 0 < f w := fun w hw h1 h2 => f1 w hw (by simp [h1, h2])
    exact ⟨f, f0 _ (by simp), f0 _ (by simp), g _ hv n1 n2, g _ hu n3 n4, g _ ha n5 n6, g _ hb n7 n8, g _ hc n9 n10, g _ hd n11 n12⟩
  -- the corners of the second middle tetrahedron
  let p : Fin 6 → V5 := ![a, x, b, y, c, z]
  have adj : ∀ i, IsFacet X {v, u, p i, p (i + 1)} := by
    intro i; fin_cases i; exacts [F1, F2, F3, F4, F5, F6]
  have F' := H'.facets
  unfold ringSets at F'
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at F'
  obtain ⟨G1, _, G3, _, G5, _⟩ := F'
  have corner : ∀ {r s : V5}, IsFacet X {u, v, r, s} → ∃ i, p i = r := by
    intro r s h
    obtain ⟨_, n2, _, n4, _, _⟩ := nn h
    have h1 := H.only _ h (by simp) (by simp)
    have rm : r ∈ ({u, v, r, s} : Finset V5) := by simp
    unfold ringSets at h1
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with e | e | e | e | e | e <;> rw [e] at rm <;> simp only [mem_insert, mem_singleton] at rm <;>
      rcases rm with e' | e' | e' | e'
    all_goals first
      | exact absurd e'.symm n4
      | exact absurd e'.symm n2
      | exact ⟨0, e'.symm⟩
      | exact ⟨1, e'.symm⟩
      | exact ⟨2, e'.symm⟩
      | exact ⟨3, e'.symm⟩
      | exact ⟨4, e'.symm⟩
      | exact ⟨5, e'.symm⟩
  obtain ⟨i, hi⟩ := corner G1
  obtain ⟨j, hj⟩ := corner G3
  obtain ⟨k, hk⟩ := corner G5
  obtain ⟨_, _, _, ab', ac', bc'⟩ := Surface.facet_ne (K := surfE X hX h6 u hu) (mem_facets.mpr H'.mid.1)
  have nadj : ∀ {r s : V5} {i j : Fin 6}, p i = r → p j = s → ¬ IsFacet X {u, v, r, s} → j ≠ i + 1 ∧ i ≠ j + 1 := by
    intro r s i j e1 e2 n
    refine ⟨fun e => n ?_, fun e => n ?_⟩
    · rw [← e1, ← e2, e, insert_comm]; exact adj i
    · rw [← e1, ← e2, e, insert_comm, pair_comm]; exact adj j
  obtain ⟨m1, m2⟩ := nadj hi hj H'.nab
  obtain ⟨m3, m4⟩ := nadj hj hk H'.nbc
  obtain ⟨m5, m6⟩ := nadj hk hi H'.nca
  have T := triple6 i j k (fun e => ab' (by rw [← hi, ← hj, e])) (fun e => bc' (by rw [← hj, ← hk, e]))
    (fun e => ac' (by rw [← hi, ← hk, e])) m1 m2 m3 m4 m5 m6
  have im : ({a', b', c'} : Finset V5) = ({i, j, k} : Finset (Fin 6)).image p := by
    rw [image_insert, image_insert, image_singleton, hi, hj, hk]
  obtain ⟨h', h0', hn', hp'⟩ := hole_form hX h6 hu H'.mid
  have M2 : ∀ {r s t r' s' t' : V5}, ({a', b', c'} : Finset V5) = {r, s, t} → r' ∈ X → s' ∈ X → t' ∈ X →
      r' ≠ u → s' ≠ u → t' ≠ u → r' ∉ ({v, r, s, t} : Finset V5) → s' ∉ ({v, r, s, t} : Finset V5) →
      t' ∉ ({v, r, s, t} : Finset V5) → Mid u v r s t r' s' t' := by
    intro r s t r' s' t' e q1 q2 q3 q4 q5 q6 q7 q8 q9
    rw [← e] at q7 q8 q9
    have z : ∀ w ∈ ({r, s, t} : Finset V5), h' w = 0 := fun w hw => h0' w (by rw [← e] at hw; exact mem_insert_of_mem hw)
    exact ⟨h', h0' _ (by simp), z _ (by simp), z _ (by simp), z _ (by simp), hn', hp' _ q1 q4 q7, hp' _ q2 q5 q8, hp' _ q3 q6 q9⟩
  rcases T with T | T
  · have e : ({a', b', c'} : Finset V5) = {a, b, c} := by rw [im, T, image_insert, image_insert, image_singleton]; rfl
    have := M2 e xX yX zX ux.symm uy.symm uz.symm
      (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
      (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
      (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
    obtain ⟨f, hf⟩ := ed (p := a) (q := b) (a := x) (b := y) (c := c) (d := z) aX bX ab xX yX cX zX (by neq) (by neq) (by neq)
      (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq)
    exact R.same M1 this hf
  · have e : ({a', b', c'} : Finset V5) = {x, y, z} := by rw [im, T, image_insert, image_insert, image_singleton]; rfl
    have := M2 e aX bX cX ua.symm ub.symm uc.symm
      (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
      (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
      (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> neq)
    obtain ⟨f1, hf1⟩ := ed (p := a) (q := y) (a := x) (b := b) (c := c) (d := z) aX yX (by neq) xX bX cX zX (by neq) (by neq)
      (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq)
    obtain ⟨f2, hf2⟩ := ed (p := x) (q := c) (a := a) (b := b) (c := y) (d := z) xX cX (by neq) aX bX yX zX (by neq) (by neq)
      (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq)
    obtain ⟨f3, hf3⟩ := ed (p := b) (q := z) (a := a) (b := x) (c := y) (d := c) bX zX (by neq) aX xX yX cX (by neq) (by neq)
      (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq) (by neq)
    exact R.different M1 this hf1 hf2 hf3

end
end Shapes
