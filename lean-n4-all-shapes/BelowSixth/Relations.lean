import BelowSixth.StarBound

/-!
# P707, step 2, part 15: the six relations, as one sum
For every hole pair `(p,T)` the weights of its four fan triangles, together with the count of degree-3 edges, are a
linear function of the number of inner faces and of the number of negative faces (clean pairs).  Added over all pairs:
`Σ F10 ≤ 112 (pairs that are not clean)`.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {p q : V5}

open Classical in
/-- corners of `T` whose opposite face is an inner triangle of the hole at `p` -/
noncomputable def inn (X : Finset V5) (p : V5) (T : Finset V5) : Finset V5 :=
  T.filter fun y => ¬ IsFacet X (insert p (T.erase y))

lemma innerSides_eq [DecidableEq V5] (T : Finset V5) : innerSides X p q T = ((inn X p T).erase q).card := by
  classical
  unfold innerSides inn; congr 1; ext y; simp only [mem_filter, mem_erase]; tauto

lemma mem_inn {T : Finset V5} {y : V5} : y ∈ inn X p T ↔ y ∈ T ∧ ¬ IsFacet X (insert p (T.erase y)) := by
  classical
  unfold inn; rw [mem_filter]

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X) (hp : p ∈ X)
include hX h8 hall hp

/-- a hole tetrahedron has an inner triangle -/
lemma inn_pos {T : Finset V5} (hT : T ∈ hole X p) : 1 ≤ (inn X p T).card := by
  classical
  by_contra h0
  have h0 : ∀ y ∈ T, IsFacet X (insert p (T.erase y)) := by
    intro y hy; by_contra hn
    exact h0 (card_pos.mpr ⟨y, mem_inn.mpr ⟨hy, hn⟩⟩)
  obtain ⟨pT, _, T4, _⟩ := hole_facts hT
  let A := T.image fun y => insert p (T.erase y)
  obtain ⟨y0, hy0⟩ := card_pos.mp (show 0 < T.card by omega)
  have ne : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → insert p (T.erase a) ≠ insert p (T.erase b) := by
    intro a ha b hb hab e
    have : b ∈ insert p (T.erase b) := by rw [← e]; exact mem_insert_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩)
    rcases mem_insert.mp this with h | h
    · exact pT (h ▸ hb)
    · exact (mem_erase.mp h).1 rfl
  have all : (tets X).filter (fun t => p ∈ t) ⊆ A := by
    intro t ht
    obtain ⟨t1, t2⟩ := mem_filter.mp ht
    refine star_conn hX (by omega) (s := {p}) (A := A) ⟨_, mem_image_of_mem _ hy0⟩ ?_ ?_ (mem_tets.mp t1) (by simpa using t2)
    · intro s hs; obtain ⟨y, hy, rfl⟩ := mem_image.mp hs; exact ⟨h0 y hy, by simp⟩
    · intro s hs x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
      obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
      have x2 : x ≠ p := by simpa using x2
      obtain ⟨xy, xT⟩ := mem_erase.mp ((mem_insert.mp x1).resolve_left x2)
      rw [across_eq hX (by omega) (h0 y hy) x1 (h0 x xT) ?_ (ne x xT y hy xy)]
      · exact mem_image_of_mem _ xT
      · intro z hz; simp only [mem_erase, mem_insert] at hz ⊢; tauto
  have c1 := card_le_card all
  have c2 := card_star hall hX (by omega) hp
  have c3 : A.card ≤ T.card := card_image_le
  omega

open Classical in
/-- inner triangles of the hole: `Σ (j - 2) = -2` -/
lemma sum_inn : ∑ T ∈ hole X p, ((inn X p T).card : ℤ) = 2 * (hole X p).card - 2 := by
  have hs := hole_sum' hX hp (by omega) (fun τ _ => if insert p τ ∈ tets X then (0 : ℤ) else 1) (fun _ => 0) 2
    (fun A hA hpA y _ _ => by simp [insert_erase hpA, hA])
    (fun τ hτ h3 a ha b hb haA hbA o => by
      have : insert p τ ∉ tets X := fun h => by
        have := facet_side hX (mem_tets.mp h) ha haA hb hbA; linarith
      simp [this])
  have e : ∀ T, ((inn X p T).card : ℤ) = ∑ y ∈ T, if insert p (T.erase y) ∈ tets X then (0 : ℤ) else 1 := fun T => by
    unfold inn; rw [card_filter]; push_cast
    exact sum_congr rfl fun y _ => by simp only [mem_tets]; split_ifs <;> simp_all
  rw [sum_congr rfl fun T _ => e T]
  have c1 := card_hole hX hp (by omega) hall
  have c2 := card_star hall hX (by omega) hp
  rw [sum_const_zero] at hs
  have c1' : ((hole X p).card : ℤ) + 4 = X.card := by exact_mod_cast c1
  have c2' : (((tets X).filter fun T => p ∈ T).card : ℤ) + 6 = 2 * X.card := by exact_mod_cast c2
  linarith

open Classical in
/-- **One hole pair**: the content of the six relations. -/
lemma pair_rel (g : Gen4 X C) {T : Finset V5} (hT : T ∈ hole X p) :
    2 * ∑ q ∈ T, wt X C p q T + (if (inn X p T).card = 1 then 100 else 0) ≤
      128 - 28 * (4 - (posAt C p T : ℤ)) + 28 * ((inn X p T).card - 2) + if Clean X C p T then 0 else 112 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hole_facts hT
  have hs := posSet_insert (C := C) hT
  set F := T.filter fun y => 0 < lam C (insert p (T.erase y)) y with hF
  have hFT : F ⊆ T := filter_subset _ _
  have pF : p ∉ F := fun h => a1 (hFT h)
  have pa : posAt C p T = F.card := rfl
  set I := inn X p T with hI
  have hIT : I ⊆ T := fun y hy => (mem_inn.mp hy).1
  have i1 := inn_pos hX h8 hall hp hT
  have i4 : I.card ≤ 4 := a3 ▸ card_le_card hIT
  have hid : ∀ q ∈ T, (IsFacet X (insert p (T.erase q)) ↔ q ∉ I) := fun q hq => by rw [hI, mem_inn]; tauto
  have is : ∀ q, innerSides X p q T = if q ∈ I then I.card - 1 else I.card := fun q => by
    rw [innerSides_eq]; split_ifs with h
    · exact card_erase_of_mem h
    · rw [erase_eq_of_notMem h]
  have split : ∀ a b : ℤ, ∑ q ∈ T, (if q ∈ I then a else b) = I.card * a + (4 - I.card) * b := by
    intro a b
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have e1 : T.filter (fun q => q ∈ I) = I := by ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hIT h, h⟩⟩
    have e2 := card_filter_add_card_filter_not (s := T) (fun q => q ∈ I)
    rw [e1, a3] at e2
    have e2' : (I.card : ℤ) + (T.filter fun q => ¬ q ∈ I).card = 4 := by exact_mod_cast e2
    rw [e1]
    have : ((T.filter fun q => ¬ q ∈ I).card : ℤ) = 4 - I.card := by linarith
    rw [this]
  by_cases hc : Clean X C p T
  swap
  · -- not clean: all weights are 0
    have w0 : ∑ q ∈ T, wt X C p q T = 0 := sum_eq_zero fun q _ => by unfold wt; rw [ite_eq_right hc]
    rw [w0, ite_eq_right hc]
    have : (0 : ℤ) ≤ posAt C p T := Nat.cast_nonneg _
    generalize I.card = j at *
    interval_cases j <;> norm_num <;> linarith
  rw [ite_eq_left hc]
  by_cases h5 : Pat5 C (insert p T)
  · -- pattern (5)
    have hFc : F.card = 4 := by
      unfold Pat5 at h5
      rw [hs] at h5
      have := congrArg card h5
      rw [a4] at this
      have := card_le_card hFT
      split_ifs at * with h
      · rw [card_insert_of_notMem pF] at *; omega
      · omega
    have w : ∀ q ∈ T, wt X C p q T = if q ∈ I then (if I.card = 2 then 32 else if I.card = 3 then 25 else if I.card = 4 then 23 else 0)
        else if I.card = 3 then 3 else 0 := by
      intro q hq
      unfold wt
      rw [ite_eq_left hc, ite_eq_left h5, if_congr (hid q hq) rfl rfl, is q]
      by_cases hqI : q ∈ I
      · simp only [hqI, not_true, ite_false, ite_true]
        have : 1 ≤ I.card := i1
        generalize I.card = j at *
        interval_cases j <;> norm_num
      · simp only [hqI, not_false_eq_true, ite_true, ite_false]
    rw [sum_congr rfl w, split, pa, hFc]
    generalize I.card = j at *
    interval_cases j <;> norm_num
  · -- pattern (1), three inner negative faces
    obtain ⟨x, hxT, h1, hin⟩ := hc.resolve_left h5
    have hFc : F.card = 1 := by
      unfold Pat1 at h1
      rw [hs] at h1
      split_ifs at h1 with h
      · have : p ∈ ({x} : Finset V5) := by rw [← h1]; exact mem_insert_self _ _
        rw [mem_singleton] at this; exact absurd (this ▸ hxT) a1
      · rw [h1, card_singleton]
    have hsub : T.erase x ⊆ I := fun y hy => mem_inn.mpr ⟨(mem_erase.mp hy).2, hin y (mem_erase.mp hy).2 (mem_erase.mp hy).1⟩
    have i3 : 3 ≤ I.card := by have := card_le_card hsub; rwa [card_erase_of_mem hxT, a3] at this
    have only : ∀ q, Pat1 C (insert p T) q → q = x := fun q h => by
      unfold Pat1 at h h1; rw [h1] at h; exact (singleton_injective h).symm
    have w : ∀ q ∈ T.erase x, wt X C p q T = if I.card = 3 then 19 else 16 := by
      intro q hq
      obtain ⟨q1, q2⟩ := mem_erase.mp hq
      unfold wt
      rw [ite_eq_left hc, ite_eq_right h5, ite_eq_right fun h => q1 (only q h), is q, ite_eq_left (hsub hq)]
      generalize I.card = j at *
      interval_cases j <;> norm_num
    have wx : wt X C p x T = if x ∈ I then 2 else -21 := by
      unfold wt
      rw [ite_eq_left hc, ite_eq_right h5, ite_eq_left h1, if_congr (hid x hxT) rfl rfl]
      by_cases h : x ∈ I <;> simp [h]
    have hx3 : x ∈ I ↔ I.card = 4 := by
      constructor
      · intro h
        have : T ⊆ I := fun y hy => by
          by_cases e : y = x
          · rw [e]; exact h
          · exact hsub (mem_erase.mpr ⟨e, hy⟩)
        have := card_le_card this; omega
      · intro h; rw [eq_of_subset_of_card_le hIT (by omega)]; exact hxT
    rw [← add_sum_erase _ _ hxT, wx, sum_congr rfl w, sum_const, card_erase_of_mem hxT, a3, pa, hFc, if_congr hx3 rfl rfl]
    generalize I.card = j at *
    interval_cases j <;> norm_num

variable (hq : q ∈ X) (hpq : p ≠ q)
include hq hpq

/-- at an edge of degree 3 the fan triangle has no inner side -/
lemma deg3_inner (hk : edgeDeg X p q = 3) {T : Finset V5} (hT : T ∈ fan X p q) : innerSides X p q T = 0 := by
  classical
  have c := card_fan hX h8 hp hq hpq hall
  obtain ⟨t1, t2⟩ := mem_fan.mp hT
  obtain ⟨a1, a2, a3, _⟩ := hole_facts t1
  unfold innerSides
  rw [card_eq_zero, filter_eq_empty_iff]
  intro y hy hn
  obtain ⟨y1, y2⟩ := mem_erase.mp hy
  have cs := caps_spec hX hp (by omega) ((erase_subset y T).trans a2) (by rw [card_erase_of_mem y2, a3])
  rw [ite_eq_right fun h => hn (mem_tets.mp h)] at cs
  have qy : q ∈ T.erase y := mem_erase.mpr ⟨y1.symm, t2⟩
  rcases cs with h | ⟨a, b, _, _, _, _, hab, h, _⟩
  · have : y ∈ caps X p (T.erase y) := by
      unfold caps; rw [mem_filter, insert_erase y2]; exact ⟨mem_sdiff.mpr ⟨a2 y2, notMem_erase _ _⟩, t1⟩
    rw [h] at this; exact notMem_empty _ this
  · have ma : a ∈ caps X p (T.erase y) := by rw [h]; exact mem_insert_self _ _
    have mb : b ∈ caps X p (T.erase y) := by rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨ma1, ma2⟩ := mem_filter.mp ma
    obtain ⟨_, mb2⟩ := mem_filter.mp mb
    have : ({insert a (T.erase y), insert b (T.erase y)} : Finset (Finset V5)) ⊆ fan X p q := by
      intro S hS
      rcases mem_insert.mp hS with rfl | hS
      · exact mem_fan.mpr ⟨ma2, mem_insert_of_mem qy⟩
      · rw [mem_singleton.mp hS]; exact mem_fan.mpr ⟨mb2, mem_insert_of_mem qy⟩
    have := card_le_card this
    rw [card_pair] at this
    · omega
    · intro e
      have : a ∈ insert b (T.erase y) := e ▸ mem_insert_self _ _
      exact (mem_insert.mp this).elim hab (mem_sdiff.mp ma1).2

/-- at an edge of degree 3 all weights are 0 -/
lemma deg3_wt (hk : edgeDeg X p q = 3) {T : Finset V5} (hT : T ∈ fan X p q) : wt X C p q T = 0 := by
  classical
  have h0 := deg3_inner hX h8 hall hp hq hpq hk hT
  obtain ⟨t1, t2⟩ := mem_fan.mp hT
  unfold wt
  by_cases hc : Clean X C p T
  · by_cases h5 : Pat5 C (insert p T)
    · simp [hc, h5, h0]
    · exfalso
      obtain ⟨x, hx, _, hin⟩ := hc.resolve_left h5
      have : 0 < ((T.erase q).erase x).card := by
        have a1 := pred_card_le_card_erase (s := T) (a := q)
        have a2 := pred_card_le_card_erase (s := T.erase q) (a := x)
        have := (hole_facts t1).2.2.1
        omega
      obtain ⟨y, hy⟩ := card_pos.mp this
      obtain ⟨y1, y2⟩ := mem_erase.mp hy
      unfold innerSides at h0
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 y2 (hin y (mem_erase.mp y2).2 y1)
  · rw [ite_eq_right hc]

end

section
variable (hX : Config X) (h8 : 8 ≤ X.card) (hall : AllEdges X)
include hX h8 hall

open Classical in
/-- ordered pairs of corners whose edge has degree 3 / not 3 -/
noncomputable def pairs3 (X : Finset V5) : Finset (V5 × V5) := X.offDiag.filter fun e => edgeDeg X e.1 e.2 = 3

open Classical in
noncomputable def pairsN (X : Finset V5) : Finset (V5 × V5) := X.offDiag.filter fun e => ¬ edgeDeg X e.1 e.2 = 3

open Classical in
/-- edges of degree 3 give hole tetrahedra with exactly one inner triangle -/
lemma card_pairs3 : (pairs3 X).card ≤ ∑ p ∈ X, ((hole X p).filter fun T => (inn X p T).card = 1).card := by
  rw [← card_sigma]
  have ex : ∀ e ∈ pairs3 X, ∃ T ∈ fan X e.1 e.2, inn X e.1 T = {e.2} := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp h1
    have c := card_fan hX h8 hp hq hpq hall
    obtain ⟨T, hT⟩ := card_pos.mp (show 0 < (fan X e.1 e.2).card by omega)
    refine ⟨T, hT, ?_⟩
    have h0 := deg3_inner hX h8 hall hp hq hpq h2 hT
    rw [innerSides_eq, card_eq_zero] at h0
    have i1 := inn_pos hX h8 hall hp (mem_fan.mp hT).1
    obtain ⟨y, hy⟩ := card_pos.mp i1
    ext z; rw [mem_singleton]
    have all : ∀ z ∈ inn X e.1 T, z = e.2 := fun z hz => by
      by_contra hne; exact notMem_empty z (h0 ▸ mem_erase.mpr ⟨hne, hz⟩)
    exact ⟨all z, fun h => by rw [h, ← all y hy]; exact hy⟩
  choose! f f1 f2 using ex
  refine card_le_card_of_injOn (fun e => ⟨e.1, f e⟩) ?_ ?_
  · intro e he
    have hp := (mem_offDiag.mp (mem_filter.mp he).1).1
    exact mem_coe.mpr (mem_sigma.mpr ⟨hp, mem_filter.mpr ⟨(mem_fan.mp (f1 e he)).1, by rw [f2 e he, card_singleton]⟩⟩)
  · intro e he e' he' h
    have h1 : e.1 = e'.1 := congrArg Sigma.fst h
    have h2 : f e = f e' := by
      have := (Sigma.mk.injEq _ _ _ _).mp h
      exact eq_of_heq this.2
    have : ({e.2} : Finset V5) = {e'.2} := by rw [← f2 e he, ← f2 e' he', h1, h2]
    exact Prod.ext h1 (singleton_injective this)

open Classical in
/-- all pairs `(p,T)` that are not clean -/
noncomputable def numUnclean (X : Finset V5) (C : V5 → V4) : ℕ := ∑ p ∈ X, ((hole X p).filter fun T => ¬ Clean X C p T).card

omit hX h8 hall in
open Classical in
/-- sum over ordered pairs and fans = sum over hole tetrahedra and their corners -/
lemma sum_pairs (f : V5 → V5 → Finset V5 → ℤ) :
    ∑ e ∈ X.offDiag, ∑ T ∈ fan X e.1 e.2, f e.1 e.2 T = ∑ p ∈ X, ∑ T ∈ hole X p, ∑ q ∈ T, f p q T := by
  have od : X.offDiag = (X ×ˢ X).filter fun e => e.1 ≠ e.2 := by
    ext e; rw [mem_offDiag, mem_filter, mem_product, and_assoc]
  rw [od, sum_filter, sum_product]
  refine sum_congr rfl fun p hp => ?_
  have a : ∀ q ∈ X, (if (p, q).1 ≠ (p, q).2 then ∑ T ∈ fan X (p, q).1 (p, q).2, f (p, q).1 (p, q).2 T else 0)
      = ∑ T ∈ hole X p, if q ∈ T then f p q T else 0 := by
    intro q _
    have e : fan X p q = (hole X p).filter fun T => q ∈ T := by ext T; rw [mem_fan, mem_filter]
    by_cases h : p = q
    · rw [ite_eq_right (by simpa using h)]
      symm; refine sum_eq_zero fun T hT => ite_eq_right ?_
      rw [← h]; exact (hole_facts hT).1
    · rw [ite_eq_left (by simpa using h)]; change ∑ T ∈ fan X p q, f p q T = _; rw [e, sum_filter]
  rw [sum_congr rfl a, sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_filter]; congr 1
  ext q; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hole_sub hT h, h⟩⟩

omit hX h8 hall in
lemma sum_swap (f : V5 × V5 → ℤ) : ∑ e ∈ X.offDiag, f (e.2, e.1) = ∑ e ∈ X.offDiag, f e := by
  refine sum_nbij' (fun e => (e.2, e.1)) (fun e => (e.2, e.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
  · intro e he
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp he
    exact mem_offDiag.mpr ⟨h2, h1, h3.symm⟩

open Classical in
/-- positive faces, added over all hole pairs -/
lemma sum_posAt (g : Gen4 X C) : ∑ p ∈ X, ∑ T ∈ hole X p, (posAt C p T : ℤ)
    = 4 * ((tets X).card - numNeg X C) + X.card * (X.card - 5) := by
  have t1 := sum_congr rfl fun v hv => pos_star hX (by omega) hall g (v := v) hv
  have hc : ∀ v ∈ X, (4 * ((hole X v).card : ℤ) - ((tets X).filter fun A => v ∈ A).card) = 2 * X.card - 10 := by
    intro v hv
    have a := card_hole hX hv (by omega) hall
    have b := card_star hall hX (by omega) hv
    omega
  rw [← mul_sum, sum_add_distrib, sum_congr rfl hc, ← mul_sum] at t1
  have t2 : ∑ v ∈ X, ((((tets X).filter fun A => v ∈ A).filter fun A => PosT X C A).card : ℤ)
      = 4 * ((tets X).card - numNeg X C) := by
    have a : ∀ v ∈ X, ((((tets X).filter fun A => v ∈ A).filter fun A => PosT X C A).card : ℤ)
        = ∑ A ∈ (tets X).filter (fun A => v ∈ A), if PosT X C A then 1 else 0 := fun v _ => by
      rw [card_filter]; push_cast; rfl
    rw [sum_congr rfl a, sum_corners (fun A _ => if PosT X C A then (1 : ℤ) else 0)]
    have b : ∀ A ∈ tets X, (∑ v ∈ A, if PosT X C A then (1 : ℤ) else 0) = 4 * (1 - if ¬ PosT X C A then 1 else 0) := by
      intro A hA
      rw [sum_const, (mem_tets.mp hA).2.1]; by_cases h : PosT X C A <;> simp [h]
    rw [sum_congr rfl b, ← mul_sum, sum_sub_distrib]
    unfold numNeg; rw [card_filter]; push_cast; simp
  rw [t2, sum_const, nsmul_eq_mul] at t1
  linarith

open Classical in
/-- **The six relations, added with the multipliers of P707, section 4** (ordered pairs, everything times ten). -/
theorem sum_F10_le (g : Gen4 X C) : ∑ e ∈ pairsN X, F10 X C e.1 e.2 ≤ 112 * (numUnclean X C : ℤ) := by
  -- weights: degree 3 contributes nothing
  let w : V5 × V5 → ℤ := fun e => ∑ T ∈ fan X e.1 e.2, wt X C e.1 e.2 T
  have w3 : ∀ e ∈ X.offDiag, edgeDeg X e.1 e.2 = 3 → w e = 0 := fun e he h => by
    obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp he
    exact sum_eq_zero fun T hT => deg3_wt hX h8 hall hp hq hpq h hT
  have s0 : ∑ e ∈ pairsN X, F10 X C e.1 e.2 = -100 * (pairsN X).card + 2 * ∑ e ∈ X.offDiag, w e := by
    have a : ∑ e ∈ pairsN X, w e = ∑ e ∈ X.offDiag, w e := by
      unfold pairsN; rw [sum_filter]
      exact sum_congr rfl fun e he => by
        by_cases h : edgeDeg X e.1 e.2 = 3
        · rw [ite_eq_right (not_not.mpr h), w3 e he h]
        · rw [ite_eq_left h]
    have b : ∑ e ∈ pairsN X, w (e.2, e.1) = ∑ e ∈ X.offDiag, w e := by
      rw [← sum_swap w]
      unfold pairsN; rw [sum_filter]
      exact sum_congr rfl fun e he => by
        obtain ⟨hp, hq, hpq⟩ := mem_offDiag.mp he
        by_cases h : edgeDeg X e.1 e.2 = 3
        · rw [ite_eq_right (not_not.mpr h)]
          exact (w3 (e.2, e.1) (mem_offDiag.mpr ⟨hq, hp, hpq.symm⟩) (by rw [← h]; exact edgeDeg_comm hX h8 hq hp hpq.symm)).symm
        · rw [ite_eq_left h]
    have c : ∀ e ∈ pairsN X, F10 X C e.1 e.2 = -100 + w e + w (e.2, e.1) := fun e _ => rfl
    rw [sum_congr rfl c, sum_add_distrib, sum_add_distrib, a, b, sum_const, nsmul_eq_mul]; ring
  have s1 : ∑ e ∈ X.offDiag, w e = ∑ p ∈ X, ∑ T ∈ hole X p, ∑ q ∈ T, wt X C p q T := sum_pairs _
  -- numbers of pairs
  have n1 := card_filter_add_card_filter_not (s := X.offDiag) (fun e => edgeDeg X e.1 e.2 = 3)
  rw [offDiag_card] at n1
  change (pairs3 X).card + (pairsN X).card = _ at n1
  have n1' : ((pairs3 X).card : ℤ) + (pairsN X).card = (X.card : ℤ) * X.card - X.card := by
    have : X.card ≤ X.card * X.card := Nat.le_mul_self _
    zify [this] at n1; exact n1
  have n3 := card_pairs3 hX h8 hall
  -- one corner
  have each : ∀ p ∈ X, 2 * ∑ T ∈ hole X p, ∑ q ∈ T, wt X C p q T
      + 100 * (((hole X p).filter fun T => (inn X p T).card = 1).card : ℤ) ≤
      28 * ∑ T ∈ hole X p, (posAt C p T : ℤ) + 16 * (hole X p).card - 56 * (hole X p).card
        + 28 * (2 * (hole X p).card - 2) + 112 * (((hole X p).filter fun T => ¬ Clean X C p T).card : ℤ) := by
    intro p hp
    have s := sum_le_sum fun T hT => pair_rel hX h8 hall hp g (T := T) hT
    have i := sum_inn hX h8 hall hp
    have l : ∑ T ∈ hole X p, (2 * ∑ q ∈ T, wt X C p q T + (if (inn X p T).card = 1 then 100 else 0))
        = 2 * ∑ T ∈ hole X p, ∑ q ∈ T, wt X C p q T + 100 * (((hole X p).filter fun T => (inn X p T).card = 1).card : ℤ) := by
      rw [sum_add_distrib, ← mul_sum, card_filter]; push_cast; rw [mul_sum (a := (100 : ℤ))]
      congr 1; exact sum_congr rfl fun T _ => by split_ifs <;> norm_num
    have r : ∑ T ∈ hole X p, (128 - 28 * (4 - (posAt C p T : ℤ)) + 28 * ((inn X p T).card - 2) + if Clean X C p T then 0 else 112)
        = 28 * ∑ T ∈ hole X p, (posAt C p T : ℤ) + 16 * (hole X p).card - 56 * (hole X p).card
          + 28 * ∑ T ∈ hole X p, ((inn X p T).card : ℤ) + 112 * (((hole X p).filter fun T => ¬ Clean X C p T).card : ℤ) := by
      have c : (112 : ℤ) * (((hole X p).filter fun T => ¬ Clean X C p T).card : ℤ) = ∑ T ∈ hole X p, if Clean X C p T then 0 else 112 := by
        rw [card_filter]; push_cast; rw [mul_sum]; exact sum_congr rfl fun T _ => by split_ifs <;> simp_all
      rw [c]
      simp only [sum_add_distrib, sum_sub_distrib, mul_sub, sum_const, nsmul_eq_mul, ← mul_sum]; ring
    rw [l, r, i] at s
    have := card_hole hX hp (by omega) hall
    linarith
  have tot := sum_le_sum each
  have hc : ∀ p ∈ X, ((hole X p).card : ℤ) = X.card - 4 := fun p hp => by
    have := card_hole hX hp (by omega) hall; omega
  have ps := sum_posAt hX h8 hall g
  have u : (numUnclean X C : ℤ) = ∑ p ∈ X, (((hole X p).filter fun T => ¬ Clean X C p T).card : ℤ) := by
    unfold numUnclean; push_cast; rfl
  have n3' : ((pairs3 X).card : ℤ) ≤ ∑ p ∈ X, (((hole X p).filter fun T => (inn X p T).card = 1).card : ℤ) := by exact_mod_cast n3
  have h1 : ∑ p ∈ X, ((hole X p).card : ℤ) = X.card * (X.card - 4) := by
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at tot
  rw [← s1, ← u, h1, ps] at tot
  rw [s0]
  have q0 : (0 : ℤ) ≤ numNeg X C := Nat.cast_nonneg _
  have x0 : (0 : ℤ) ≤ X.card := Nat.cast_nonneg _
  have F := card_tets hall hX (by omega)
  nlinarith

end

end Shapes.P707
