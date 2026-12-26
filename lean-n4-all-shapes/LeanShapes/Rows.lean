import LeanShapes.HoleNumbers

/-!
# The inequalities (S), (Z), (Fb) of the text
All sums are taken over ordered tetrahedra, so every tetrahedron counts 24 times; `negF` is 24 times the number `q` of
negative tetrahedra.  `W v` is 24 times the number `w_v` of the text (or an upper bound for it).
-/
open Finset TwoPolygons Function

namespace Shapes

/-! ## Counting pairs of corners -/

section pairs
variable {X : Finset V5}

open Classical in
lemma edges_at_eq (P : Finset V5 → Prop) [DecidablePred P] {v : V5} (hv : v ∈ X) :
    (X.filter fun u => EdgeOf X {v, u} ∧ P {v, u}).card = (((shapeEdges X).filter P).filter fun e => v ∈ e).card := by
  refine card_bij (fun u _ => ({v, u} : Finset V5)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shapeEdges.mpr h1, h2⟩, by simp⟩
  · intro a ha b _ e
    obtain ⟨_, ⟨_, _, _, h2⟩, _⟩ := mem_filter.mp ha
    have hva : v ≠ a := fun h => by rw [← h] at h2; simp at h2
    have : a ∈ ({v, b} : Finset V5) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left hva.symm
  · intro e he
    obtain ⟨he, hve⟩ := mem_filter.mp he
    obtain ⟨he, hP⟩ := mem_filter.mp he
    have he := mem_shapeEdges.mp he
    obtain ⟨t, ht, het, h2⟩ := he
    have : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, h2]
    obtain ⟨a, ha⟩ := card_eq_one.mp this
    have ha' : a ∈ e.erase v := by rw [ha]; simp
    have hee : e = {v, a} := by rw [← insert_erase hve, ha]
    refine ⟨a, mem_filter.mpr ⟨ht.1 (het (mem_erase.mp ha').2), ?_, ?_⟩, hee.symm⟩
    · rw [← hee]; exact ⟨t, ht, het, h2⟩
    · rw [← hee]; exact hP

open Classical in
lemma sum_mem_pairs {T : Finset (Finset V5)} (hT : ∀ e ∈ T, e ⊆ X ∧ e.card = 2) :
    ∑ v ∈ X, (T.filter fun e => v ∈ e).card = 2 * T.card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := T) (fun v e => v ∈ e)
  have b : ∀ e ∈ T, (bipartiteBelow (fun v e => v ∈ e) X e).card = 2 := fun e he => by
    rw [← (hT e he).2]; congr 1; ext v
    simp only [bipartiteBelow, mem_filter, and_iff_right_iff_imp]
    exact fun hv => (hT e he).1 hv
  rw [sum_congr rfl b, sum_const, smul_eq_mul, mul_comm] at h
  exact h

lemma shapeEdges_sub {e : Finset V5} (he : e ∈ shapeEdges X) : e ⊆ X ∧ e.card = 2 := by
  obtain ⟨t, ht, het, h2⟩ := mem_shapeEdges.mp he
  exact ⟨het.trans ht.1, h2⟩

open Classical in
/-- Every edge with the property `P` is counted from both ends. -/
lemma sum_edges_P (P : Finset V5 → Prop) [DecidablePred P] :
    ∑ v ∈ X, (X.filter fun u => EdgeOf X {v, u} ∧ P {v, u}).card = 2 * ((shapeEdges X).filter P).card := by
  rw [sum_congr rfl fun v hv => edges_at_eq P hv]
  exact sum_mem_pairs fun e he => shapeEdges_sub (mem_filter.mp he).1

lemma newE_sub {v : V5} {e : Finset V5} (he : e ∈ newE X v) : e ⊆ X ∧ e.card = 2 := by
  obtain ⟨⟨t, ht, het, h2⟩, _⟩ := mem_newE.mp he
  exact ⟨(het.trans ht.1).trans (erase_subset _ _), h2⟩

open Classical in
/-- `i_vu`: the number of new edges at `v` that end in `u` -/
noncomputable def newAt (X : Finset V5) (v u : V5) : ℕ := ((newE X v).filter fun e => u ∈ e).card

lemma sum_newAt (v : V5) : ∑ u ∈ X, newAt X v u = 2 * (newE X v).card := by
  classical
  unfold newAt; exact sum_mem_pairs fun e he => newE_sub he

/-- If the property `Q` of the end `u` fails only where a new edge ends, few pairs are lost. -/
lemma lose_few (v : V5) (A Q : V5 → Prop) [DecidablePred A] [DecidablePred Q] (h : ∀ u ∈ X, ¬ Q u → 1 ≤ newAt X v u) :
    (X.filter A).card ≤ (X.filter fun u => A u ∧ Q u).card + 2 * (newE X v).card := by
  rw [← sum_newAt, card_filter, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  by_cases a : A u <;> by_cases q : Q u <;> simp [a, q]
  exact h u hu q

end pairs

/-! ## One corner -/

section corner
variable {X : Finset V5} (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) {v : V5} (hv : v ∈ X)

/-- the hole at `v`, as a list of ordered tetrahedra -/
noncomputable abbrev holeF (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) (v : V5) (hv : v ∈ X) :
    Finset (Fin 4 → V5) := Surface.newFlags (surf X hX h5) (surfE X hX h6 v hv)

/-- the orientation of the surface without `v` -/
noncomputable abbrev orientE (X : Finset V5) (hX : Config X) (h6 : 6 ≤ X.card) (v : V5) (hv : v ∈ X) :
    (surfE X hX h6 v hv).Orient := orient (X.erase v) (hX.mono (erase_subset _ _)) (erase_card5 h6 hv)

/-- the sum of the numbers `c(T)` over the hole -/
noncomputable def Wsum (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (h6 : 6 ≤ X.card) (C : V5 → V4) (v : V5)
    (hv : v ∈ X) : ℤ := ∑ f ∈ holeF X hX h5 h6 v hv, Surface.ct (orientE X hX h6 v hv) C v f

open Classical in
/-- the number of edges at `v` -/
noncomputable def mAt (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (v : V5) : ℕ :=
  ((surf X hX h5).edges.filter fun e => v ∈ e).card

open Classical in
/-- the ordered negative tetrahedra that begin with `v` -/
noncomputable def negAt (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → V4) (v : V5) : ℤ :=
  ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v), (if Surface.ss (orient X hX h5) C f = -1 then 1 else 0)

variable {C : V5 → V4} {x z : V4} (T : Tot X C x z)

lemma K1 : ∀ f, (surf X hX h5).IsFlag f → (∀ i, f i ≠ v) → (surfE X hX h6 v hv).IsFlag f ∧
    Surface.sg (orientE X hX h6 v hv) f = Surface.sg (orient X hX h5) f := fun _ hf hfv => keep_flag hX h6 hv hf hfv
lemma K2 : ∀ f, (surfE X hX h6 v hv).IsFlag f → ∀ i, f i ≠ v := fun _ hf i => new_flag_ne hX h6 hv hf i

lemma flagE_mem {f : Fin 4 → V5} (hf : (surfE X hX h6 v hv).IsFlag f) (i : Fin 4) : f i ∈ X := by
  have : f i ∈ X.erase v := by apply (mem_facets.mp hf).1; fin_cases i <;> simp
  exact (mem_erase.mp this).2

include T in
lemma genV : Surface.GenV (surfE X hX h6 v hv) C v := fun f hf => by
  have m := flagE_mem hX h6 hv hf
  have n := K2 hX h6 hv f hf
  have inj := hf.inj
  exact T.t4 _ hv _ (m 1) _ (m 2) _ (m 3) (n 1).symm (n 2).symm (n 3).symm
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))

/-- the signed count of the tetrahedra at `v` (cones modulo `v`) against the hole -/
lemma corner_le {x u : V4} (T : Tot X C x u) : 4 * ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v),
      Surface.sg (orient X hX h5) f * phi (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) u ≤ Wsum X hX h5 h6 C v hv := by
  have e1 : ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v),
        Surface.sg (orient X hX h5) f * phi (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) u
      = ∑ f ∈ (surf X hX h5).flags.filter (fun f => f 0 = v),
        Surface.sg (orient X hX h5) f * phi (C v) (C (f 1)) (C (f 2)) (C (f 3)) u :=
    sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
  rw [e1]
  refine Surface.corner_ct (orient X hX h5) (orientE X hX h6 v hv) (K1 hX h5 h6 hv) (K2 hX h6 hv) ?_
    (genV hX h6 hv T) ?_
  · intro f hf
    have m := flagE_mem hX h6 hv hf
    have inj := hf.inj
    exact T.t4 _ (m 0) _ (m 1) _ (m 2) _ (m 3) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
        (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  · intro f hf
    have m := flagE_mem hX h6 hv hf
    have n := K2 hX h6 hv f hf
    have inj := hf.inj
    rw [D_swap12]
    exact neg_ne_zero.mpr (T.tz _ hv _ (m 2) _ (m 3) (n 2).symm (n 3).symm (inj.ne (by decide)))

variable (hall : (surf X hX h5).verts = X)

include T hall in
open Classical in
/-- **(b)**: the hole has `m - 4 + 2 |newE|` negative inner triangles (6 orders each). -/
lemma neg_inner : ∑ f ∈ holeF X hX h5 h6 v hv, (if Surface.NI (surf X hX h5) (orientE X hX h6 v hv) C v f 0 then (1 : ℤ) else 0)
    = 6 * (mAt X hX h5 v - 4 + 2 * (newE X v).card) := by
  have a := Surface.inner_half (orient X hX h5) (orientE X hX h6 v hv) (K1 hX h5 h6 hv) (K2 hX h6 hv)
    (genV hX h6 hv T) (fun _ => 1)
  have b := Surface.border_sum (orient X hX h5) (orientE X hX h6 v hv) (K1 hX h5 h6 hv) (K2 hX h6 hv) C (fun _ _ _ _ => 1)
  have c := new_card hX h5 h6 hv hall
  have d := star_flags hX h5 hall hv
  have e := card_filter_add_card_filter_not (s := holeF X hX h5 h6 v hv) (fun f => Surface.Inn (surf X hX h5) v f 0)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at b
  rw [← sum_filter (fun f => Surface.Inn (surf X hX h5) v f 0), sum_const, nsmul_eq_mul, mul_one] at a
  have a' : ∑ f ∈ holeF X hX h5 h6 v hv,
      (if Surface.NI (surf X hX h5) (orientE X hX h6 v hv) C v f 0 then (1 : ℤ) else 0) =
      ∑ f ∈ holeF X hX h5 h6 v hv,
      (if Surface.Inn (surf X hX h5) v f 0 ∧ Surface.Neg (orientE X hX h6 v hv) C v f 0 then (1 : ℤ) else 0) :=
    sum_congr rfl fun f _ => if_congr Iff.rfl rfl rfl
  rw [a']
  have e' : (((holeF X hX h5 h6 v hv).filter fun f => Surface.Inn (surf X hX h5) v f 0).card : ℤ)
    + ((holeF X hX h5 h6 v hv).filter fun f => ¬ Surface.Inn (surf X hX h5) v f 0).card = (holeF X hX h5 h6 v hv).card := by
    exact_mod_cast e
  unfold mAt
  linarith

include T hall in
open Classical in
/-- all negative triangles of the hole: the inner ones and the negative tetrahedra at `v` -/
lemma neg_all : ∑ f ∈ holeF X hX h5 h6 v hv, (if Surface.Neg (orientE X hX h6 v hv) C v f 0 then (1 : ℤ) else 0)
    = 6 * (mAt X hX h5 v - 4 + 2 * (newE X v).card) + negAt X hX h5 C v := by
  have b := Surface.border_sum (orient X hX h5) (orientE X hX h6 v hv) (K1 hX h5 h6 hv) (K2 hX h6 hv) C
    (fun _ _ _ s => if s = -1 then 1 else 0)
  rw [← neg_inner hX h5 h6 hv T hall]
  unfold negAt
  rw [← b, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  unfold Surface.NI Surface.Neg
  by_cases h1 : Surface.Inn (surf X hX h5) v f 0 <;> simp [h1]

lemma ct_eq_cP (o' : (surfE X hX h6 v hv).Orient) (f : Fin 4 → V5) :
    Surface.ct o' C v f = cP (Surface.Neg o' C v f) := rfl

include T hall in
/-- **(S) at one corner** -/
lemma rowS_at : 3 * Wsum X hX h5 h6 C v hv ≤
    48 * mAt X hX h5 v + 24 * (newE X v).card - 120 - 4 * negAt X hX h5 C v := by
  classical
  have h1 := sum_le_sum fun f (_ : f ∈ holeF X hX h5 h6 v hv) => tableS (Surface.Neg (orientE X hX h6 v hv) C v f)
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Surface.sum_index Surface.newFlags_closed (fun f i => if Surface.Neg (orientE X hX h6 v hv) C v f i then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.Neg_perm]), neg_all hX h5 h6 hv T hall] at h1
  have c := new_card hX h5 h6 hv hall
  change _ = 24 * ((mAt X hX h5 v : ℤ) + _ - 3) at c
  rw [c] at h1
  change 3 * Wsum X hX h5 h6 C v hv ≤ _ at h1
  linarith

/-- a sum over the hole, sorted by the first corner -/
lemma by_corner (G : (Fin 4 → V5) → ℤ) : ∑ f ∈ holeF X hX h5 h6 v hv, G f
    = ∑ u ∈ X, ∑ f ∈ holeF X hX h5 h6 v hv, (if f 0 = u then G f else 0) := by
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  have : f 0 ∈ X := flagE_mem hX h6 hv (Surface.mem_new.mp hf).1 0
  rw [sum_ite_eq X (f 0) fun _ => G f, ite_eq_left this]

include T hall in
open Classical in
/-- **(c), (d)**: the number of negative inner triangles of the hole at the end `u` of an edge `v u` is `k - 3 + 3 i_vu`
(2 orders each). -/
lemma fan_neg {u : V5} (hu : u ∈ X) (hE : EdgeOf X {v, u}) :
    ∑ f ∈ holeF X hX h5 h6 v hv,
      (if f 0 = u ∧ Surface.NI (surf X hX h5) (orientE X hX h6 v hv) C v f 1 then (1 : ℤ) else 0)
      = 2 * (edgeDeg X {v, u} - 3 + 3 * newAt X v u) := by
  have huv : u ≠ v := by
    rintro rfl; obtain ⟨_, _, _, h2⟩ := hE; simp at h2
  have a := Surface.fan_inner (orient X hX h5) (orientE X hX h6 v hv) (K1 hX h5 h6 hv) (K2 hX h6 hv) (genV hX h6 hv T) huv
  have b := fan_card hX h5 h6 hv hall hu huv
  rw [b, ite_eq_left hE, ← edgeDeg_eq hX h5] at a
  unfold newAt
  linarith

include T hall in
open Classical in
/-- **(Z) at one corner** -/
lemma rowZ_at : Wsum X hX h5 h6 C v hv ≤ 18 * mAt X hX h5 v + 24 * (newE X v).card - 48
    - 6 * (X.filter fun u => EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})).card := by
  set K := surf X hX h5
  set o' := orientE X hX h6 v hv
  have h0 : ∀ f ∈ holeF X hX h5 h6 v hv, 4 * cP (Surface.Neg o' C v f) ≤
      4 - ∑ i, (if Surface.NI K o' C v f i then (1 : ℤ) else 0)
        - ∑ i, (if Odd (oth (Surface.NI K o' C v f) i) then (1 : ℤ) else 0) := fun f _ =>
    tableZ (Surface.Neg o' C v f) (Surface.NI K o' C v f) fun _ h => h.2
  have h1 := sum_le_sum h0
  have p1 : ∀ f (σ : Equiv.Perm (Fin 4)) i, Surface.NI K o' C v (f ∘ σ) i ↔ Surface.NI K o' C v f (σ i) := fun f σ i =>
    Surface.NI_perm o' C f σ i
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Surface.sum_index Surface.newFlags_closed (fun f i => if Surface.NI K o' C v f i then (1 : ℤ) else 0)
      (fun f σ i => by simp only [p1]),
    Surface.sum_index Surface.newFlags_closed (fun f i => if Odd (oth (Surface.NI K o' C v f) i) then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.oth_flag p1]), neg_inner hX h5 h6 hv T hall] at h1
  have c := new_card hX h5 h6 hv hall
  change _ = 24 * ((mAt X hX h5 v : ℤ) + _ - 3) at c
  rw [c] at h1
  change 4 * Wsum X hX h5 h6 C v hv ≤ _ at h1
  -- the corners with an odd number
  have h2 : 6 * ((X.filter fun u => (EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})) ∧ ¬ Odd (newAt X v u)).card : ℤ)
      ≤ ∑ f ∈ holeF X hX h5 h6 v hv, (if Odd (oth (Surface.NI K o' C v f) 0) then (1 : ℤ) else 0) := by
    rw [by_corner, card_filter]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    by_cases hh : (EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})) ∧ ¬ Odd (newAt X v u)
    · rw [ite_eq_left hh, mul_one]
      refine Surface.odd_fan p1 u (fan_neg hX h5 h6 hv T hall hu hh.1.1) ?_
      obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hh.1.2
      obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hh.2
      exact ⟨a - 2 + 3 * b, by rw [ha, hb]; push_cast; ring⟩
    · rw [ite_eq_right hh, mul_zero]
      exact sum_nonneg fun f _ => by split_ifs <;> norm_num
  have h3 := lose_few (X := X) v (fun u => EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})) (fun u => ¬ Odd (newAt X v u))
    (fun u _ h => (not_not.mp h).pos)
  have h3' : ((X.filter fun u => EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})).card : ℤ)
    ≤ (X.filter fun u => (EdgeOf X {v, u} ∧ ¬ Odd (edgeDeg X {v, u})) ∧ ¬ Odd (newAt X v u)).card + 2 * (newE X v).card := by
    exact_mod_cast h3
  linarith

include T hall in
open Classical in
/-- **(Fb) at one corner** -/
lemma rowFb_at : Wsum X hX h5 h6 C v hv ≤ 16 * mAt X hX h5 v + 16 * (newE X v).card - 40
    - 4 * (X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4).card := by
  set K := surf X hX h5
  set o' := orientE X hX h6 v hv
  have h0 : ∀ f ∈ holeF X hX h5 h6 v hv, 6 * cP (Surface.Neg o' C v f) ≤
      6 - 2 * ∑ i, (if Surface.NI K o' C v f i then (1 : ℤ) else 0)
        - ∑ i, (if oth (Surface.NI K o' C v f) i = 1 then (1 : ℤ) else 0) := fun f _ =>
    tableFb (Surface.Neg o' C v f) (Surface.NI K o' C v f) fun _ h => h.2
  have h1 := sum_le_sum h0
  have p1 : ∀ f (σ : Equiv.Perm (Fin 4)) i, Surface.NI K o' C v (f ∘ σ) i ↔ Surface.NI K o' C v f (σ i) := fun f σ i =>
    Surface.NI_perm o' C f σ i
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    Surface.sum_index Surface.newFlags_closed (fun f i => if Surface.NI K o' C v f i then (1 : ℤ) else 0)
      (fun f σ i => by simp only [p1]),
    Surface.sum_index Surface.newFlags_closed (fun f i => if oth (Surface.NI K o' C v f) i = 1 then (1 : ℤ) else 0)
      (fun f σ i => by simp only [Surface.oth_flag p1]), neg_inner hX h5 h6 hv T hall] at h1
  have c := new_card hX h5 h6 hv hall
  change _ = 24 * ((mAt X hX h5 v : ℤ) + _ - 3) at c
  rw [c] at h1
  change 6 * Wsum X hX h5 h6 C v hv ≤ _ at h1
  have h2 : 6 * ((X.filter fun u => (EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4) ∧ newAt X v u = 0).card : ℤ)
      ≤ ∑ f ∈ holeF X hX h5 h6 v hv, (if oth (Surface.NI K o' C v f) 0 = 1 then (1 : ℤ) else 0) := by
    rw [by_corner, card_filter]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    by_cases hh : (EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4) ∧ newAt X v u = 0
    · rw [ite_eq_left hh, mul_one]
      refine Surface.one_fan p1 u ?_
      rw [fan_neg hX h5 h6 hv T hall hu hh.1.1, hh.1.2, hh.2]; norm_num
    · rw [ite_eq_right hh, mul_zero]
      exact sum_nonneg fun f _ => by split_ifs <;> norm_num
  have h3 := lose_few (X := X) v (fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4) (fun u => newAt X v u = 0)
    (fun u _ h => Nat.one_le_iff_ne_zero.mpr h)
  have h3' : ((X.filter fun u => EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4).card : ℤ)
    ≤ (X.filter fun u => (EdgeOf X {v, u} ∧ edgeDeg X {v, u} = 4) ∧ newAt X v u = 0).card + 2 * (newE X v).card := by
    exact_mod_cast h3
  linarith

end corner
end Shapes
