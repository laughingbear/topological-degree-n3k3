import LeanShapes.Point

/-!
# Signs of the triangles of the hole
`K` is a closed surface, `K'` the surface after the corner `v` has been removed.  `newFlags K K'` are the ordered
tetrahedra of `K'` that are not in `K` (the HOLE).  For such a flag `f` and `i = 0,1,2,3` the triangle opposite `f i` is
INNER if it does not form a tetrahedron of `K` with `v` (then both its tetrahedra lie in the hole), otherwise a border
triangle; it has a sign, taken with `v`.  An inner triangle is negative from exactly one of its two sides; the border
triangles carry the signs of the tetrahedra of `K` at `v`.
-/
open Finset TwoPolygons Function

namespace Shapes
namespace Surface
variable {α : Type*} [DecidableEq α] {K K' : Surface α}

/-- sign of the determinant of the four images -/
noncomputable def dsg (C : α → V4) (w : Fin 4 → α) : ℤ :=
  (SignType.sign (D (C (w 0)) (C (w 1)) (C (w 2)) (C (w 3))) : ℤ)

lemma sg_dsg_perm (o : Orient K) (C : α → V4) (σ : Equiv.Perm (Fin 4)) :
    ∀ f w : Fin 4 → α, sg o (f ∘ σ) * dsg C (w ∘ σ) = sg o f * dsg C w := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro f w
    fin_cases i
    · change o.sgn (f 1) (f 0) (f 2) (f 3) * (SignType.sign (D (C (w 1)) (C (w 0)) (C (w 2)) (C (w 3))) : ℤ) = _
      rw [o.swap12, D_swap12, sgn_neg]; unfold sg dsg; ring
    · change o.sgn (f 0) (f 2) (f 1) (f 3) * (SignType.sign (D (C (w 0)) (C (w 2)) (C (w 1)) (C (w 3))) : ℤ) = _
      rw [o.swap23, D_swap23, sgn_neg]; unfold sg dsg; ring
    · change o.sgn (f 0) (f 1) (f 3) (f 2) * (SignType.sign (D (C (w 0)) (C (w 1)) (C (w 3)) (C (w 2))) : ℤ) = _
      rw [o.swap34, D_swap34, sgn_neg]; unfold sg dsg; ring
  | one => intro f w; rfl
  | mul x y _ _ hx hy =>
    intro f w
    have e : ∀ g : Fin 4 → α, g ∘ ⇑(x * y) = (g ∘ x) ∘ y := fun _ => rfl
    rw [e, e, hy, hx]

lemma update_perm (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (v : α) :
    update (f ∘ σ) i v = update f (σ i) v ∘ σ := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h, update_of_ne (σ.injective.ne h)]

/-- the sign of the triangle opposite `f i`, taken with `v` -/
noncomputable def tsg (o' : Orient K') (C : α → V4) (v : α) (f : Fin 4 → α) (i : Fin 4) : ℤ :=
  sg o' f * dsg C (update f i v)

lemma tsg_perm (o' : Orient K') (C : α → V4) (v : α) (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    tsg o' C v (f ∘ σ) i = tsg o' C v f (σ i) := by
  unfold tsg; rw [update_perm, sg_dsg_perm]

/-- the triangle opposite `f i` is negative -/
def Neg (o' : Orient K') (C : α → V4) (v : α) (f : Fin 4 → α) (i : Fin 4) : Prop := tsg o' C v f i = -1

/-- the triangle opposite `f i` is an inner triangle of the hole: it forms no tetrahedron of `K` with `v` -/
def Inn (K : Surface α) (v : α) (f : Fin 4 → α) (i : Fin 4) : Prop := ¬ K.IsFlag (update f i v)

lemma Neg_perm (o' : Orient K') (C : α → V4) (v : α) (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    Neg o' C v (f ∘ σ) i ↔ Neg o' C v f (σ i) := by unfold Neg; rw [tsg_perm]

lemma isFlag_perm (K : Surface α) (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) : K.IsFlag (f ∘ σ) ↔ K.IsFlag f := by
  refine ⟨fun h => ?_, fun h => h.perm σ⟩
  have := h.perm σ.symm
  have e : (f ∘ σ) ∘ σ.symm = f := by funext i; simp
  rwa [e] at this

lemma Inn_perm (K : Surface α) (v : α) (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    Inn K v (f ∘ σ) i ↔ Inn K v f (σ i) := by unfold Inn; rw [update_perm, isFlag_perm]

open Classical in
/-- `1` if all four triangles are positive, `-1` if all are negative, `0` otherwise -/
noncomputable def ct (o' : Orient K') (C : α → V4) (v : α) (f : Fin 4 → α) : ℤ :=
  (if ∀ i, ¬ Neg o' C v f i then 1 else 0) - (if ∀ i, Neg o' C v f i then 1 else 0)

/-! ## Sums over the four triangles of all flags -/

/-- A quantity `P f i` that belongs to the corner `f i` has the same sum for all `i`. -/
lemma sum_index {S : Finset (Fin 4 → α)} (hS : ∀ f ∈ S, ∀ σ : Equiv.Perm (Fin 4), f ∘ σ ∈ S)
    (P : (Fin 4 → α) → Fin 4 → ℤ) (hP : ∀ f (σ : Equiv.Perm (Fin 4)) i, P (f ∘ σ) i = P f (σ i)) :
    ∑ f ∈ S, ∑ i, P f i = 4 * ∑ f ∈ S, P f 0 := by
  rw [sum_comm]
  have : ∀ i ∈ (univ : Finset (Fin 4)), ∑ f ∈ S, P f i = ∑ f ∈ S, P f 0 := by
    intro i _
    rw [← sum_reorder hS (Equiv.swap 0 i) fun f => P f 0]
    refine sum_congr rfl fun f _ => ?_
    rw [hP, Equiv.swap_apply_left]
  rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin]; simp

section hole
variable (o : Orient K) (o' : Orient K') {v : α}
  (H1 : ∀ f, K.IsFlag f → (∀ i, f i ≠ v) → K'.IsFlag f ∧ sg o' f = sg o f)
  (H2 : ∀ f, K'.IsFlag f → ∀ i, f i ≠ v)

lemma mem_new {f : Fin 4 → α} : f ∈ newFlags K K' ↔ K'.IsFlag f ∧ ¬ K.IsFlag f := by
  classical
  unfold newFlags; rw [mem_filter, mem_flags]

lemma upd0 (f : Fin 4 → α) (a : α) : update f 0 a = ![a, f 1, f 2, f 3] := by
  funext i; fin_cases i <;> rfl

lemma isFlag_upd0 {K : Surface α} {f : Fin 4 → α} {a : α} : K.IsFlag (update f 0 a) ↔ ({a, f 1, f 2, f 3} : Finset α) ∈ K.facets := by
  rw [upd0]; rfl

/-- the tetrahedron of `K'` on the other side of the triangle opposite `f 0` -/
noncomputable def nb (K' : Surface α) (f : Fin 4 → α) : Fin 4 → α := update f 0 (K'.opp (f 0) (f 1) (f 2) (f 3))

@[simp] lemma nb_1 (f : Fin 4 → α) : nb K' f 1 = f 1 := rfl
@[simp] lemma nb_2 (f : Fin 4 → α) : nb K' f 2 = f 2 := rfl
@[simp] lemma nb_3 (f : Fin 4 → α) : nb K' f 3 = f 3 := rfl

lemma nb_nb {f : Fin 4 → α} (h : K'.IsFlag f) : nb K' (nb K' f) = f := by
  refine flag_ext ?_ rfl rfl rfl
  change K'.opp (K'.opp (f 0) (f 1) (f 2) (f 3)) (f 1) (f 2) (f 3) = f 0
  exact opp_opp h

lemma upd_nb (f : Fin 4 → α) (a : α) : update (nb K' f) 0 a = update f 0 a := by rw [upd0, upd0]; rfl

include H1 H2

/-- A triangle of a hole tetrahedron is inner exactly if the tetrahedron on its other side lies in the hole, too. -/
lemma inn_iff {f : Fin 4 → α} (hf : f ∈ newFlags K K') : Inn K v f 0 ↔ nb K' f ∈ newFlags K K' := by
  obtain ⟨h1, h2⟩ := mem_new.mp hf
  have hg : K'.IsFlag (nb K' f) := isFlag_upd0.mpr (opp_facet h1)
  have hv := H2 f h1
  have key : ∀ h, h ≠ v → ({h, f 1, f 2, f 3} : Finset α) ∈ K.facets → ({h, f 1, f 2, f 3} : Finset α) ∈ K'.facets := by
    intro h hh hK
    have := (H1 (update f 0 h) (isFlag_upd0.mpr hK) (by
      intro i; fin_cases i
      · simpa using hh
      · exact hv 1
      · exact hv 2
      · exact hv 3)).1
    exact isFlag_upd0.mp this
  rw [mem_new, Inn]
  constructor
  · intro hi
    refine ⟨hg, fun hK => ?_⟩
    have hK := isFlag_upd0.mp hK
    set g := K'.opp (f 0) (f 1) (f 2) (f 3) with hgd
    have a1 := opp_ne hK
    have a2 := opp_facet hK
    by_cases hv' : K.opp g (f 1) (f 2) (f 3) = v
    · rw [hv'] at a2; exact hi (isFlag_upd0.mpr a2)
    · have a3 : K.opp g (f 1) (f 2) (f 3) = f 0 := (opp_unique (isFlag_upd0.mp hg) a1 (key _ hv' a2)).trans (opp_opp h1)
      rw [a3] at a2
      exact h2 a2
  · rintro ⟨_, hn⟩ hK
    have hK := isFlag_upd0.mp hK
    have a1 := opp_ne hK
    have a2 := opp_facet hK
    have a3 := key _ a1 a2
    by_cases e : K.opp v (f 1) (f 2) (f 3) = f 0
    · rw [e] at a2; exact h2 a2
    · have a4 := opp_unique h1 e a3
      rw [a4] at a2
      exact hn (isFlag_upd0.mpr a2)

omit H1 H2 in
lemma tsg_nb {C : α → V4} {f : Fin 4 → α} (h : K'.IsFlag f) : tsg o' C v (nb K' f) 0 = - tsg o' C v f 0 := by
  have := o'.flip _ _ _ _ _ (opp_ne h).symm h (opp_facet h)
  unfold tsg
  rw [upd_nb]
  change o'.sgn (K'.opp (f 0) (f 1) (f 2) (f 3)) (f 1) (f 2) (f 3) * _ = _
  rw [this]; unfold sg; ring

/-- the images of the corners of the hole are in general position with the image of `v` -/
def GenV (K' : Surface α) (C : α → V4) (v : α) : Prop :=
  ∀ f, K'.IsFlag f → D (C v) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0

omit H1 H2 in
lemma tsg_cases {C : α → V4} (g : GenV K' C v) {f : Fin 4 → α} (h : K'.IsFlag f) (i : Fin 4) :
    tsg o' C v f i = 1 ∨ tsg o' C v f i = -1 := by
  have h' := h.perm (Equiv.swap 0 i)
  have e : tsg o' C v f i = tsg o' C v (f ∘ Equiv.swap 0 i) 0 := by rw [tsg_perm, Equiv.swap_apply_left]
  rw [e]
  unfold tsg dsg
  rcases sg_sq o' h' with a | a <;> rcases sgn_cases (g _ h') with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [a, upd0]
  all_goals simp only [Matrix.cons_val]
  all_goals rw [b]
  all_goals simp

open Classical in
/-- **An inner triangle is negative from exactly one of its two sides** (with a weight that depends on `f 1`). -/
lemma inner_half {C : α → V4} (g : GenV K' C v) (r : α → ℤ) :
    2 * ∑ f ∈ newFlags K K', (if Inn K v f 0 ∧ Neg o' C v f 0 then r (f 1) else 0)
      = ∑ f ∈ newFlags K K', (if Inn K v f 0 then r (f 1) else 0) := by
  have : ∑ f ∈ (newFlags K K').filter (fun f => Inn K v f 0), r (f 1) * tsg o' C v f 0 = 0 := by
    refine sum_involution (fun f _ => nb K' f) ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨h1, _⟩ := mem_filter.mp hf
      rw [tsg_nb o' (mem_new.mp h1).1, nb_1]; ring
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
  rw [sum_filter] at this
  have key : ∑ f ∈ newFlags K K', (2 * (if Inn K v f 0 ∧ Neg o' C v f 0 then r (f 1) else 0)
      - (if Inn K v f 0 then r (f 1) else 0) + (if Inn K v f 0 then r (f 1) * tsg o' C v f 0 else 0)) = 0 := by
    refine sum_eq_zero fun f hf => ?_
    by_cases hi : Inn K v f 0
    · rcases tsg_cases o' g (mem_new.mp hf).1 0 with e | e
      · have : ¬ Neg o' C v f 0 := by unfold Neg; rw [e]; norm_num
        simp only [hi, this, and_false, ite_false, ite_true, e]; ring
      · have : Neg o' C v f 0 := e
        simp only [hi, this, and_true, ite_true, e]; ring
    · simp only [hi, false_and, ite_false]; ring
  rw [sum_add_distrib, sum_sub_distrib, this, ← mul_sum] at key
  linarith

open Classical in
/-- **The border triangles** of the hole are the triangles opposite `v` in the tetrahedra of `K` at `v`, with the
signs of these tetrahedra. -/
lemma border_sum (C : α → V4) (G : α → α → α → ℤ → ℤ) :
    ∑ f ∈ (newFlags K K').filter (fun f => ¬ Inn K v f 0), G (f 1) (f 2) (f 3) (tsg o' C v f 0)
      = ∑ f ∈ K.flags.filter (fun f => f 0 = v), G (f 1) (f 2) (f 3) (ss o C f) := by
  refine sum_bij' (fun f _ => update f 0 v)
    (fun g _ => nb K' (update g 0 (K.opp v (g 1) (g 2) (g 3)))) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨_, h2⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_flags.mpr (not_not.mp h2), by simp⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := mem_filter.mp hg
    have h1 := mem_flags.mp h1
    have h1' : ({v, g 1, g 2, g 3} : Finset α) ∈ K.facets := by rw [← h2]; exact h1
    obtain ⟨n1, n2, n3, _⟩ := facet_ne h1'
    set h := K.opp v (g 1) (g 2) (g 3) with hh
    have a1 : h ≠ v := opp_ne h1'
    have a2 : ({h, g 1, g 2, g 3} : Finset α) ∈ K.facets := opp_facet h1'
    have a3 : K'.IsFlag (update g 0 h) := (H1 (update g 0 h) (isFlag_upd0.mpr a2) (by
      intro i; fin_cases i
      · simpa using a1
      · exact n1.symm
      · exact n2.symm
      · exact n3.symm)).1
    have a4 : K'.IsFlag (nb K' (update g 0 h)) := isFlag_upd0.mpr (opp_facet a3)
    have a5 : nb K' (update g 0 h) 0 ≠ h := opp_ne a3
    have a6 := H2 _ a4 0
    refine mem_filter.mpr ⟨mem_new.mpr ⟨a4, fun hK => a5 ?_⟩, ?_⟩
    · exact opp_unique h1' a6 hK
    · unfold Inn; rw [not_not, upd_nb]
      exact isFlag_upd0.mpr h1'
  · intro f hf
    obtain ⟨h1, h2⟩ := mem_filter.mp hf
    obtain ⟨h3, h4⟩ := mem_new.mp h1
    have h2 := isFlag_upd0.mp (not_not.mp h2)
    have hv := H2 f h3
    have a1 := opp_ne h2
    have a2 := opp_facet h2
    set h := K.opp v (f 1) (f 2) (f 3) with hh
    have a3 : K'.IsFlag (update f 0 h) := (H1 (update f 0 h) (isFlag_upd0.mpr a2) (by
      intro i; fin_cases i
      · simpa using a1
      · exact hv 1
      · exact hv 2
      · exact hv 3)).1
    refine flag_ext ?_ rfl rfl rfl
    change K'.opp h (f 1) (f 2) (f 3) = f 0
    symm
    refine opp_unique (isFlag_upd0.mp a3) (fun e => h4 ?_) h3
    rw [← e] at a2; exact a2
  · intro g hg
    obtain ⟨_, h2⟩ := mem_filter.mp hg
    refine flag_ext ?_ rfl rfl rfl
    simpa using h2.symm
  · intro f hf
    obtain ⟨h1, h2⟩ := mem_filter.mp hf
    obtain ⟨h3, h4⟩ := mem_new.mp h1
    have h2 := isFlag_upd0.mp (not_not.mp h2)
    have hv := H2 f h3
    have a1 := opp_ne h2
    have a2 := opp_facet h2
    set h := K.opp v (f 1) (f 2) (f 3) with hh
    obtain ⟨a3, a4⟩ := H1 (update f 0 h) (isFlag_upd0.mpr a2) (by
      intro i; fin_cases i
      · simpa using a1
      · exact hv 1
      · exact hv 2
      · exact hv 3)
    have hne : f 0 ≠ h := fun e => h4 (by rw [← e] at a2; exact a2)
    have b1 := o'.flip _ _ _ _ _ hne h3 (isFlag_upd0.mp a3)
    have b2 := o.flip _ _ _ _ _ a1.symm h2 a2
    have a4 : o'.sgn h (f 1) (f 2) (f 3) = o.sgn h (f 1) (f 2) (f 3) := a4
    have e : sg o' f = o.sgn v (f 1) (f 2) (f 3) := by unfold sg; linarith
    change G (f 1) (f 2) (f 3) _ = G (f 1) (f 2) (f 3) _
    congr 1
    unfold tsg; rw [e]; rfl

end hole

/-! ## The number of cones at one corner -/

/-- sums over the four triangles, with the signs of the boundary -/
lemma alt_four (o' : Orient K') {S : Finset (Fin 4 → α)} (hS : ∀ f ∈ S, ∀ σ : Equiv.Perm (Fin 4), f ∘ σ ∈ S)
    (ψ : α → α → α → ℤ) (e1 : ∀ a b c, ψ b a c = - ψ a b c) (e2 : ∀ a b c, ψ a c b = - ψ a b c) :
    ∑ f ∈ S, sg o' f * (ψ (f 1) (f 2) (f 3) - ψ (f 0) (f 2) (f 3) + ψ (f 0) (f 1) (f 3) - ψ (f 0) (f 1) (f 2))
      = 4 * ∑ f ∈ S, sg o' f * ψ (f 1) (f 2) (f 3) := by
  have m1 := move1 o' hS ψ
  have m2 := move2 o' hS ψ
  have m3 := move3 o' hS ψ
  have r2 : ∑ f ∈ S, sg o' f * ψ (f 2) (f 1) (f 3) = - ∑ f ∈ S, sg o' f * ψ (f 1) (f 2) (f 3) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun f _ => by rw [e1]; ring
  have r3 : ∑ f ∈ S, sg o' f * ψ (f 3) (f 1) (f 2) = ∑ f ∈ S, sg o' f * ψ (f 1) (f 2) (f 3) :=
    sum_congr rfl fun f _ => by rw [e1, e2]; ring
  rw [r2] at m2; rw [r3] at m3
  have : ∀ f ∈ S, sg o' f * (ψ (f 1) (f 2) (f 3) - ψ (f 0) (f 2) (f 3) + ψ (f 0) (f 1) (f 3) - ψ (f 0) (f 1) (f 2))
      = sg o' f * ψ (f 1) (f 2) (f 3) - sg o' f * ψ (f 0) (f 2) (f 3) + sg o' f * ψ (f 0) (f 1) (f 3)
        - sg o' f * ψ (f 0) (f 1) (f 2) := fun f _ => by ring
  rw [sum_congr rfl this, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, m1, m2, m3]; ring

/-- **The count at one corner**, exact form: the signed number of tetrahedra at `v` whose cone modulo `v` contains `u` is
at most the sum of `ct` over the hole. -/
lemma corner_ct (o : Orient K) (o' : Orient K') {v : α}
    (H1 : ∀ f, K.IsFlag f → (∀ i, f i ≠ v) → K'.IsFlag f ∧ sg o' f = sg o f)
    (H2 : ∀ f, K'.IsFlag f → ∀ i, f i ≠ v) {C : α → V4} {u : V4}
    (g0 : ∀ f, K'.IsFlag f → D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) ≠ 0)
    (g1 : GenV K' C v)
    (g2 : ∀ f, K'.IsFlag f → D (C v) u (C (f 2)) (C (f 3)) ≠ 0) :
    4 * ∑ f ∈ K.flags.filter (fun f => f 0 = v), sg o f * phi (C v) (C (f 1)) (C (f 2)) (C (f 3)) u ≤
      ∑ f ∈ newFlags K K', ct o' C v f := by
  classical
  let φ : α → α → α → ℤ := fun a b c => phi (C v) (C a) (C b) (C c) u
  have z1 : ∀ a b : V4, D (C v) (C v) a b = 0 := fun a b => by simp only [D_eq]; ring
  have z2 : ∀ a b : V4, D (C v) a (C v) b = 0 := fun a b => by simp only [D_eq]; ring
  have z3 : ∀ a b : V4, D (C v) a b (C v) = 0 := fun a b => by simp only [D_eq]; ring
  have a1 := hole_sum o o' H1 H2 (ψ := φ) (fun a b => by simp [φ, phi, z1]) (fun a b => by simp [φ, phi, z2])
    (fun a b => by simp [φ, phi, z3])
  have c12 : ∀ a b c : V4, Cov3 (C v) b a c u ↔ Cov3 (C v) a b c u := fun a b c => by
    constructor <;> rintro ⟨ω, α, β, γ, h1, h2, h3, h⟩ <;> exact ⟨ω, β, α, γ, h2, h1, h3, by rw [h]; abel⟩
  have c23 : ∀ a b c : V4, Cov3 (C v) a c b u ↔ Cov3 (C v) a b c u := fun a b c => by
    constructor <;> rintro ⟨ω, α, β, γ, h1, h2, h3, h⟩ <;> exact ⟨ω, α, γ, β, h1, h3, h2, by rw [h]; abel⟩
  have p12 : ∀ a b c, φ b a c = - φ a b c := fun a b c => by
    simp only [φ, phi]; rw [D_swap23, sgn_neg]; simp only [c12]; ring
  have p23 : ∀ a b c, φ a c b = - φ a b c := fun a b c => by
    simp only [φ, phi]; rw [D_swap34, sgn_neg]; simp only [c23]; ring
  change 4 * ∑ f ∈ K.flags.filter (fun f => f 0 = v), sg o f * φ (f 1) (f 2) (f 3) ≤ _
  rw [a1, ← alt_four o' newFlags_closed φ p12 p23]
  refine sum_le_sum fun f hf => ?_
  have hf' := (mem_new.mp hf).1
  have p01 := g1 _ (hf'.perm (Equiv.swap 0 1))
  have p02 := g1 _ (hf'.perm (Equiv.swap 0 2))
  have p03 := g1 _ (hf'.perm (Equiv.swap 0 3))
  change D (C v) (C (f 0)) (C (f 2)) (C (f 3)) ≠ 0 at p01
  change D (C v) (C (f 1)) (C (f 0)) (C (f 3)) ≠ 0 at p02
  change D (C v) (C (f 1)) (C (f 2)) (C (f 0)) ≠ 0 at p03
  have p02' : D (C v) (C (f 0)) (C (f 1)) (C (f 3)) ≠ 0 := by
    rw [D_swap23] at p02; exact neg_ne_zero.mp p02
  have p03' : D (C v) (C (f 0)) (C (f 1)) (C (f 2)) ≠ 0 := by
    rw [D_swap34, D_swap23, neg_neg] at p03; exact p03
  have two : ∀ i j, i ≠ j → D (C v) u (C (f i)) (C (f j)) ≠ 0 := by
    intro i j hij
    have ex : ∃ σ : Equiv.Perm (Fin 4), σ 2 = i ∧ σ 3 = j := by revert i j; decide
    obtain ⟨σ, rfl, rfl⟩ := ex
    exact g2 _ (hf'.perm σ)
  have key := tri4 (g0 f hf') (g1 f hf') p01 p02' p03' (two _ _ (by decide)) (two _ _ (by decide)) (two _ _ (by decide))
    (two _ _ (by decide)) (two _ _ (by decide)) (two _ _ (by decide)) (sg_sq o' hf')
  change 6 * (sg o' f * (φ (f 1) (f 2) (f 3) - φ (f 0) (f 2) (f 3) + φ (f 0) (f 1) (f 3) - φ (f 0) (f 1) (f 2))) ≤ _ at key
  -- the four signs
  have t0 : tsg o' C v f 0 = sg o' f * (SignType.sign (D (C v) (C (f 1)) (C (f 2)) (C (f 3))) : ℤ) := rfl
  have t1 : tsg o' C v f 1 = - (sg o' f * (SignType.sign (D (C v) (C (f 0)) (C (f 2)) (C (f 3))) : ℤ)) := by
    change sg o' f * (SignType.sign (D (C (f 0)) (C v) (C (f 2)) (C (f 3))) : ℤ) = _
    rw [D_swap12, sgn_neg]; ring
  have t2 : tsg o' C v f 2 = sg o' f * (SignType.sign (D (C v) (C (f 0)) (C (f 1)) (C (f 3))) : ℤ) := by
    change sg o' f * (SignType.sign (D (C (f 0)) (C (f 1)) (C v) (C (f 3))) : ℤ) = _
    rw [D_swap23, D_swap12, neg_neg]
  have t3 : tsg o' C v f 3 = - (sg o' f * (SignType.sign (D (C v) (C (f 0)) (C (f 1)) (C (f 2))) : ℤ)) := by
    change sg o' f * (SignType.sign (D (C (f 0)) (C (f 1)) (C (f 2)) (C v)) : ℤ) = _
    rw [D_swap34, D_swap23, D_swap12, neg_neg, sgn_neg]; ring
  have key : 6 * (sg o' f * (φ (f 1) (f 2) (f 3) - φ (f 0) (f 2) (f 3) + φ (f 0) (f 1) (f 3) - φ (f 0) (f 1) (f 2))) ≤
      2 + (tsg o' C v f 0 + tsg o' C v f 1 + tsg o' C v f 2 + tsg o' C v f 3) := by
    rw [t0, t1, t2, t3]; linarith
  generalize sg o' f * (φ (f 1) (f 2) (f 3) - φ (f 0) (f 2) (f 3) + φ (f 0) (f 1) (f 3) - φ (f 0) (f 1) (f 2)) = c at *
  unfold ct
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Neg]
  change c ≤ (if ¬ tsg o' C v f 0 = -1 ∧ ¬ tsg o' C v f 1 = -1 ∧ ¬ tsg o' C v f 2 = -1 ∧ ¬ tsg o' C v f 3 = -1 ∧ True then 1 else 0)
    - (if tsg o' C v f 0 = -1 ∧ tsg o' C v f 1 = -1 ∧ tsg o' C v f 2 = -1 ∧ tsg o' C v f 3 = -1 ∧ True then 1 else 0)
  clear t0 t1 t2 t3
  rcases tsg_cases o' g1 hf' 0 with e0 | e0 <;> rcases tsg_cases o' g1 hf' 1 with e1 | e1 <;>
    rcases tsg_cases o' g1 hf' 2 with e2 | e2 <;> rcases tsg_cases o' g1 hf' 3 with e3 | e3 <;>
    rw [e0, e1, e2, e3] at key ⊢ <;> norm_num at key ⊢ <;> omega

end Surface
end Shapes
