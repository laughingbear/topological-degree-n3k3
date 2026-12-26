import StraightSph.Final
open Finset TwoPolygons Straight
namespace B361
variable {K : Finset (Finset V4)}

theorem nonempty (h : StraightSphere K) : K.Nonempty := by
  obtain ⟨T, hT, _⟩ := h.cover 0; exact ⟨T, hT⟩

theorem zero_not (h : StraightSphere K) : (0 : V4) ∉ corners K := by
  intro h0
  obtain ⟨T, hT, h0⟩ := mem_biUnion.mp h0
  exact (h.indep T hT).ne_zero (i := (0 : V4)) (by exact_mod_cast h0) rfl

/-- all faces (not only the tetrahedra) meet in the common face -/
theorem faces (h : StraightSphere K) {T T' F F' : Finset V4} (hT : T ∈ K) (hT' : T' ∈ K) (hF : F ⊆ T) (hF' : F' ⊆ T') :
    cone F ∩ cone F' = cone (F ∩ F') := by
  classical
  refine Set.Subset.antisymm ?_ (Set.subset_inter (cone_mono inter_subset_left) (cone_mono inter_subset_right))
  rintro v ⟨h1, h2⟩
  have h3 : v ∈ cone (T ∩ T') := by rw [← h.face T hT T' hT']; exact ⟨cone_mono hF h1, cone_mono hF' h2⟩
  obtain ⟨a, a0, ea⟩ := h1
  obtain ⟨b, b0, eb⟩ := h2
  obtain ⟨c, c0, ec⟩ := h3
  have ext : ∀ {S U : Finset V4} (g : V4 → ℝ), S ⊆ U → ∑ x ∈ S, g x • x = ∑ x ∈ U, (if x ∈ S then g x else 0) • x := by
    intro S U g hs
    rw [← sum_subset hs fun x _ hx => by rw [ite_eq_right hx, zero_smul]]
    exact sum_congr rfl fun x hx => by rw [ite_eq_left hx]
  have k1 := ind_uniq (h.indep T hT) ((ext a hF).symm.trans (ea.symm.trans (ec.trans (ext c inter_subset_left))))
  have k2 := ind_uniq (h.indep T' hT') ((ext b hF').symm.trans (eb.symm.trans (ec.trans (ext c inter_subset_right))))
  refine cone_drop inter_subset_left a (fun x _ => a0 x) (fun x hx hn => ?_) ea
  have hn' : x ∉ F' := fun q => hn (mem_inter.mpr ⟨hx, q⟩)
  have e1 := k1 x (hF hx)
  rw [ite_eq_left hx] at e1
  by_cases hxT : x ∈ T'
  · have e2 := k2 x hxT
    rw [ite_eq_right hn'] at e2
    rw [e1, ← e2]
  · rw [e1, ite_eq_right fun q => hxT (mem_inter.mp q).2]

/-- different corners lie on different rays -/
theorem rays (h : StraightSphere K) {a b : V4} (ha : a ∈ corners K) (hb : b ∈ corners K) {r : ℝ} (hr : 0 < r) (e : b = r • a) : a = b := by
  classical
  obtain ⟨T, hT, ha'⟩ := mem_biUnion.mp ha
  obtain ⟨T', hT', hb'⟩ := mem_biUnion.mp hb
  by_contra hne
  have f := faces h hT hT' (singleton_subset_iff.mpr ha') (singleton_subset_iff.mpr hb')
  have : b ∈ cone ({a} : Finset V4) ∩ cone ({b} : Finset V4) := ⟨⟨fun _ => r, fun _ => hr.le, by simp [e]⟩, ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  rw [f, inter_singleton_of_notMem (by simpa using Ne.symm hne)] at this
  obtain ⟨c, _, ec⟩ := this
  simp at ec
  exact zero_not h (ec ▸ hb)

/-- every corner of a type is used and the picture has exactly `n` corners -/
theorem type_corners {n : ℕ} {A : Finset (Finset (Fin n))} (h : IsStraightType n A) :
    ∃ K, StraightSphere K ∧ (corners K).card = n := by
  classical
  obtain ⟨x, hx, h1, h2⟩ := h
  refine ⟨_, h1, ?_⟩
  have : corners (A.image fun T => T.image x) = (corners A).image x := by
    ext v; simp only [corners, mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, hv⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact ⟨i, ⟨T, hT, hi⟩, rfl⟩
    · rintro ⟨i, ⟨T, hT, hi⟩, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, mem_image_of_mem _ hi⟩
  rw [this, h2, card_image_of_injective _ hx, card_univ, Fintype.card_fin]

/-- Theorem 1 with the page's own number -/
example (m : ℕ) : (3 * m) ^ 2 / 18 = m ^ 2 / 2 := by
  rw [show (3 * m) ^ 2 = 9 * m ^ 2 by ring, show 18 = 9 * 2 by rfl, Nat.mul_div_mul_left _ _ (by norm_num)]
end B361
#print axioms B361.faces
#print axioms B361.rays
#print axioms B361.type_corners
#print axioms Straight.p822
#check (Straight.p822 : Straight.Theorem1 ∧ Straight.Theorem1all ∧ Straight.Theorem2)
#print Straight.StraightSphere
#print TwoPolygons.V4
set_option pp.funBinderTypes true
set_option pp.numericTypes true
#print Straight.cone
#print Straight.EdgeDisjTris
#print Straight.corners
#print Straight.Theorem1
#print Straight.Theorem1all
#print Straight.IsStraightType
#print Straight.SameType
#print Straight.Theorem2
set_option pp.explicit true in
#print Straight.Theorem2
