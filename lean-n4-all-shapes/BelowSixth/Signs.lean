import BelowSixth.Statement

/-!
# P707, step 2, part 1: signs of a tetrahedron seen from a fifth corner; the relation between five image vectors
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

lemma perm4 {α β : Type*} (G : (Fin 4 → α) → β)
    (h0 : ∀ v, G (v ∘ Equiv.swap 0 1) = G v) (h1 : ∀ v, G (v ∘ Equiv.swap 1 2) = G v)
    (h2 : ∀ v, G (v ∘ Equiv.swap 2 3) = G v) (σ : Equiv.Perm (Fin 4)) : ∀ v, G (v ∘ σ) = G v := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro v
    fin_cases i
    exacts [h0 v, h1 v, h2 v]
  | one => intro v; rfl
  | mul x y _ _ hx hy =>
    intro v
    have : v ∘ ⇑(x * y) = (v ∘ x) ∘ y := rfl
    rw [this, hy, hx]

/-- some order of the four corners of `T` -/
noncomputable def en (T : Finset V5) : Fin 4 → V5 :=
  if h : T.card = 4 then fun i => ((T.equivFinOfCardEq h).symm i : V5) else fun _ => 0

lemma en_inj {T : Finset V5} (h : T.card = 4) : Function.Injective (en T) := by
  unfold en; rw [dif_pos h]
  exact Subtype.val_injective.comp (T.equivFinOfCardEq h).symm.injective

lemma en_img {T : Finset V5} (h : T.card = 4) : univ.image (en T) = T := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    unfold en; rw [dif_pos h]; exact ((T.equivFinOfCardEq h).symm i).2
  · rw [card_image_of_injective _ (en_inj h), card_univ, Fintype.card_fin, h]

lemma en_mem {T : Finset V5} (h : T.card = 4) (i : Fin 4) : en T i ∈ T := by
  have : en T i ∈ univ.image (en T) := mem_image_of_mem _ (mem_univ _)
  rwa [en_img h] at this

lemma en_ex {T : Finset V5} (h : T.card = 4) {x : V5} (hx : x ∈ T) : ∃ i, en T i = x := by
  rw [← en_img h] at hx; obtain ⟨i, _, e⟩ := mem_image.mp hx; exact ⟨i, e⟩

/-- determinant of five vectors of 5-space -/
noncomputable def d5 (a b c d x : V5) : ℝ := D5 ![a, b, c, d, x]

lemma d5_sw1 (a b c d x : V5) : d5 b a c d x = - d5 a b c d x := by
  have := D5_swap ![a, b, c, d, x] (show (0 : Fin 5) ≠ 1 by decide)
  have e : (![a, b, c, d, x] ∘ Equiv.swap 0 1) = ![b, a, c, d, x] := by funext i; fin_cases i <;> rfl
  rw [e] at this; unfold d5; exact this
lemma d5_sw2 (a b c d x : V5) : d5 a c b d x = - d5 a b c d x := by
  have := D5_swap ![a, b, c, d, x] (show (1 : Fin 5) ≠ 2 by decide)
  have e : (![a, b, c, d, x] ∘ Equiv.swap 1 2) = ![a, c, b, d, x] := by funext i; fin_cases i <;> rfl
  rw [e] at this; unfold d5; exact this
lemma d5_sw3 (a b c d x : V5) : d5 a b d c x = - d5 a b c d x := by
  have := D5_swap ![a, b, c, d, x] (show (2 : Fin 5) ≠ 3 by decide)
  have e : (![a, b, c, d, x] ∘ Equiv.swap 2 3) = ![a, b, d, c, x] := by funext i; fin_cases i <;> rfl
  rw [e] at this; unfold d5; exact this
lemma d5_sw4 (a b c d x : V5) : d5 a b c x d = - d5 a b c d x := by
  have := D5_swap ![a, b, c, d, x] (show (3 : Fin 5) ≠ 4 by decide)
  have e : (![a, b, c, d, x] ∘ Equiv.swap 3 4) = ![a, b, c, x, d] := by funext i; fin_cases i <;> rfl
  rw [e] at this; unfold d5; exact this

/-- `det(corners of T, x)` as a linear function of `x` -/
noncomputable def dL (T : Finset V5) : V5 →ₗ[ℝ] ℝ := D5lin (en T 0) (en T 1) (en T 2) (en T 3)

lemma dL_eq (T : Finset V5) (x : V5) : dL T x = d5 (en T 0) (en T 1) (en T 2) (en T 3) x := by
  unfold dL d5; exact D5lin_apply _ _ _ _ _

/-- determinant of the four image vectors (same order) -/
noncomputable def d4 (C : V5 → V4) (T : Finset V5) : ℝ := D (C (en T 0)) (C (en T 1)) (C (en T 2)) (C (en T 3))

/-- the number whose sign is the sign of `T` as a face of `T + x` -/
noncomputable def lam (C : V5 → V4) (T : Finset V5) (x : V5) : ℝ := dL T x * d4 C T

attribute [irreducible] d5 dL

lemma ex_perm {T : Finset V5} (h : T.card = 4) {f : Fin 4 → V5} (hf : Function.Injective f) (e : univ.image f = T) :
    ∃ σ : Equiv.Perm (Fin 4), f = en T ∘ σ := by
  have m : ∀ i, f i ∈ T := fun i => by rw [← e]; exact mem_image_of_mem _ (mem_univ _)
  choose g hg using fun i => en_ex h (m i)
  have gi : Function.Injective g := fun i j hij => hf (by rw [← hg i, ← hg j, hij])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi), by funext i; exact (hg i).symm⟩

/-- `lam` may be computed with the corners in any order -/
lemma lam_eq {C : V5 → V4} {T : Finset V5} (h : T.card = 4) {f : Fin 4 → V5} (hf : Function.Injective f)
    (e : univ.image f = T) (x : V5) :
    lam C T x = d5 (f 0) (f 1) (f 2) (f 3) x * D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)) := by
  obtain ⟨σ, rfl⟩ := ex_perm h hf e
  have := perm4 (fun f : Fin 4 → V5 => d5 (f 0) (f 1) (f 2) (f 3) x * D (C (f 0)) (C (f 1)) (C (f 2)) (C (f 3)))
    (fun v => by
      change d5 (v 1) (v 0) (v 2) (v 3) x * D (C (v 1)) (C (v 0)) (C (v 2)) (C (v 3)) = _
      rw [d5_sw1, D_swap12]; ring)
    (fun v => by
      change d5 (v 0) (v 2) (v 1) (v 3) x * D (C (v 0)) (C (v 2)) (C (v 1)) (C (v 3)) = _
      rw [d5_sw2, D_swap23]; ring)
    (fun v => by
      change d5 (v 0) (v 1) (v 3) (v 2) x * D (C (v 0)) (C (v 1)) (C (v 3)) (C (v 2)) = _
      rw [d5_sw3, D_swap34]; ring) σ (en T)
  rw [lam, dL_eq]; exact this.symm

lemma img4 {a b c d : V5} : univ.image ![a, b, c, d] = ({a, b, c, d} : Finset V5) := by
  ext x; simp [Fin.exists_fin_succ, eq_comm]

lemma inj4 {a b c d : V5} (h : ({a, b, c, d} : Finset V5).card = 4) : Function.Injective ![a, b, c, d] := by
  have : (univ.image ![a, b, c, d]).card = (univ : Finset (Fin 4)).card := by rw [img4, h]; rfl
  exact fun i j e => card_image_iff.mp this (mem_coe.mpr (mem_univ _)) (mem_coe.mpr (mem_univ _)) e

lemma pos_iff {C : V5 → V4} {T : Finset V5} (h : T.card = 4) (x : V5) : Pos C T x ↔ 0 < lam C T x := by
  constructor
  · rintro ⟨a, b, c, d, rfl, hp⟩
    rw [lam_eq h (inj4 h) img4]
    unfold d5; exact hp
  · intro hp
    rw [lam, dL_eq] at hp; unfold d5 at hp
    refine ⟨en T 0, en T 1, en T 2, en T 3, ?_, hp⟩
    rw [Surface.cs_eq_image, en_img h]

lemma dL_zero {T : Finset V5} (h : T.card = 4) {x : V5} (hx : x ∈ T) : dL T x = 0 := by
  obtain ⟨i, rfl⟩ := en_ex h hx
  rw [dL_eq]; unfold d5
  fin_cases i
  · exact D5.map_eq_zero_of_eq _ (i := 0) (j := 4) rfl (by decide)
  · exact D5.map_eq_zero_of_eq _ (i := 1) (j := 4) rfl (by decide)
  · exact D5.map_eq_zero_of_eq _ (i := 2) (j := 4) rfl (by decide)
  · exact D5.map_eq_zero_of_eq _ (i := 3) (j := 4) rfl (by decide)

lemma dL_ne {X T : Finset V5} (hX : Config X) (hT : T ⊆ X) (h : T.card = 4) {x : V5} (hx : x ∈ X) (hxT : x ∉ T) :
    dL T x ≠ 0 := by
  rw [dL_eq]; unfold d5
  refine D5_ne_zero hX (v := ![en T 0, en T 1, en T 2, en T 3, x]) ?_ ?_
  · intro i j e
    have ne : ∀ k, en T k ≠ x := fun k hk => hxT (hk ▸ en_mem h k)
    have inj := en_inj h
    fin_cases i <;> fin_cases j <;> simp at e <;>
      first | rfl | exact absurd e (ne _) | exact absurd e.symm (ne _) | exact absurd (inj e) (by decide)
  · intro i
    fin_cases i
    exacts [hT (en_mem h _), hT (en_mem h _), hT (en_mem h _), hT (en_mem h _), hx]

/-- two linear functions that vanish on `T` are proportional -/
lemma dL_prop {X T : Finset V5} (hX : Config X) (hT : T ⊆ X) (h : T.card = 4) {x : V5} (hx : x ∈ X) (hxT : x ∉ T)
    {y : V5 →ₗ[ℝ] ℝ} (hy : ∀ t ∈ T, y t = 0) (z : V5) : y z * dL T x = y x * dL T z := by
  have hne := dL_ne hX hT h hx hxT
  have := hX.form_ext (S := insert x T) (insert_subset hx hT) (by rw [card_insert_of_notMem hxT, h])
    (y := y - (y x / dL T x) • dL T) (by
      intro w hw
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hw with rfl | hw
      · rw [div_mul_cancel₀ _ hne, sub_self]
      · rw [hy w hw, dL_zero h hw]; ring)
  have := congrArg (fun l : V5 →ₗ[ℝ] ℝ => l z) this
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
  field_simp at this
  linarith

/-- **The relation between five image vectors**: the coefficients are the numbers `lam`. -/
lemma dep {C : V5 → V4} {S : Finset V5} (h : S.card = 5) : ∑ i ∈ S, lam C (S.erase i) i • C i = 0 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Fin 5 → V5, Function.Injective w ∧ univ.image w = S :=
    ⟨fun i => ((S.equivFinOfCardEq h).symm i : V5), Subtype.val_injective.comp (S.equivFinOfCardEq h).symm.injective, by
      apply eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact ((S.equivFinOfCardEq h).symm i).2
      · have := card_image_of_injective univ (f := fun i => ((S.equivFinOfCardEq h).symm i : V5))
          (Subtype.val_injective.comp (S.equivFinOfCardEq h).symm.injective)
        rw [this, card_univ, Fintype.card_fin, h]⟩
  obtain ⟨wi, rfl⟩ := hw
  rw [sum_image fun a _ b _ e => wi e]
  have key : ∀ (i : Fin 5) (f : Fin 4 → Fin 5), Function.Injective f → (∀ k, f k ≠ i) →
      lam C ((univ.image w).erase (w i)) (w i) = d5 (w (f 0)) (w (f 1)) (w (f 2)) (w (f 3)) (w i) *
        D (C (w (f 0))) (C (w (f 1))) (C (w (f 2))) (C (w (f 3))) := by
    intro i f hf hi
    have c4 : ((univ.image w).erase (w i)).card = 4 := by
      rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)), h]
    refine lam_eq c4 (f := w ∘ f) (wi.comp hf) ?_ _
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, _, rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨fun e => hi k (wi e), mem_image_of_mem _ (mem_univ _)⟩
    · rw [c4, card_image_of_injective _ (wi.comp hf)]; simp
  have p3 : d5 (w 0) (w 1) (w 2) (w 4) (w 3) = - d5 (w 0) (w 1) (w 2) (w 3) (w 4) := d5_sw4 _ _ _ _ _
  have p2 : d5 (w 0) (w 1) (w 3) (w 4) (w 2) = d5 (w 0) (w 1) (w 2) (w 3) (w 4) := by
    rw [d5_sw4, d5_sw3]; ring
  have p1 : d5 (w 0) (w 2) (w 3) (w 4) (w 1) = - d5 (w 0) (w 1) (w 2) (w 3) (w 4) := by
    rw [d5_sw4, d5_sw3, d5_sw2]; ring
  have p0 : d5 (w 1) (w 2) (w 3) (w 4) (w 0) = d5 (w 0) (w 1) (w 2) (w 3) (w 4) := by
    rw [d5_sw4, d5_sw3, d5_sw2, d5_sw1]; ring
  rw [Fin.sum_univ_five, key 0 ![1, 2, 3, 4] (by decide) (by decide), key 1 ![0, 2, 3, 4] (by decide) (by decide),
    key 2 ![0, 1, 3, 4] (by decide) (by decide), key 3 ![0, 1, 2, 4] (by decide) (by decide),
    key 4 ![0, 1, 2, 3] (by decide) (by decide)]
  simp only [Matrix.cons_val]
  rw [p0, p1, p2, p3]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, D_eq]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

end Shapes.P707
