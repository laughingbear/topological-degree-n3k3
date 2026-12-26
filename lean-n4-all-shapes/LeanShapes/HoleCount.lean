import LeanShapes.HoleTables
import LeanShapes.HoleSigns
import LeanShapes.Hole

/-!
# Counting ordered tetrahedra of the hole at a corner, and the inner triangles there
-/
open Finset TwoPolygons Function

namespace Shapes

namespace Surface
variable {α : Type*} [DecidableEq α] {K K' : Surface α}

/-! ## Counting flags with a given first corner -/

/-- A sum over ordered tetrahedra with the first corner `u`, of a quantity that does not depend on the order of the other
three corners, is divisible by 6. -/
lemma six_dvd {S : Finset (Fin 4 → α)} (hS : ∀ f ∈ S, ∀ σ : Equiv.Perm (Fin 4), f ∘ σ ∈ S)
    (hi : ∀ f ∈ S, Injective f) (u : α) (G : (Fin 4 → α) → ℤ)
    (hG : ∀ f (σ : Equiv.Perm (Fin 4)), σ 0 = 0 → G (f ∘ σ) = G f) :
    (6 : ℤ) ∣ ∑ f ∈ S, (if f 0 = u then G f else 0) := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := S.image cs) (g := cs) fun f hf => mem_image_of_mem _ hf]
  refine dvd_sum fun t ht => ?_
  obtain ⟨f0, hf0, rfl⟩ := mem_image.mp ht
  by_cases hu : ∃ i, f0 i = u
  · obtain ⟨i, hi0⟩ := hu
    set f1 := f0 ∘ Equiv.swap 0 i with hf1
    have h1 : f1 ∈ S := hS _ hf0 _
    have h10 : f1 0 = u := by rw [hf1, comp_apply, Equiv.swap_apply_left, hi0]
    have hinj := hi _ h1
    have hcs : cs f1 = cs f0 := cs_perm _ _
    have e : S.filter (fun f => cs f = cs f0) = univ.image fun σ : Equiv.Perm (Fin 4) => f1 ∘ σ := by
      ext f
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨a, b⟩
        obtain ⟨σ, hσ⟩ := flag_perm hinj (hi _ a) (b.trans hcs.symm)
        exact ⟨σ, mem_univ _, hσ.symm⟩
      · rintro ⟨σ, _, rfl⟩
        exact ⟨hS _ h1 _, (cs_perm _ _).trans hcs⟩
    rw [e, sum_image fun σ _ τ _ e => comp_inj hinj e]
    have : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin 4))), (if (f1 ∘ σ) 0 = u then G (f1 ∘ σ) else 0)
        = (if σ 0 = 0 then 1 else 0) * G f1 := by
      intro σ _
      by_cases h : σ 0 = 0
      · rw [ite_eq_left h, hG _ _ h, one_mul, ite_eq_left]; rw [comp_apply, h, h10]
      · rw [ite_eq_right h, zero_mul, ite_eq_right]
        intro h'; rw [comp_apply, ← h10] at h'; exact h (hinj h')
    rw [sum_congr rfl this, ← sum_mul]
    have c : ∑ σ : Equiv.Perm (Fin 4), (if σ 0 = 0 then (1 : ℤ) else 0) = 6 := by decide +kernel
    rw [c]; exact dvd_mul_right _ _
  · rw [sum_eq_zero]; · exact dvd_zero _
    intro f hf
    obtain ⟨a, b⟩ := mem_filter.mp hf
    obtain ⟨σ, rfl⟩ := flag_perm (hi _ hf0) (hi _ a) b
    exact ite_eq_right fun h => hu ⟨_, h⟩

/-- Each tetrahedron with the corner `u` has 6 orders that begin with `u`. -/
lemma flags_at (K : Surface α) (p : Finset α → Prop) [DecidablePred p] (u : α) :
    ∑ f ∈ K.flags.filter (fun f => p (cs f)), (if f 0 = u then (1 : ℤ) else 0)
      = 6 * (K.facets.filter fun t => p t ∧ u ∈ t).card := by
  classical
  set S := K.flags.filter fun f => p (cs f) with hS
  have hc : ∀ f ∈ S, ∀ σ : Equiv.Perm (Fin 4), f ∘ σ ∈ S := fun f hf σ => by
    obtain ⟨a, b⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨flags_closed _ a _, by rw [cs_perm]; exact b⟩
  have h := sum_index hc (fun f i => if f i = u then (1 : ℤ) else 0) fun f σ i => rfl
  have e : ∀ f ∈ S, ∑ i, (if f i = u then (1 : ℤ) else 0) = if u ∈ cs f then 1 else 0 := by
    intro f hf
    have hinj := (mem_flags.mp (mem_filter.mp hf).1).inj
    by_cases hu : ∃ i, f i = u
    · obtain ⟨i, rfl⟩ := hu
      have : f i ∈ cs f := by rw [cs, cs_eq_image]; exact mem_image_of_mem _ (mem_univ _)
      rw [ite_eq_left this, sum_eq_single i]
      · simp
      · intro j _ hj; exact ite_eq_right fun h => hj (hinj h)
      · intro h; exact absurd (mem_univ _) h
    · have : u ∉ cs f := by
        rw [cs, cs_eq_image, mem_image]; rintro ⟨i, _, h⟩; exact hu ⟨i, h⟩
      rw [ite_eq_right this, sum_eq_zero]
      intro i _; exact ite_eq_right fun h => hu ⟨i, h⟩
  rw [sum_congr rfl e, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, hS, filter_filter] at h
  have h2 := card_flags_filter K (fun t => p t ∧ u ∈ t)
  rw [h2] at h
  linarith

/-- Each tetrahedron with the edge `u w` has 2 orders that begin with `u, w`. -/
lemma flags_at2 (K : Surface α) {u w : α} (huw : u ≠ w) :
    ∑ f ∈ K.flags, (if f 0 = u ∧ f 1 = w then (1 : ℤ) else 0) = 2 * K.deg {u, w} := by
  classical
  have cnt : ∀ i j : Fin 4, i ≠ j → ∑ σ : Equiv.Perm (Fin 4), (if σ 0 = i ∧ σ 1 = j then (1 : ℤ) else 0) = 2 := by
    decide +kernel
  set X := ∑ f ∈ K.flags, (if f 0 = u ∧ f 1 = w then (1 : ℤ) else 0) with hX
  have h1 : ∑ σ : Equiv.Perm (Fin 4), ∑ f ∈ K.flags, (if f (σ 0) = u ∧ f (σ 1) = w then (1 : ℤ) else 0) = 24 * X := by
    have : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin 4))),
        ∑ f ∈ K.flags, (if f (σ 0) = u ∧ f (σ 1) = w then (1 : ℤ) else 0) = X := fun σ _ =>
      sum_reorder flags_closed σ fun f => if f 0 = u ∧ f 1 = w then (1 : ℤ) else 0
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_perm]; simp [Nat.factorial]
  have h2 : ∀ f ∈ K.flags, ∑ σ : Equiv.Perm (Fin 4), (if f (σ 0) = u ∧ f (σ 1) = w then (1 : ℤ) else 0)
      = if {u, w} ⊆ cs f then 2 else 0 := by
    intro f hf
    have hinj := (mem_flags.mp hf).inj
    by_cases h : {u, w} ⊆ cs f
    · rw [ite_eq_left h]
      have hu : u ∈ univ.image f := by rw [← cs_eq_image]; exact h (by simp)
      have hw : w ∈ univ.image f := by rw [← cs_eq_image]; exact h (by simp)
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := mem_image.mp hw
      have hij : i ≠ j := fun e => huw (by rw [e])
      simp only [hinj.eq_iff]
      exact cnt i j hij
    · rw [ite_eq_right h, sum_eq_zero]
      intro σ _
      refine ite_eq_right fun e => h ?_
      rw [cs, cs_eq_image]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [← e.1]; exact mem_image_of_mem _ (mem_univ _)
      · rw [mem_singleton.mp hx, ← e.2]; exact mem_image_of_mem _ (mem_univ _)
  rw [sum_comm, sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul] at h1
  have h3 := card_flags_filter K (fun t => {u, w} ⊆ t)
  rw [h3] at h1
  change 24 * ((K.deg {u, w} : ℕ) : ℤ) * 2 = _ at h1
  linarith

/-! ## Inner triangles of the hole at the corner `u` -/

section fan
variable (o : Orient K) (o' : Orient K') {v : α}
  (H1 : ∀ f, K.IsFlag f → (∀ i, f i ≠ v) → K'.IsFlag f ∧ sg o' f = sg o f)
  (H2 : ∀ f, K'.IsFlag f → ∀ i, f i ≠ v)

lemma new_inj : ∀ f ∈ newFlags K K', Injective f := fun _ hf => (mem_new.mp hf).1.inj

/-- negative inner triangles -/
def NI (K : Surface α) (o' : Orient K') (C : α → V4) (v : α) (f : Fin 4 → α) (i : Fin 4) : Prop :=
  Inn K v f i ∧ Neg o' C v f i

lemma NI_perm (C : α → V4) (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    NI K o' C v (f ∘ σ) i ↔ NI K o' C v f (σ i) := by unfold NI; rw [Inn_perm, Neg_perm]

/-- the number of triangles at the corner `f i` with a property that belongs to the triangles -/
lemma oth_flag {M : (Fin 4 → α) → Fin 4 → Prop} (hM : ∀ f (σ : Equiv.Perm (Fin 4)) i, M (f ∘ σ) i ↔ M f (σ i))
    (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : oth (M (f ∘ σ)) i = oth (M f) (σ i) := by
  rw [← oth_perm]; congr 1; funext j; exact propext (hM f σ j)

open Classical in
/-- the three triangles at the first corner contribute equally -/
lemma sum_oth {M : (Fin 4 → α) → Fin 4 → Prop} (hM : ∀ f (σ : Equiv.Perm (Fin 4)) i, M (f ∘ σ) i ↔ M f (σ i)) (u : α) :
    ∑ f ∈ newFlags K K', (if f 0 = u then (oth (M f) 0 : ℤ) else 0)
      = 3 * ∑ f ∈ newFlags K K', (if f 0 = u ∧ M f 1 then 1 else 0) := by
  have r2 : ∑ f ∈ newFlags K K', (if f 0 = u ∧ M f 2 then (1 : ℤ) else 0)
      = ∑ f ∈ newFlags K K', (if f 0 = u ∧ M f 1 then 1 else 0) := by
    rw [← sum_reorder newFlags_closed (Equiv.swap 1 2) fun f => if f 0 = u ∧ M f 1 then (1 : ℤ) else 0]
    refine sum_congr rfl fun f _ => ?_
    simp only [hM]; rfl
  have r3 : ∑ f ∈ newFlags K K', (if f 0 = u ∧ M f 3 then (1 : ℤ) else 0)
      = ∑ f ∈ newFlags K K', (if f 0 = u ∧ M f 1 then 1 else 0) := by
    rw [← sum_reorder newFlags_closed (Equiv.swap 1 3) fun f => if f 0 = u ∧ M f 1 then (1 : ℤ) else 0]
    refine sum_congr rfl fun f _ => ?_
    simp only [hM]; rfl
  have : ∀ f ∈ newFlags K K', (if f 0 = u then (oth (M f) 0 : ℤ) else 0) = (if f 0 = u ∧ M f 1 then 1 else 0)
      + (if f 0 = u ∧ M f 2 then 1 else 0) + (if f 0 = u ∧ M f 3 then 1 else 0) := by
    intro f _
    rw [oth_zero_eq]
    by_cases h : f 0 = u <;> simp [h]
  rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, r2, r3]; ring

include H1 H2
open Classical in
/-- **Negative inner triangles at the corner `u` of the hole**, counted in flags: with `T` = (ordered hole tetrahedra that
begin with `u`) and `k` the degree of the edge `v u`, twice their number is `T - 2k` for each of the three places. -/
lemma fan_inner {C : α → V4} (g : GenV K' C v) {u : α} (huv : u ≠ v) :
    2 * ∑ f ∈ newFlags K K', (if f 0 = u ∧ NI K o' C v f 1 then (1 : ℤ) else 0)
      = ∑ f ∈ newFlags K K', (if f 0 = u then 1 else 0) - 2 * K.deg {v, u} := by
  have a := inner_half o o' H1 H2 g fun x => if x = u then 1 else 0
  have b := border_sum o o' H1 H2 C fun x _ _ _ => if x = u then 1 else 0
  have c : ∑ f ∈ newFlags K K', (if f 0 = u ∧ NI K o' C v f 1 then (1 : ℤ) else 0)
      = ∑ f ∈ newFlags K K', (if Inn K v f 0 ∧ Neg o' C v f 0 then (if f 1 = u then 1 else 0) else 0) := by
    rw [← sum_reorder newFlags_closed (Equiv.swap 0 1) fun f => if f 0 = u ∧ NI K o' C v f 1 then (1 : ℤ) else 0]
    refine sum_congr rfl fun f _ => ?_
    simp only [NI_perm]
    change (if f 1 = u ∧ NI K o' C v f 0 then (1 : ℤ) else 0) = _
    unfold NI
    by_cases h : f 1 = u <;> simp [h]
  have d : ∑ f ∈ newFlags K K', (if f 0 = u then (1 : ℤ) else 0) = ∑ f ∈ newFlags K K', (if f 1 = u then 1 else 0) := by
    rw [← sum_reorder newFlags_closed (Equiv.swap 0 1) fun f => if f 0 = u then (1 : ℤ) else 0]; rfl
  have e := sum_filter_add_sum_filter_not (newFlags K K') (fun f => Inn K v f 0) fun f => if f 1 = u then (1 : ℤ) else 0
  have h := flags_at2 K (u := v) (w := u) huv.symm
  have h' : ∑ f ∈ K.flags.filter (fun f => f 0 = v), (if f 1 = u then (1 : ℤ) else 0) = 2 * K.deg {v, u} := by
    rw [← h, sum_filter]
    exact sum_congr rfl fun f _ => by by_cases x : f 0 = v <;> simp [x]
  rw [c, a, ← sum_filter, d, ← e]
  rw [b, h']; ring

omit H1 H2 in
open Classical in
/-- **Parity.**  If the number of negative inner triangles at `u` is odd, some hole tetrahedron has an odd number there. -/
lemma odd_fan {M : (Fin 4 → α) → Fin 4 → Prop} (hM : ∀ f (σ : Equiv.Perm (Fin 4)) i, M (f ∘ σ) i ↔ M f (σ i)) (u : α)
    {s : ℤ} (hs : ∑ f ∈ newFlags K K', (if f 0 = u ∧ M f 1 then (1 : ℤ) else 0) = 2 * s) (ho : Odd s) :
    6 ≤ ∑ f ∈ newFlags K K', (if f 0 = u then (if Odd (oth (M f) 0) then (1 : ℤ) else 0) else 0) := by
  have a := sum_oth (K := K) (K' := K') hM u
  rw [hs] at a
  have inv : ∀ f (σ : Equiv.Perm (Fin 4)), σ 0 = 0 → oth (M (f ∘ σ)) 0 = oth (M f) 0 := fun f σ h => by
    rw [oth_flag hM, h]
  obtain ⟨x, hx⟩ := six_dvd (S := newFlags K K') newFlags_closed new_inj u (fun f => ((oth (M f) 0 / 2 : ℕ) : ℤ))
    (fun f σ h => by rw [inv f σ h])
  obtain ⟨y, hy⟩ := six_dvd (S := newFlags K K') newFlags_closed new_inj u
    (fun f => if Odd (oth (M f) 0) then (1 : ℤ) else 0) (fun f σ h => by rw [inv f σ h])
  have e : ∑ f ∈ newFlags K K', (if f 0 = u then (oth (M f) 0 : ℤ) else 0)
      = 2 * (6 * x) + 6 * y := by
    rw [← hx, ← hy, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    by_cases h : f 0 = u
    · simp only [h, ite_true]
      rcases Nat.even_or_odd (oth (M f) 0) with p | p
      · have : ¬ Odd (oth (M f) 0) := Nat.not_odd_iff_even.mpr p
        rw [ite_eq_right this]; obtain ⟨r, hr⟩ := p; omega
      · rw [ite_eq_left p]; obtain ⟨r, hr⟩ := p; omega
    · simp [h]
  have pos : 0 ≤ ∑ f ∈ newFlags K K', (if f 0 = u then (if Odd (oth (M f) 0) then (1 : ℤ) else 0) else 0) :=
    sum_nonneg fun f _ => by split_ifs <;> norm_num
  rw [hy] at pos ⊢
  rw [e] at a
  obtain ⟨r, hr⟩ := ho
  omega

omit H1 H2 in
open Classical in
/-- If there is exactly one negative inner triangle at `u`, one hole tetrahedron has exactly one there. -/
lemma one_fan {M : (Fin 4 → α) → Fin 4 → Prop} (hM : ∀ f (σ : Equiv.Perm (Fin 4)) i, M (f ∘ σ) i ↔ M f (σ i)) (u : α)
    (hs : ∑ f ∈ newFlags K K', (if f 0 = u ∧ M f 1 then (1 : ℤ) else 0) = 2) :
    6 ≤ ∑ f ∈ newFlags K K', (if f 0 = u then (if oth (M f) 0 = 1 then (1 : ℤ) else 0) else 0) := by
  have a := sum_oth (K := K) (K' := K') hM u
  rw [hs] at a
  have inv : ∀ f (σ : Equiv.Perm (Fin 4)), σ 0 = 0 → oth (M (f ∘ σ)) 0 = oth (M f) 0 := fun f σ h => by
    rw [oth_flag hM, h]
  obtain ⟨x, hx⟩ := six_dvd (S := newFlags K K') newFlags_closed new_inj u
    (fun f => if 2 ≤ oth (M f) 0 then (1 : ℤ) else 0) (fun f σ h => by rw [inv f σ h])
  obtain ⟨y, hy⟩ := six_dvd (S := newFlags K K') newFlags_closed new_inj u
    (fun f => if oth (M f) 0 = 1 then (1 : ℤ) else 0) (fun f σ h => by rw [inv f σ h])
  have p1 : ∀ f, oth (M f) 0 ≤ 3 := fun f => oth_le _
  have e1 : ∑ f ∈ newFlags K K', (if f 0 = u then (oth (M f) 0 : ℤ) else 0) ≤ 3 * (6 * x) + 6 * y := by
    rw [← hx, ← hy, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    have := p1 f
    by_cases h : f 0 = u
    · simp only [h, ite_true]; split_ifs <;> omega
    · simp [h]
  have e2 : 2 * (6 * x) + 6 * y ≤ ∑ f ∈ newFlags K K', (if f 0 = u then (oth (M f) 0 : ℤ) else 0) := by
    rw [← hx, ← hy, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    by_cases h : f 0 = u
    · simp only [h, ite_true]; split_ifs <;> omega
    · simp [h]
  have pos : 0 ≤ ∑ f ∈ newFlags K K', (if f 0 = u then (if oth (M f) 0 = 1 then (1 : ℤ) else 0) else 0) :=
    sum_nonneg fun f _ => by split_ifs <;> norm_num
  rw [hy] at pos ⊢
  omega

end fan

end Surface
end Shapes
