import Bend.UPOrd
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Logic.Equiv.Prod

/-!
# P1128, Theorem A: a dense order family with the cut property contains a regular Z table or its mirror table
-/
open Finset
namespace Shapes.UP

open Classical in
/-- all elements with the property `p` -/
noncomputable def pick {α : Type} [Finite α] (p : α → Prop) : Finset α := haveI := Fintype.ofFinite α; univ.filter p
lemma mem_pick {α : Type} [Finite α] {p : α → Prop} {x : α} : x ∈ pick p ↔ p x := by simp [pick]
open Classical in
lemma card_pick {α : Type} [Fintype α] (p : α → Prop) : (pick p).card = ∑ x, if p x then 1 else 0 := by
  rw [← card_filter]; congr 1; ext x; simp [mem_pick]

open Classical

section count
variable {U W : Type} [Fintype U] [Fintype W]

/-- number of pairs in the relation -/
noncomputable def nn {U W : Type} [Finite U] [Finite W] (R : U → W → Prop) : ℕ := (pick fun x : U × W => R x.1 x.2).card

lemma nn_flip (R : U → W → Prop) : nn (fun w u => R u w) = nn R :=
  card_equiv (Equiv.prodComm W U) fun x => by rw [mem_pick, mem_pick]; rfl

lemma nn_mono {R S : U → W → Prop} (h : ∀ u w, R u w → S u w) : nn R ≤ nn S :=
  card_le_card fun x hx => by have k := mem_pick.mp hx; exact mem_pick.mpr (h _ _ k)

lemma nn_or (R S : U → W → Prop) : nn (fun u w => R u w ∨ S u w) ≤ nn R + nn S := by
  classical
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  exact mem_union.mpr ((mem_pick.mp hx).imp mem_pick.mpr mem_pick.mpr)

lemma nn_ex {ι : Type} (s : Finset ι) (R : ι → U → W → Prop) : nn (fun u w => ∃ i ∈ s, R i u w) ≤ ∑ i ∈ s, nn (R i) := by
  classical
  refine (card_le_card fun x hx => ?_).trans (card_biUnion_le (s := s) (t := fun i => pick fun x : U × W => R i x.1 x.2))
  obtain ⟨i, hi, h⟩ := mem_pick.mp hx
  exact mem_biUnion.mpr ⟨i, hi, mem_pick.mpr h⟩

lemma nn_sum (R : U → W → Prop) : nn R = ∑ w, (pick fun u => R u w).card := by
  classical
  unfold nn
  rw [card_pick, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun w _ => by rw [card_pick]

/-- take `k` choices for the first corner -/
lemma half {K : Type} [Fintype K] [Nonempty K] (R : U → W → Prop) {p q η : ℝ} (hη : 0 ≤ η) (hp : 0 ≤ p) (hq : 0 < q) (hW : (Fintype.card W : ℝ) ≤ q)
    (hR : η * (p * q) ≤ nn R) : η ^ Fintype.card K * (p ^ Fintype.card K * q) ≤ nn (fun (f : K → U) w => ∀ k, R (f k) w) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card K = k + 1 := ⟨Fintype.card K - 1, by have := Fintype.card_pos (α := K); omega⟩
  have e : ∀ w, (pick fun f : K → U => ∀ k, R (f k) w).card = (pick fun u => R u w).card ^ Fintype.card K := fun w => by
    classical
    have : (pick fun f : K → U => ∀ k, R (f k) w) = Fintype.piFinset fun _ => pick fun u => R u w := by ext f; simp [mem_pick]
    rw [this, Fintype.card_piFinset]; simp
  rw [nn_sum]
  simp only [e]
  rw [nn_sum] at hR
  push_cast at hR ⊢
  rw [hk]
  have J := pow_sum_div_card_le_sum_pow (s := (univ : Finset W)) (f := fun w => ((pick fun u => R u w).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) k
  refine le_trans ?_ J
  have S0 : 0 ≤ ∑ w, ((pick fun u => R u w).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases (univ : Finset W).eq_empty_or_nonempty with e | ne
  · rw [e, sum_empty] at hR
    have : η * (p * q) = 0 := le_antisymm hR (by positivity)
    have : η * p = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · rw [h, zero_mul]
      · rw [(mul_eq_zero.mp h).resolve_right hq.ne', mul_zero]
    calc η ^ (k + 1) * (p ^ (k + 1) * q) = (η * p) ^ (k + 1) * q := by ring
      _ ≤ _ := by rw [this, zero_pow (by omega), zero_mul]; positivity
  have c0 : (0 : ℝ) < (univ : Finset W).card := by exact_mod_cast card_pos.mpr ne
  have c1 : ((univ : Finset W).card : ℝ) ≤ q := by rw [card_univ]; exact hW
  calc η ^ (k + 1) * (p ^ (k + 1) * q) = (η * (p * q)) ^ (k + 1) / q ^ k := by field_simp; ring
    _ ≤ (∑ w, ((pick fun u => R u w).card : ℝ)) ^ (k + 1) / q ^ k := by gcongr
    _ ≤ _ := by gcongr

/-- take `k` choices for both corners -/
lemma blow {K : Type} [Fintype K] [Nonempty K] (R : U → W → Prop) {p q η : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hq : 0 < q) (hU : (Fintype.card U : ℝ) ≤ p)
    (hW : (Fintype.card W : ℝ) ≤ q) (hR : η * (p * q) ≤ nn R) :
    (η ^ Fintype.card K) ^ Fintype.card K * (p ^ Fintype.card K * q ^ Fintype.card K) ≤ nn (fun (f : K → U) (g : K → W) => ∀ k k', R (f k) (g k')) := by
  have h1 := half (K := K) R hη hp.le hq hW hR
  rw [← nn_flip] at h1
  have h2 := half (K := K) (fun w (f : K → U) => ∀ k, R (f k) w) (p := q) (q := p ^ Fintype.card K) (η := η ^ Fintype.card K) (by positivity) hq.le (by positivity)
    (by rw [Fintype.card_fun]; push_cast; gcongr) (by rw [mul_comm q]; exact h1)
  rw [← nn_flip] at h2
  rw [mul_comm (p ^ _)]
  refine h2.trans ?_
  exact Nat.cast_le.mpr (nn_mono fun f g (h : ∀ k', ∀ k, R (f k) (g k')) k k' => h k' k)
end count

/-- the value at one place is confined to few possibilities -/
lemma confine {J B : Type} [Fintype J] [Fintype B] (q : J) (P : (J → B) → Prop) {n D : ℝ} (hn : (Fintype.card B : ℝ) ≤ n) (hD : 0 ≤ D)
    (h : ∀ r : {j // j ≠ q} → B, ((pick fun b => P ((Equiv.funSplitAt q B).symm (b, r))).card : ℝ) ≤ D * n) :
    ((pick P).card : ℝ) ≤ D * n ^ Fintype.card J := by
  have n0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have e : (pick P).card = ∑ r : {j // j ≠ q} → B, (pick fun b => P ((Equiv.funSplitAt q B).symm (b, r))).card := by
    classical
    rw [card_pick, ← Equiv.sum_comp (Equiv.funSplitAt q B).symm, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun r _ => by rw [card_pick]
  have c : Fintype.card J = Fintype.card {j // j ≠ q} + 1 := by
    have := Fintype.card_subtype_compl (fun j => j = q)
    rw [Fintype.card_subtype_eq] at this
    have := Fintype.card_pos_iff.mpr ⟨q⟩
    simp only [ne_eq]; omega
  rw [e]; push_cast
  calc _ ≤ ∑ r : {j // j ≠ q} → B, D * n := sum_le_sum fun r _ => h r
    _ = (Fintype.card B : ℝ) ^ Fintype.card {j // j ≠ q} * (D * n) := by rw [sum_const, card_univ, Fintype.card_fun]; simp
    _ ≤ n ^ Fintype.card {j // j ≠ q} * (D * n) := by gcongr
    _ = _ := by rw [c]; ring

section
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ} (F : A → B → Prop) (ρ : A → B → ℕ)

/-- few tables have two given places of the same colour (second index different) -/
lemma bad1 {J : Type} [Fintype J] (cA : Fintype.card A ≤ n) (cB : Fintype.card B ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (dA : ∀ a l, ((pick fun b => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n) {p q p' q' : J} (h : q ≠ q') :
    (nn (fun (f : J → A) (g : J → B) => F (f p') (g q') ∧ ρ (f p) (g q) = ρ (f p') (g q')) : ℝ) ≤ d * ((n : ℝ) ^ Fintype.card J * (n : ℝ) ^ Fintype.card J) := by
  rw [← nn_flip, nn_sum]; push_cast
  have cA' : (Fintype.card A : ℝ) ≤ n := by exact_mod_cast cA
  calc _ ≤ ∑ f : J → A, d * (n : ℝ) ^ Fintype.card J := sum_le_sum fun f _ => by
        refine confine q' _ (by exact_mod_cast cB) hd fun r => ?_
        refine le_trans ?_ (dA (f p') (ρ (f p) (r ⟨q, h⟩)))
        refine Nat.cast_le.mpr (card_le_card fun b hb => ?_)
        obtain ⟨h1, h2⟩ := mem_pick.mp hb
        have e1 : (Equiv.funSplitAt q' B).symm (b, r) q' = b := by simp [Equiv.funSplitAt, Equiv.piSplitAt]
        have e2 : (Equiv.funSplitAt q' B).symm (b, r) q = r ⟨q, h⟩ := by simp [Equiv.funSplitAt, Equiv.piSplitAt, h]
        rw [e1] at h1 h2; rw [e2] at h2
        exact mem_pick.mpr ⟨h1, h2.symm⟩
    _ = (Fintype.card A : ℝ) ^ Fintype.card J * (d * (n : ℝ) ^ Fintype.card J) := by rw [sum_const, card_univ, Fintype.card_fun]; simp
    _ ≤ (n : ℝ) ^ Fintype.card J * (d * (n : ℝ) ^ Fintype.card J) := by gcongr
    _ = _ := by ring

lemma bad {J : Type} [Fintype J] (cA : Fintype.card A ≤ n) (cB : Fintype.card B ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (dA : ∀ a l, ((pick fun b => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n) (dB : ∀ b l, ((pick fun a => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n)
    {x y : J × J} (h : x ≠ y) :
    (nn (fun (f : J → A) (g : J → B) => F (f y.1) (g y.2) ∧ ρ (f x.1) (g x.2) = ρ (f y.1) (g y.2)) : ℝ) ≤ d * ((n : ℝ) ^ Fintype.card J * (n : ℝ) ^ Fintype.card J) := by
  by_cases h2 : x.2 = y.2
  · have h1 : x.1 ≠ y.1 := fun e => h (Prod.ext e h2)
    rw [← nn_flip]
    exact bad1 (fun b a => F a b) (fun b a => ρ a b) cB cA hd dB h1
  · exact bad1 F ρ cA cB hd dA h2

lemma cd4 (J : Type) [Fintype J] : ((pick fun z : (J × J) × (J × J) => z.1 ≠ z.2).card : ℝ) ≤ (Fintype.card J : ℝ) ^ 4 := by
  have h := card_le_univ (pick fun z : (J × J) × (J × J) => z.1 ≠ z.2)
  have e : Fintype.card ((J × J) × (J × J)) = Fintype.card J ^ 4 := by
    simp only [Fintype.card_prod]
    generalize Fintype.card J = m; ring
  rw [e] at h
  have := (Nat.cast_le (α := ℝ)).mpr h
  rwa [Nat.cast_pow] at this

lemma badsum {J : Type} [Fintype J] (cA : Fintype.card A ≤ n) (cB : Fintype.card B ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (dA : ∀ a l, ((pick fun b => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n) (dB : ∀ b l, ((pick fun a => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n) :
    (nn (fun (f : J → A) (g : J → B) => ∃ z ∈ pick fun z : (J × J) × (J × J) => z.1 ≠ z.2, F (f z.2.1) (g z.2.2) ∧ ρ (f z.1.1) (g z.1.2) = ρ (f z.2.1) (g z.2.2)) : ℝ) ≤
      (Fintype.card J : ℝ) ^ 4 * d * ((n : ℝ) ^ Fintype.card J * (n : ℝ) ^ Fintype.card J) := by
  let Q : (J × J) × (J × J) → (J → A) → (J → B) → Prop := fun z f g => F (f z.2.1) (g z.2.2) ∧ ρ (f z.1.1) (g z.1.2) = ρ (f z.2.1) (g z.2.2)
  have h : (nn (fun f g => ∃ z ∈ pick fun z : (J × J) × (J × J) => z.1 ≠ z.2, Q z f g) : ℝ) ≤ ∑ z ∈ pick fun z : (J × J) × (J × J) => z.1 ≠ z.2, (nn (Q z) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr (nn_ex (pick fun z : (J × J) × (J × J) => z.1 ≠ z.2) Q)
    rwa [Nat.cast_sum] at this
  have h2 : ∀ z ∈ pick fun z : (J × J) × (J × J) => z.1 ≠ z.2, (nn (Q z) : ℝ) ≤ d * ((n : ℝ) ^ Fintype.card J * (n : ℝ) ^ Fintype.card J) := fun z hz =>
    have k := mem_pick.mp hz
    bad F ρ cA cB hd dA dB k
  have h3 := h.trans (sum_le_sum h2)
  rw [sum_const, nsmul_eq_mul] at h3
  refine h3.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (cd4 J) (by positivity)

set_option maxHeartbeats 1000000 in
/-- **one level** -/
lemma step (hn : 1 ≤ n) (cA : Fintype.card A ≤ n) (cB : Fintype.card B ≤ n) {N : ℕ} (hN1 : 1 ≤ N) (hN : ∀ a b, F a b → ρ a b < N) {d : ℝ} (hd : 0 ≤ d)
    (dA : ∀ a l, ((pick fun b => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n) (dB : ∀ b l, ((pick fun a => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n)
    {I K : Type} [Fintype I] [Fintype K] [Nonempty K] (E : (I → A) → (I → B) → Prop) (hEF : ∀ f g, E f g → ∀ i j, F (f i) (g j)) {η : ℝ} (hη : 0 < η)
    (hE : η * ((n : ℝ) ^ Fintype.card I * (n : ℝ) ^ Fintype.card I) ≤ nn E)
    (hd' : (Fintype.card (K × I) : ℝ) ^ 4 * d ≤ (η ^ Fintype.card K) ^ Fintype.card K / 2) :
    ∃ c : K × I → K × I → ℕ, (∀ p q p' q', c p q = c p' q' → p = p' ∧ q = q') ∧
      (η ^ Fintype.card K) ^ Fintype.card K / 2 / (N : ℝ) ^ Fintype.card ((K × I) × (K × I)) * ((n : ℝ) ^ Fintype.card (K × I) * (n : ℝ) ^ Fintype.card (K × I)) ≤
        nn (fun (f : K × I → A) (g : K × I → B) => (∀ k k', E (fun i => f (k, i)) (fun i => g (k', i))) ∧ ∀ p q, ρ (f p) (g q) = c p q) := by
  classical
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have cA' : (Fintype.card A : ℝ) ≤ n := by exact_mod_cast cA
  have cB' : (Fintype.card B : ℝ) ≤ n := by exact_mod_cast cB
  let E' : (K × I → A) → (K × I → B) → Prop := fun f g => ∀ k k', E (fun i => f (k, i)) (fun i => g (k', i))
  set T := (n : ℝ) ^ Fintype.card (K × I) * (n : ℝ) ^ Fintype.card (K × I) with hT
  have T0 : 0 < T := by positivity
  set θ := (η ^ Fintype.card K) ^ Fintype.card K with hθ
  have θ0 : 0 < θ := by positivity
  have h1 : θ * T ≤ nn E' := by
    have b := blow (K := K) E hη.le (pow_pos n0 _) (pow_pos n0 _) (by rw [Fintype.card_fun]; push_cast; gcongr) (by rw [Fintype.card_fun]; push_cast; gcongr) hE
    rw [show ((n : ℝ) ^ Fintype.card I) ^ Fintype.card K = (n : ℝ) ^ Fintype.card (K × I) by rw [Fintype.card_prod, mul_comm, pow_mul]] at b
    refine b.trans (le_of_eq ?_)
    exact congrArg Nat.cast (card_equiv ((Equiv.curry K I A).symm.prodCongr (Equiv.curry K I B).symm) fun x => by rw [mem_pick, mem_pick]; rfl)
  -- tables with two places of one colour
  let Bd : (K × I → A) → (K × I → B) → Prop := fun f g => ∃ z ∈ pick fun z : ((K × I) × (K × I)) × ((K × I) × (K × I)) => z.1 ≠ z.2,
    F (f z.2.1) (g z.2.2) ∧ ρ (f z.1.1) (g z.1.2) = ρ (f z.2.1) (g z.2.2)
  have h2 : (nn Bd : ℝ) ≤ θ / 2 * T := (badsum F ρ cA cB hd dA dB (J := K × I)).trans (mul_le_mul_of_nonneg_right hd' T0.le)
  let G : (K × I → A) → (K × I → B) → Prop := fun f g => E' f g ∧ ¬ Bd f g
  have h3 : θ / 2 * T ≤ nn G := by
    have : nn E' ≤ nn G + nn Bd := (nn_mono fun f g h => by by_cases b : Bd f g; exacts [Or.inr b, Or.inl ⟨h, b⟩]).trans (nn_or G Bd)
    have : (nn E' : ℝ) ≤ nn G + nn Bd := by exact_mod_cast this
    linarith
  have GF : ∀ f g, G f g → ∀ p q, F (f p) (g q) := fun f g h p q => hEF _ _ (h.1 p.1 q.1) p.2 q.2
  have inj : ∀ f g, G f g → ∀ x y : (K × I) × (K × I), ρ (f x.1) (g x.2) = ρ (f y.1) (g y.2) → x = y := fun f g h x y e => by
    by_contra ne
    exact h.2 ⟨(x, y), mem_pick.mpr ne, GF f g h _ _, e⟩
  -- the most frequent colouring
  have hNr : (0 : ℝ) < (N : ℝ) ^ Fintype.card ((K × I) × (K × I)) := pow_pos (by exact_mod_cast hN1) _
  obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := pick fun x : (K × I → A) × (K × I → B) => G x.1 x.2)
    (t := Fintype.piFinset fun _ : (K × I) × (K × I) => range N) (f := fun x z => ρ (x.1 z.1) (x.2 z.2)) (b := θ / 2 / (N : ℝ) ^ Fintype.card ((K × I) × (K × I)) * T)
    (fun x hx => by have k := mem_pick.mp hx; exact Fintype.mem_piFinset.mpr fun z => mem_range.mpr (hN _ _ (GF _ _ k _ _)))
    ⟨fun _ => 0, Fintype.mem_piFinset.mpr fun _ => mem_range.mpr hN1⟩
    (by
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ, nsmul_eq_mul]; push_cast
      refine le_trans (le_of_eq ?_) h3
      field_simp)
  have c0 : 0 < ((pick fun x : (K × I → A) × (K × I → B) => G x.1 x.2).filter fun x => (fun z : (K × I) × (K × I) => ρ (x.1 z.1) (x.2 z.2)) = c).card := by
    have : (0 : ℝ) < θ / 2 / (N : ℝ) ^ Fintype.card ((K × I) × (K × I)) * T := by positivity
    exact_mod_cast this.trans_le hc
  refine ⟨fun p q => c (p, q), fun p q p' q' e => ?_, hc.trans ?_⟩
  · obtain ⟨x, hx⟩ := card_pos.mp c0
    obtain ⟨h4, h5⟩ := mem_filter.mp hx
    have h6 := mem_pick.mp h4
    have := inj _ _ h6 (p, q) (p', q') (by have a := congrFun h5 (p, q); have b := congrFun h5 (p', q'); simp only at a b e ⊢; rw [a, b, e])
    simpa using this
  · refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
    obtain ⟨h4, h5⟩ := mem_filter.mp hx
    have h6 := mem_pick.mp h4
    exact mem_pick.mpr ⟨h6.1, fun p q => congrFun h5 (p, q)⟩
end

/-- **the cut property**: `F` in the order of `τ` can be cut into at most `M d` sets of consecutive members, with at most `d n + 1` members at each corner in each set -/
def CutP {A B : Type} [Fintype A] [Fintype B] (F : A → B → Prop) (τ : A → B → ℝ) (n : ℕ) (M : ℝ → ℕ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 → 1 ≤ d * n → ∃ ρ : A → B → ℕ, (∀ a b, F a b → ρ a b < M d) ∧ (∀ a b a' b', F a b → F a' b' → τ a b ≤ τ a' b' → ρ a b ≤ ρ a' b') ∧
    (∀ a l, ((pick fun b => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n + 1) ∧ ∀ b l, ((pick fun a => F a b ∧ ρ a b = l).card : ℝ) ≤ d * n + 1

/-- a regular Z table (`w = true`: `00 01 10 11 02 03 12 13 20 21 30 31 22 23 32 33`) or its mirror table (`w = false`); all 16 pairs are members, the times increase in that order.
Row `2 x + y`, column `2 z + v`. -/
def HasZ {A B : Type} (F : A → B → Prop) (τ : A → B → ℝ) (w : Bool) : Prop := ∃ (a : Bool → Bool → A) (b : Bool → Bool → B), (∀ x y z v, F (a x y) (b z v)) ∧
  ∀ x y z v x' y' z' v', v4 w x y z v < v4 w x' y' z' v' → τ (a x y) (b z v) < τ (a x' y') (b z' v')

set_option maxHeartbeats 1000000 in
/-- **Theorem A of P1128** -/
theorem theoremA (δ : ℝ) (hδ : 0 < δ) (M : ℝ → ℕ) : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B : Type) [Fintype A] [Fintype B] (F : A → B → Prop) (τ : A → B → ℝ),
    Fintype.card A ≤ n → Fintype.card B ≤ n → CutP F τ n M → δ * (n : ℝ) ^ 2 ≤ nn F → HasZ F τ true ∨ HasZ F τ false := by
  obtain ⟨K, hK⟩ := order_fin
  have K0 : 0 < K := by
    by_contra h
    obtain rfl : K = 0 := by omega
    obtain ⟨w, a, b, h, _⟩ := hK (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun i _ _ _ h => absurd h (by omega)) (fun i _ _ _ h => absurd h.1 (by omega))
      (fun i _ _ _ h => absurd h.1 (by omega))
    exact absurd (h true true).1 (by omega)
  haveI : Nonempty (Fin K) := ⟨⟨0, K0⟩⟩
  -- the numbers
  have num : ∀ (η : ℝ) (m : ℕ), 0 < η → ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ((m : ℝ) ^ 4) * (2 * d) ≤ (η ^ Fintype.card (Fin K)) ^ Fintype.card (Fin K) / 2 := fun η m h => by
    set θ := (η ^ Fintype.card (Fin K)) ^ Fintype.card (Fin K)
    have θ0 : 0 < θ := by positivity
    refine ⟨min 1 (θ / (4 * ((m : ℝ) ^ 4 + 1))), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right 1 (θ / (4 * ((m : ℝ) ^ 4 + 1)))
    have m0 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
    calc (m : ℝ) ^ 4 * (2 * min 1 (θ / (4 * ((m : ℝ) ^ 4 + 1)))) ≤ ((m : ℝ) ^ 4 + 1) * (2 * (θ / (4 * ((m : ℝ) ^ 4 + 1)))) := by gcongr; linarith
      _ = θ / 2 := by field_simp; ring
  have nxt : ∀ (η : ℝ) (N m : ℕ), 0 < η → 0 < (η ^ Fintype.card (Fin K)) ^ Fintype.card (Fin K) / 2 / ((N + 1 : ℕ) : ℝ) ^ m := fun η N m h => by positivity
  obtain ⟨d1, p1, q1, r1⟩ := num δ (Fintype.card (Fin K × Unit)) hδ
  have η1 := nxt δ (M d1) (Fintype.card ((Fin K × Unit) × (Fin K × Unit))) hδ
  set e1 := (δ ^ Fintype.card (Fin K)) ^ Fintype.card (Fin K) / 2 / ((M d1 + 1 : ℕ) : ℝ) ^ Fintype.card ((Fin K × Unit) × (Fin K × Unit))
  obtain ⟨d2, p2, q2, r2⟩ := num e1 (Fintype.card (Fin K × Fin K × Unit)) η1
  have η2 := nxt e1 (M d2) (Fintype.card ((Fin K × Fin K × Unit) × (Fin K × Fin K × Unit))) η1
  set e2 := (e1 ^ Fintype.card (Fin K)) ^ Fintype.card (Fin K) / 2 / ((M d2 + 1 : ℕ) : ℝ) ^ Fintype.card ((Fin K × Fin K × Unit) × (Fin K × Fin K × Unit))
  obtain ⟨d3, p3, q3, r3⟩ := num e2 (Fintype.card (Fin K × Fin K × Fin K × Unit)) η2
  have η3 := nxt e2 (M d3) (Fintype.card ((Fin K × Fin K × Fin K × Unit) × (Fin K × Fin K × Fin K × Unit))) η2
  refine ⟨⌈1 / d1⌉₊ + ⌈1 / d2⌉₊ + ⌈1 / d3⌉₊ + 1, fun n hn A B _ _ F τ cA cB cut dens => ?_⟩
  have n1 : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have big : ∀ d : ℝ, 0 < d → ⌈1 / d⌉₊ ≤ n → 1 ≤ d * n := fun d h k => by
    have := (Nat.le_ceil (1 / d)).trans (Nat.cast_le.mpr k)
    rw [div_le_iff₀ h] at this; linarith
  -- one level, with the cut for `d`
  have lev : ∀ d : ℝ, 0 < d → d ≤ 1 → 1 ≤ d * n → ∃ ρ : A → B → ℕ, (∀ a b a' b', F a b → F a' b' → ρ a b < ρ a' b' → τ a b < τ a' b') ∧
      (∀ a b, F a b → ρ a b < M d + 1) ∧ (∀ a l, ((pick fun b => F a b ∧ ρ a b = l).card : ℝ) ≤ 2 * d * n) ∧
      ∀ b l, ((pick fun a => F a b ∧ ρ a b = l).card : ℝ) ≤ 2 * d * n := fun d h1 h2 h3 => by
    obtain ⟨ρ, c1, c2, c3, c4⟩ := cut d h1 h2 h3
    refine ⟨ρ, fun a b a' b' f f' h => ?_, fun a b f => (c1 a b f).trans (Nat.lt_succ_self _), fun a l => (c3 a l).trans (by linarith), fun a l => (c4 a l).trans (by linarith)⟩
    by_contra hc
    exact absurd (c2 a' b' a b f' f (not_lt.mp hc)) (not_le.mpr h)
  obtain ⟨ρ1, o1, b1, u1, v1⟩ := lev d1 p1 q1 (big d1 p1 (by omega))
  obtain ⟨ρ2, o2, b2, u2, v2⟩ := lev d2 p2 q2 (big d2 p2 (by omega))
  obtain ⟨ρ3, o3, b3, u3, v3⟩ := lev d3 p3 q3 (big d3 p3 (by omega))
  let E0 : (Unit → A) → (Unit → B) → Prop := fun f g => F (f ()) (g ())
  have h0 : δ * ((n : ℝ) ^ Fintype.card Unit * (n : ℝ) ^ Fintype.card Unit) ≤ nn E0 := by
    have : nn E0 = nn F := card_equiv ((Equiv.funUnique Unit A).prodCongr (Equiv.funUnique Unit B)) fun x => by rw [mem_pick, mem_pick]; rfl
    rw [this]; simpa [sq] using dens
  obtain ⟨c1, i1, s1⟩ := step F ρ1 n1 cA cB (Nat.succ_pos (M d1)) b1 (by positivity) u1 v1 (K := Fin K) E0 (fun f g h i j => h) hδ h0 r1
  obtain ⟨c2, i2, s2⟩ := step F ρ2 n1 cA cB (Nat.succ_pos (M d2)) b2 (by positivity) u2 v2 (K := Fin K) _ (fun f g h i j => h.1 i.1 j.1) η1 s1 r2
  obtain ⟨c3, i3, s3⟩ := step F ρ3 n1 cA cB (Nat.succ_pos (M d3)) b3 (by positivity) u3 v3 (K := Fin K) _ (fun f g h i j => (h.1 i.1 j.1).1 i.2.1 j.2.1) η2 s2 r3
  obtain ⟨⟨f, g⟩, hfg⟩ := card_pos.mp (show 0 < nn _ by exact_mod_cast (show (0 : ℝ) < _ by positivity).trans_le s3)
  obtain ⟨t1, t2⟩ := mem_pick.mp hfg
  simp only at t1 t2
  -- read off the table
  let k : ℕ → Fin K := fun i => if h : i < K then ⟨i, h⟩ else ⟨0, K0⟩
  have ki : ∀ i j, i < K → j < K → k i = k j → i = j := fun i j hi hj e => by simpa [k, hi, hj] using e
  let P : ℕ × ℕ × ℕ → Fin K × Fin K × Fin K × Unit := fun x => (k x.2.2, k x.2.1, k x.1, ())
  have r1 : ∀ x y, F (f (P x)) (g (P y)) := fun x y => ((t1 _ _).1 _ _).1 _ _
  have r2 : ∀ x y, ρ1 (f (P x)) (g (P y)) = c1 (k x.1, ()) (k y.1, ()) := fun x y => ((t1 _ _).1 _ _).2 (k x.1, ()) (k y.1, ())
  have r3 : ∀ x y, ρ2 (f (P x)) (g (P y)) = c2 (k x.2.1, k x.1, ()) (k y.2.1, k y.1, ()) := fun x y => (t1 _ _).2 (k x.2.1, k x.1, ()) (k y.2.1, k y.1, ())
  have r4 : ∀ x y, ρ3 (f (P x)) (g (P y)) = c3 (P x) (P y) := fun x y => t2 _ _
  obtain ⟨w, a, b, _, _, H⟩ := hK (fun i j => c1 (k i, ()) (k j, ())) (fun i j => c2 (k i.2, k i.1, ()) (k j.2, k j.1, ())) (fun i j => c3 (P i) (P j))
    (fun i j i' j' h1 h2 h3 h4 e => by
      have := i1 _ _ _ _ e; simp only [Prod.mk.injEq, and_true] at this
      exact ⟨ki _ _ h1 h3 this.1, ki _ _ h2 h4 this.2⟩)
    (fun i j i' j' h1 h2 h3 h4 e => by
      have := i2 _ _ _ _ e; simp only [Prod.mk.injEq, and_true] at this
      exact ⟨Prod.ext (ki _ _ h1.1 h3.1 this.1.2) (ki _ _ h1.2 h3.2 this.1.1), Prod.ext (ki _ _ h2.1 h4.1 this.2.2) (ki _ _ h2.2 h4.2 this.2.1)⟩)
    (fun i j i' j' h1 h2 h3 h4 e => by
      have := i3 _ _ _ _ e; simp only [P, Prod.mk.injEq, and_true] at this
      exact ⟨Prod.ext (ki _ _ h1.1 h3.1 this.1.2.2) (Prod.ext (ki _ _ h1.2.1 h3.2.1 this.1.2.1) (ki _ _ h1.2.2 h3.2.2 this.1.1)),
        Prod.ext (ki _ _ h2.1 h4.1 this.2.2.2) (Prod.ext (ki _ _ h2.2.1 h4.2.1 this.2.2.1) (ki _ _ h2.2.2 h4.2.2 this.2.1))⟩)
  have Z : HasZ F τ w := ⟨fun x y => f (P (a x y)), fun z v => g (P (b z v)), fun x y z v => r1 _ _, fun x y z v x' y' z' v' h => by
    rcases H x y z v x' y' z' v' h with q | ⟨_, _, q | ⟨_, _, q⟩⟩
    · exact o1 _ _ _ _ (r1 _ _) (r1 _ _) (by rw [r2, r2]; exact q)
    · exact o2 _ _ _ _ (r1 _ _) (r1 _ _) (by rw [r3, r3]; exact q)
    · exact o3 _ _ _ _ (r1 _ _) (r1 _ _) (by rw [r4, r4]; exact q)⟩
  cases w
  · exact Or.inr Z
  · exact Or.inl Z
end Shapes.UP
#print axioms Shapes.UP.theoremA
