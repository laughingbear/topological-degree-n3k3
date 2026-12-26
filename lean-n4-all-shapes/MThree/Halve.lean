import MThree.Cor7

/-!
# P833, Theorem 9: the halving argument, and the abstract system
-/
open Finset
namespace Shapes.MThree

section halve
variable {I T : Type} [DecidableEq T] (N : Finset I) (u v : I → T) (val : T → ℝ) (C : ℝ)

/-- the lowest `m` elements -/
lemma lowest (inj : Function.Injective val) (W : Finset T) : ∀ m ≤ W.card, ∃ S ⊆ W, S.card = m ∧ ∀ s ∈ S, ∀ t ∈ W \ S, val s < val t := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ih =>
    intro h
    obtain ⟨S, h1, h2, h3⟩ := ih (by omega)
    have ne : (W \ S).Nonempty := by rw [← card_pos, card_sdiff_of_subset h1]; omega
    obtain ⟨t, ht, hm⟩ := (W \ S).exists_min_image val ne
    obtain ⟨t1, t2⟩ := mem_sdiff.mp ht
    refine ⟨insert t S, insert_subset t1 h1, by rw [card_insert_of_notMem t2, h2], fun s hs r hr => ?_⟩
    obtain ⟨r1, r2⟩ := mem_sdiff.mp hr
    rw [mem_insert, not_or] at r2
    have hr' : r ∈ W \ S := mem_sdiff.mpr ⟨r1, r2.2⟩
    rcases mem_insert.mp hs with rfl | hs
    · exact lt_of_le_of_ne (hm r hr') fun e => r2.1 (inj e).symm
    · exact h3 s hs r hr'

/-- number of members with both corners in the given sets -/
def cnt (S S' : Finset T) : ℕ := (N.filter fun m => u m ∈ S ∧ v m ∈ S').card

variable {N u v val C}
variable (inj : Function.Injective val) (hC : 0 ≤ C) (lt : ∀ m ∈ N, val (u m) < val (v m))
  (box : ∀ S S' : Finset T, (∀ s ∈ S, ∀ t ∈ S', val s < val t) → (cnt N u v S S' : ℝ) ≤ C * (S.card + S'.card))

omit [DecidableEq T] in
lemma cnt_split [DecidableEq T] (lt : ∀ m ∈ N, val (u m) < val (v m)) {W S : Finset T} (h : S ⊆ W) (hS : ∀ s ∈ S, ∀ t ∈ W \ S, val s < val t) :
    cnt N u v W W ≤ cnt N u v S S + cnt N u v (W \ S) (W \ S) + cnt N u v S (W \ S) := by
  classical
  unfold cnt
  refine le_trans (card_le_card (t := ((N.filter fun m => u m ∈ S ∧ v m ∈ S) ∪ (N.filter fun m => u m ∈ W \ S ∧ v m ∈ W \ S)) ∪ N.filter fun m => u m ∈ S ∧ v m ∈ W \ S) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  intro m hm
  obtain ⟨m0, m1, m2⟩ := mem_filter.mp hm
  simp only [mem_union, mem_filter, mem_sdiff]
  by_cases a : u m ∈ S <;> by_cases b : v m ∈ S
  · exact Or.inl (Or.inl ⟨m0, a, b⟩)
  · exact Or.inr ⟨m0, a, m2, b⟩
  · have := hS _ b _ (mem_sdiff.mpr ⟨m1, a⟩); have := lt m m0; linarith
  · exact Or.inl (Or.inr ⟨m0, ⟨m1, a⟩, m2, b⟩)

include inj hC lt box in
/-- halving again and again: `j` steps for `2^j` elements -/
lemma halve : ∀ (j : ℕ) (W : Finset T), W.card ≤ 2 ^ j → (cnt N u v W W : ℝ) ≤ C * j * W.card := by
  intro j
  induction j with
  | zero =>
    intro W h
    have : cnt N u v W W = 0 := by
      unfold cnt
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro m hm ⟨h1, h2⟩
      have := lt m hm
      rw [card_le_one.mp (by simpa using h) _ h1 _ h2] at this
      exact lt_irrefl _ this
    rw [this]; simp
  | succ j ih =>
    intro W h
    obtain ⟨S, h1, h2, h3⟩ := lowest val inj W (W.card / 2) (by omega)
    have c := card_sdiff_of_subset h1
    have a1 := ih S (by rw [pow_succ] at h; omega)
    have a2 := ih (W \ S) (by rw [pow_succ] at h; omega)
    have a3 := box S (W \ S) h3
    have sp : (cnt N u v W W : ℝ) ≤ cnt N u v S S + cnt N u v (W \ S) (W \ S) + cnt N u v S (W \ S) := by exact_mod_cast cnt_split lt h1 h3
    have e : (W.card : ℝ) = S.card + (W \ S).card := by rw [c]; have := card_le_card h1; push_cast [Nat.cast_sub this]; ring
    push_cast
    rw [e]
    nlinarith

include inj hC lt box in
/-- if fewer than `2^j` elements lie between the two corners of each member: `j + 2` steps -/
lemma close (j : ℕ) (T0 : Finset T) (cl : ∀ m ∈ N, (T0.filter fun t => val (u m) < val t ∧ val t < val (v m)).card < 2 ^ j) :
    ∀ (n : ℕ) (W : Finset T), W ⊆ T0 → W.card ≤ n → (cnt N u v W W : ℝ) ≤ C * (j + 2) * W.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hW hn
    by_cases h : W.card ≤ 2 ^ j
    · refine (halve inj hC lt box j W h).trans ?_
      gcongr; linarith
    push Not at h
    obtain ⟨S, h1, h2, h3⟩ := lowest val inj W (2 ^ j) h.le
    have c := card_sdiff_of_subset h1
    have p : 0 < 2 ^ j := by positivity
    have a1 := halve inj hC lt box j S h2.le
    have a2 := ih (W \ S).card (by omega) (W \ S) (sdiff_subset.trans hW) le_rfl
    obtain ⟨S', s1, s2, s3⟩ := lowest val inj (W \ S) (min (2 ^ j) (W \ S).card) (min_le_right _ _)
    have a3 := box S S' fun s hs t ht => h3 s hs t (s1 ht)
    have a4 : cnt N u v S (W \ S) ≤ cnt N u v S S' := by
      refine card_le_card fun m hm => ?_
      obtain ⟨m0, m1, m2⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨m0, m1, ?_⟩
      by_contra hv
      have big : S'.card = 2 ^ j := by
        rcases min_choice (2 ^ j) (W \ S).card with e | e
        · rw [s2, e]
        · rw [e] at s2
          have : S' = W \ S := eq_of_subset_of_card_le s1 s2.ge
          exact absurd (this ▸ m2) hv
      have := cl m m0
      have sub : S' ⊆ T0.filter fun t => val (u m) < val t ∧ val t < val (v m) := fun t ht =>
        mem_filter.mpr ⟨hW (sdiff_subset (s1 ht)), h3 _ m1 _ (s1 ht), s3 t ht _ (mem_sdiff.mpr ⟨m2, hv⟩)⟩
      have := card_le_card sub
      omega
    have sp : (cnt N u v W W : ℝ) ≤ cnt N u v S S + cnt N u v (W \ S) (W \ S) + cnt N u v S (W \ S) := by exact_mod_cast cnt_split lt h1 h3
    have e : (W.card : ℝ) = S.card + (W \ S).card := by rw [c]; have := card_le_card h1; push_cast [Nat.cast_sub this]; ring
    have a4' : (cnt N u v S (W \ S) : ℝ) ≤ cnt N u v S S' := by exact_mod_cast a4
    have a5 : (S'.card : ℝ) ≤ S.card := by
      have : S'.card ≤ S.card := by rw [s2, h2]; exact min_le_left _ _
      exact_mod_cast this
    have a6 : C * (S.card + S'.card) ≤ C * (2 * S.card) := mul_le_mul_of_nonneg_left (by linarith) hC
    rw [e]
    linarith
end halve

/-- three groups of numbers `a, b, d` and a family of triples with `s = a + b - d > 0`; `box`: the bound of Corollary 7 in every box in which all `s` are
positive -/
structure Sys (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] where
  a : P → ℝ
  b : Q → ℝ
  d : X → ℝ
  M : Finset (P × Q × X)
  ia : Function.Injective a
  ib : Function.Injective b
  id : Function.Injective d
  gen : ∀ p q x, a p + b q ≠ d x
  pos : ∀ m ∈ M, d m.2.2 < a m.1 + b m.2.1
  dis : Disj M
  box : ∀ (A : Finset P) (B : Finset Q) (E : Finset X), (∀ p ∈ A, ∀ q ∈ B, ∀ x ∈ E, d x < a p + b q) →
    ∀ N ⊆ M, (∀ m ∈ N, m.1 ∈ A ∧ m.2.1 ∈ B ∧ m.2.2 ∈ E) → (N.card : ℝ) ≤ 39 * (Real.sqrt (A.card * B.card * E.card) + A.card + B.card + E.card)

namespace Sys
variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X]

def s (S : Sys P Q X) (m : P × Q × X) : ℝ := S.a m.1 + S.b m.2.1 - S.d m.2.2

open Classical in
noncomputable def Dp (S : Sys P Q X) (m : P × Q × X) : ℕ := (univ.filter fun p => S.a m.1 - S.s m < S.a p ∧ S.a p < S.a m.1).card
open Classical in
noncomputable def Dq (S : Sys P Q X) (m : P × Q × X) : ℕ := (univ.filter fun q => S.b m.2.1 - S.s m < S.b q ∧ S.b q < S.b m.2.1).card
open Classical in
noncomputable def Dx (S : Sys P Q X) (m : P × Q × X) : ℕ := (univ.filter fun x => S.d m.2.2 < S.d x ∧ S.d x < S.d m.2.2 + S.s m).card

/-- exchange of the first two groups -/
def e1 (P Q X : Type) : P × Q × X ≃ Q × P × X := ⟨fun m => (m.2.1, m.1, m.2.2), fun m => (m.2.1, m.1, m.2.2), fun _ => rfl, fun _ => rfl⟩
/-- exchange of the first and the third group -/
def e2 (P Q X : Type) : P × Q × X ≃ X × Q × P := ⟨fun m => (m.2.2, m.2.1, m.1), fun m => (m.2.2, m.2.1, m.1), fun _ => rfl, fun _ => rfl⟩

lemma mem_e1 {M : Finset (P × Q × X)} {m : Q × P × X} : m ∈ M.map (e1 P Q X).toEmbedding ↔ (m.2.1, m.1, m.2.2) ∈ M := by
  rw [mem_map_equiv]; rfl
lemma mem_e2 {M : Finset (P × Q × X)} {m : X × Q × P} : m ∈ M.map (e2 P Q X).toEmbedding ↔ (m.2.2, m.2.1, m.1) ∈ M := by
  rw [mem_map_equiv]; rfl

def swap (S : Sys P Q X) : Sys Q P X where
  a := S.b
  b := S.a
  d := S.d
  M := S.M.map (e1 P Q X).toEmbedding
  ia := S.ib
  ib := S.ia
  id := S.id
  gen p q x := by rw [add_comm]; exact S.gen q p x
  pos m hm := by have := S.pos _ (mem_e1.mp hm); dsimp only at this; linarith
  dis m hm m' hm' hne := by
    obtain ⟨h1, h2, h3⟩ := S.dis _ (mem_e1.mp hm) _ (mem_e1.mp hm') fun h => hne (by
      obtain ⟨x, y, z⟩ := m; obtain ⟨x', y', z'⟩ := m'
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩)
    exact ⟨fun h => h1 ⟨h.2, h.1⟩, fun h => h3 h, fun h => h2 h⟩
  box A B E h N hN hm := by
    have := S.box B A E (fun p hp q hq x hx => by have := h q hq p hp x hx; linarith) (N.map (e1 Q P X).toEmbedding) (fun m h => by
      have := mem_e1.mp (hN (mem_e1.mp h)); exact this) fun m h => by have := hm _ (mem_e1.mp h); exact ⟨this.2.1, this.1, this.2.2⟩
    rw [card_map] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_comm (B.card : ℝ) A.card]; ring

def dual (S : Sys P Q X) : Sys X Q P where
  a x := - S.d x
  b := S.b
  d p := - S.a p
  M := S.M.map (e2 P Q X).toEmbedding
  ia x y h := S.id (neg_injective h)
  ib := S.ib
  id x y h := S.ia (neg_injective h)
  gen x q p h := S.gen p q x (by linarith)
  pos m hm := by have := S.pos _ (mem_e2.mp hm); dsimp only at this; linarith
  dis m hm m' hm' hne := by
    obtain ⟨h1, h2, h3⟩ := S.dis _ (mem_e2.mp hm) _ (mem_e2.mp hm') fun h => hne (by
      obtain ⟨x, y, z⟩ := m; obtain ⟨x', y', z'⟩ := m'
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.2, h.2.1, h.1⟩)
    exact ⟨fun h => h3 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩, fun h => h1 ⟨h.2, h.1⟩⟩
  box A B E h N hN hm := by
    have := S.box E B A (fun p hp q hq x hx => by have := h x hx q hq p hp; linarith) (N.map (e2 X Q P).toEmbedding) (fun m h => by
      have := mem_e2.mp (hN (mem_e2.mp h)); exact this) fun m h => by have := hm _ (mem_e2.mp h); exact ⟨this.2.2, this.2.1, this.1⟩
    rw [card_map] at this
    refine this.trans (le_of_eq ?_)
    rw [show (E.card : ℝ) * B.card * A.card = A.card * B.card * E.card by ring]; ring

end Sys
end Shapes.MThree
