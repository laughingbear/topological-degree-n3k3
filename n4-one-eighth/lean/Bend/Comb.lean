import Bend.Sample

/-!
# The combinatorial heart of Theorem 4 of P1062

At each moment `k < M` a pair `(a, b)` has a value `T k a b`; `none` stands for the two far away extra corners.
No plane triangulation is used: the sampling is done along the curve itself.
-/
open Finset
namespace Shapes.Bend

/-- a sequence without `p q p q` changes at most `2 |S|` times -/
lemma ds {L : Type} [DecidableEq L] (f : ℕ → L) (S : Finset L) (M : ℕ) (hf : ∀ k, k < M → f k ∈ S)
    (no : ∀ i j k l, i < j → j < k → k < l → l < M → f i = f k → f j = f l → f i = f j) :
    ((range M).filter fun k => k + 1 < M ∧ f k ≠ f (k + 1)).card ≤ 2 * S.card := by
  classical
  set P1 := (range M).filter fun k => k + 1 < M ∧ ∀ k' ≤ k, f k' ≠ f (k + 1) with h1
  set P2 := (range M).filter fun k => k + 1 < M ∧ ∀ k', k < k' → k' < M → f k' ≠ f k with h2
  have sub : ((range M).filter fun k => k + 1 < M ∧ f k ≠ f (k + 1)) ⊆ P1 ∪ P2 := by
    intro k hk
    obtain ⟨hk, hk1, hne⟩ := mem_filter.mp hk
    by_contra hc
    rw [mem_union, not_or, h1, h2, mem_filter, mem_filter] at hc
    obtain ⟨c1, c2⟩ := hc
    have c1 : ∃ k' ≤ k, f k' = f (k + 1) := by by_contra h; push Not at h; exact c1 ⟨hk, hk1, h⟩
    have c2 : ∃ k', k < k' ∧ k' < M ∧ f k' = f k := by by_contra h; push Not at h; exact c2 ⟨hk, hk1, h⟩
    obtain ⟨i, hi, ei⟩ := c1
    obtain ⟨l, hl, hlM, el⟩ := c2
    have i' : i < k := lt_of_le_of_ne hi fun e => hne (by rw [← e]; rw [← e] at ei; exact ei)
    have l' : k + 1 < l := lt_of_le_of_ne hl fun e => hne (by rw [← el, ← e])
    exact hne ((no i k (k + 1) l i' (Nat.lt_succ_self k) l' hlM ei el.symm).symm.trans ei)
  have p1 : P1.card ≤ S.card := card_le_card_of_injOn (fun k => f (k + 1)) (fun k hk => hf _ (mem_filter.mp hk).2.1) (by
    intro k hk l hl e
    obtain ⟨_, _, a⟩ := mem_filter.mp (mem_coe.mp hk)
    obtain ⟨_, _, b⟩ := mem_filter.mp (mem_coe.mp hl)
    rcases lt_trichotomy k l with h | h | h
    · exact absurd e (b (k + 1) h)
    · exact h
    · exact absurd e.symm (a (l + 1) h))
  have p2 : P2.card ≤ S.card := card_le_card_of_injOn f (fun k hk => hf _ (mem_range.mp (mem_filter.mp hk).1)) (by
    intro k hk l hl e
    obtain ⟨k1, _, a⟩ := mem_filter.mp (mem_coe.mp hk)
    obtain ⟨l1, _, b⟩ := mem_filter.mp (mem_coe.mp hl)
    rcases lt_trichotomy k l with h | h | h
    · exact absurd e.symm (a l h (mem_range.mp l1))
    · exact h
    · exact absurd e (b k h (mem_range.mp k1)))
  have := card_le_card sub
  have := card_union_le P1 P2
  omega

variable {A B X : Type}

/-- the data at the `M` moments of the members, in the order of the curve -/
structure Run (A B X : Type) (M : ℕ) where
  good : Option A → Option B → Prop
  T : ℕ → Option A → Option B → ℝ
  a : ℕ → A
  b : ℕ → B
  x : ℕ → X
  gA : ∀ b, good none b
  gB : ∀ a, good a none
  ex : ∀ k, k < M → ∀ a b a' b', good a b → good a' b' → T k a b < T k a' b' → (good a' b ∧ T k a b < T k a' b) ∨ (good a b' ∧ T k a b < T k a b')
  ne : ∀ k, k < M → ∀ a b a' b', good a b → good a' b' → T k a b = T k a' b' → a = a' ∧ b = b'
  pA : ∀ b a a', good a b → good a' b → ∀ i j k l, i < j → j < k → k < l → l < M →
    ¬ (T i a' b < T i a b ∧ T j a b < T j a' b ∧ T k a' b < T k a b ∧ T l a b < T l a' b)
  pB : ∀ a b b', good a b → good a b' → ∀ i j k l, i < j → j < k → k < l → l < M →
    ¬ (T i a b' < T i a b ∧ T j a b < T j a b' ∧ T k a b' < T k a b ∧ T l a b < T l a b')
  pX : ∀ i j k l, i < j → j < k → k < l → l < M → x i = x k → x j = x l → x i = x j
  top : ∀ k, k < M → good (some (a k)) (some (b k)) ∧ ∀ a' b', good a' b' → T k a' b' ≤ T k (some (a k)) (some (b k))
  fa : ∀ i j, i < M → j < M → x i = x j → a i = a j → i = j
  fb : ∀ i j, i < M → j < M → x i = x j → b i = b j → i = j
  fx : ∀ i j, i < M → j < M → a i = a j → b i = b j → i = j

namespace Run
variable {M : ℕ} (S : Run A B X M)

/-- the corner `e` cuts off the point of the pair `(a, b)` at the moment `k` -/
def viol (k : ℕ) (a : Option A) (b : Option B) : A ⊕ B → Prop
  | .inl a' => S.good (some a') b ∧ S.T k a b < S.T k (some a') b
  | .inr b' => S.good a (some b') ∧ S.T k a b < S.T k a (some b')

/-- the two extra corners do not cut it off -/
def NV (k : ℕ) (a : Option A) (b : Option B) : Prop := ¬ S.T k a b < S.T k none b ∧ ¬ S.T k a b < S.T k a none

def inA (R : Finset (A ⊕ B)) (a : Option A) : Prop := ∀ a', a = some a' → Sum.inl a' ∈ R
def inB (R : Finset (A ⊕ B)) (b : Option B) : Prop := ∀ b', b = some b' → Sum.inr b' ∈ R

/-- `(a, b)` is the best pair of the sample `R` -/
def Opt (R : Finset (A ⊕ B)) (k : ℕ) (a : Option A) (b : Option B) : Prop :=
  inA R a ∧ inB R b ∧ S.good a b ∧ S.NV k a b ∧ ∀ e ∈ R, ¬ S.viol k a b e

lemma Opt.max {R : Finset (A ⊕ B)} {k : ℕ} (hk : k < M) {a : Option A} {b : Option B} (h : S.Opt R k a b) {a' : Option A} {b' : Option B}
    (ha : inA R a') (hb : inB R b') (g : S.good a' b') : S.T k a' b' ≤ S.T k a b := by
  by_contra hc
  push Not at hc
  obtain ⟨_, _, h3, h4, h5⟩ := h
  rcases S.ex k hk a b a' b' h3 g hc with ⟨g1, l⟩ | ⟨g1, l⟩
  · cases a' with
    | none => exact h4.1 l
    | some a' => exact h5 _ (ha _ rfl) ⟨g1, l⟩
  · cases b' with
    | none => exact h4.2 l
    | some b' => exact h5 _ (hb _ rfl) ⟨g1, l⟩

lemma Opt.uniq {R : Finset (A ⊕ B)} {k : ℕ} (hk : k < M) {a a' : Option A} {b b' : Option B} (h : S.Opt R k a b) (h' : S.Opt R k a' b') :
    a = a' ∧ b = b' :=
  S.ne k hk _ _ _ _ h.2.2.1 h'.2.2.1 (le_antisymm (Opt.max S hk h' h.1 h.2.1 h.2.2.1) (Opt.max S hk h h'.1 h'.2.1 h'.2.2.1))

lemma opt_of_max {R : Finset (A ⊕ B)} {k : ℕ} {a : Option A} {b : Option B} (ha : inA R a) (hb : inB R b) (g : S.good a b)
    (h1 : ∀ a', inA R a' → S.good a' b → S.T k a' b ≤ S.T k a b) (h2 : ∀ b', inB R b' → S.good a b' → S.T k a b' ≤ S.T k a b) : S.Opt R k a b := by
  refine ⟨ha, hb, g, ⟨not_lt.mpr (h1 _ (by intro _ h; simp at h) (S.gA b)), not_lt.mpr (h2 _ (by intro _ h; simp at h) (S.gB a))⟩, ?_⟩
  rintro (e | e) he ⟨g', l⟩
  · exact absurd (h1 (some e) (fun _ h => by rw [← Option.some.inj h]; exact he) g') (not_le.mpr l)
  · exact absurd (h2 (some e) (fun _ h => by rw [← Option.some.inj h]; exact he) g') (not_le.mpr l)

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def LA (R : Finset (A ⊕ B)) : Finset (Option A) := by classical exact univ.filter (inA R)
noncomputable def LB (R : Finset (A ⊕ B)) : Finset (Option B) := by classical exact univ.filter (inB R)

lemma card_L (R : Finset (A ⊕ B)) : (LA R).card + (LB R).card ≤ R.card + 2 := by
  classical
  have e1 : LA R ⊆ insert none (R.toLeft.image some) := by
    intro a ha
    have := (mem_filter.mp ha).2
    cases a with
    | none => exact mem_insert_self _ _
    | some a => exact mem_insert_of_mem (mem_image_of_mem _ (mem_toLeft.mpr (this a rfl)))
  have e2 : LB R ⊆ insert none (R.toRight.image some) := by
    intro a ha
    have := (mem_filter.mp ha).2
    cases a with
    | none => exact mem_insert_self _ _
    | some a => exact mem_insert_of_mem (mem_image_of_mem _ (mem_toRight.mpr (this a rfl)))
  have c1 := (card_le_card e1).trans (card_insert_le _ _)
  have c2 := (card_le_card e2).trans (card_insert_le _ _)
  have d1 := card_image_le (s := R.toLeft) (f := (some : A → Option A))
  have d2 := card_image_le (s := R.toRight) (f := (some : B → Option B))
  have := card_toLeft_add_card_toRight (u := R)
  omega

lemma exA (R : Finset (A ⊕ B)) (k : ℕ) (b : Option B) : ∃ a, inA R a ∧ S.good a b ∧ ∀ a', inA R a' → S.good a' b → S.T k a' b ≤ S.T k a b := by
  classical
  obtain ⟨a, h, m⟩ := exists_max_image (univ.filter fun a => inA R a ∧ S.good a b) (fun a => S.T k a b)
    ⟨none, mem_filter.mpr ⟨mem_univ _, by intro _ h; simp at h, S.gA b⟩⟩
  exact ⟨a, (mem_filter.mp h).2.1, (mem_filter.mp h).2.2, fun a' h1 h2 => m a' (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)⟩

lemma exB (R : Finset (A ⊕ B)) (k : ℕ) (a : Option A) : ∃ b, inB R b ∧ S.good a b ∧ ∀ b', inB R b' → S.good a b' → S.T k a b' ≤ S.T k a b := by
  classical
  obtain ⟨b, h, m⟩ := exists_max_image (univ.filter fun b => inB R b ∧ S.good a b) (fun b => S.T k a b)
    ⟨none, mem_filter.mpr ⟨mem_univ _, by intro _ h; simp at h, S.gB a⟩⟩
  exact ⟨b, (mem_filter.mp h).2.1, (mem_filter.mp h).2.2, fun a' h1 h2 => m a' (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)⟩

lemma exO (R : Finset (A ⊕ B)) (k : ℕ) : ∃ o : Option A × Option B, S.Opt R k o.1 o.2 := by
  classical
  obtain ⟨o, h, m⟩ := exists_max_image (univ.filter fun o : Option A × Option B => inA R o.1 ∧ inB R o.2 ∧ S.good o.1 o.2) (fun o => S.T k o.1 o.2)
    ⟨(none, none), mem_filter.mpr ⟨mem_univ _, by intro _ h; simp at h, by intro _ h; simp at h, S.gA _⟩⟩
  obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp h
  exact ⟨o, S.opt_of_max h1 h2 h3 (fun a' x y => m (a', o.2) (mem_filter.mpr ⟨mem_univ _, x, h2, y⟩)) fun b' x y => m (o.1, b') (mem_filter.mpr ⟨mem_univ _, h1, x, y⟩)⟩

noncomputable def oo (R : Finset (A ⊕ B)) (k : ℕ) : Option A × Option B := (S.exO R k).choose
lemma oo_spec (R : Finset (A ⊕ B)) (k : ℕ) : S.Opt R k (S.oo R k).1 (S.oo R k).2 := (S.exO R k).choose_spec

/-- **the best pair of a sample changes at most `4 (|R_A| + 1)(|R_B| + 1)` times** -/
lemma changes (R : Finset (A ⊕ B)) : ((range M).filter fun k => k + 1 < M ∧ S.oo R k ≠ S.oo R (k + 1)).card ≤ 4 * ((LA R).card * (LB R).card) := by
  classical
  choose fA a1 a2 a3 using S.exA R
  choose fB b1 b2 b3 using S.exB R
  have ca : ∀ b, ((range M).filter fun k => k + 1 < M ∧ fA k b ≠ fA (k + 1) b).card ≤ 2 * (LA R).card := fun b => by
    refine ds (fun k => fA k b) (LA R) M (fun k _ => mem_filter.mpr ⟨mem_univ _, a1 k b⟩) ?_
    intro i j k l h1 h2 h3 h4 e1 e2
    by_contra hne
    refine S.pA b (fA i b) (fA j b) (a2 _ _) (a2 _ _) i j k l h1 h2 h3 h4 ⟨?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_ne (a3 i b _ (a1 _ _) (a2 _ _)) fun e => hne (S.ne i (by omega) _ _ _ _ (a2 _ _) (a2 _ _) e).1.symm
    · exact lt_of_le_of_ne (a3 j b _ (a1 _ _) (a2 _ _)) fun e => hne (S.ne j (by omega) _ _ _ _ (a2 _ _) (a2 _ _) e).1
    · rw [e1]
      exact lt_of_le_of_ne (a3 k b _ (a1 _ _) (a2 _ _)) fun e => hne (e1.trans (S.ne k (by omega) _ _ _ _ (a2 _ _) (a2 _ _) e).1.symm)
    · rw [e2]
      exact lt_of_le_of_ne (a3 l b _ (a1 _ _) (a2 _ _)) fun e => hne ((S.ne l (by omega) _ _ _ _ (a2 _ _) (a2 _ _) e).1.trans e2.symm)
  have cb : ∀ a, ((range M).filter fun k => k + 1 < M ∧ fB k a ≠ fB (k + 1) a).card ≤ 2 * (LB R).card := fun a => by
    refine ds (fun k => fB k a) (LB R) M (fun k _ => mem_filter.mpr ⟨mem_univ _, b1 k a⟩) ?_
    intro i j k l h1 h2 h3 h4 e1 e2
    by_contra hne
    refine S.pB a (fB i a) (fB j a) (b2 _ _) (b2 _ _) i j k l h1 h2 h3 h4 ⟨?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_ne (b3 i a _ (b1 _ _) (b2 _ _)) fun e => hne (S.ne i (by omega) _ _ _ _ (b2 _ _) (b2 _ _) e).2.symm
    · exact lt_of_le_of_ne (b3 j a _ (b1 _ _) (b2 _ _)) fun e => hne (S.ne j (by omega) _ _ _ _ (b2 _ _) (b2 _ _) e).2
    · rw [e1]
      exact lt_of_le_of_ne (b3 k a _ (b1 _ _) (b2 _ _)) fun e => hne (e1.trans (S.ne k (by omega) _ _ _ _ (b2 _ _) (b2 _ _) e).2.symm)
    · rw [e2]
      exact lt_of_le_of_ne (b3 l a _ (b1 _ _) (b2 _ _)) fun e => hne ((S.ne l (by omega) _ _ _ _ (b2 _ _) (b2 _ _) e).2.trans e2.symm)
  have sub : ((range M).filter fun k => k + 1 < M ∧ S.oo R k ≠ S.oo R (k + 1)) ⊆
      ((LB R).biUnion fun b => (range M).filter fun k => k + 1 < M ∧ fA k b ≠ fA (k + 1) b) ∪
      ((LA R).biUnion fun a => (range M).filter fun k => k + 1 < M ∧ fB k a ≠ fB (k + 1) a) := by
    intro k hk
    obtain ⟨hk, hk1, hne⟩ := mem_filter.mp hk
    have O := S.oo_spec R k
    set a := (S.oo R k).1 with ha
    set b := (S.oo R k).2 with hb
    have ia : fA k b = a := (S.ne k (by omega) _ _ _ _ (a2 _ _) O.2.2.1
      (le_antisymm (Opt.max S (by omega) O (a1 _ _) O.2.1 (a2 _ _)) (a3 k b _ O.1 O.2.2.1))).1
    have ib : fB k a = b := (S.ne k (by omega) _ _ _ _ (b2 _ _) O.2.2.1
      (le_antisymm (Opt.max S (by omega) O O.1 (b1 _ _) (b2 _ _)) (b3 k a _ O.2.1 O.2.2.1))).2
    by_contra hc
    rw [mem_union, not_or, mem_biUnion, mem_biUnion] at hc
    obtain ⟨c1, c2⟩ := hc
    have c1 : fA (k + 1) b = a := by
      by_contra h
      exact c1 ⟨b, mem_filter.mpr ⟨mem_univ _, O.2.1⟩, mem_filter.mpr ⟨hk, hk1, by rw [ia]; exact fun e => h e.symm⟩⟩
    have c2 : fB (k + 1) a = b := by
      by_contra h
      exact c2 ⟨a, mem_filter.mpr ⟨mem_univ _, O.1⟩, mem_filter.mpr ⟨hk, hk1, by rw [ib]; exact fun e => h e.symm⟩⟩
    have O' : S.Opt R (k + 1) a b := S.opt_of_max O.1 O.2.1 O.2.2.1 (fun a' h1 h2 => by have := a3 (k + 1) b a' h1 h2; rwa [c1] at this)
      fun b' h1 h2 => by have := b3 (k + 1) a b' h1 h2; rwa [c2] at this
    obtain ⟨e1, e2⟩ := Opt.uniq S hk1 O' (S.oo_spec R (k + 1))
    exact hne (Prod.ext e1 e2)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have q1 := card_biUnion_le_card_mul (LB R) (fun b => (range M).filter fun k => k + 1 < M ∧ fA k b ≠ fA (k + 1) b) _ fun b _ => ca b
  have q2 := card_biUnion_le_card_mul (LA R) (fun a => (range M).filter fun k => k + 1 < M ∧ fB k a ≠ fB (k + 1) a) _ fun a _ => cb a
  nlinarith
end Run
end Shapes.Bend
