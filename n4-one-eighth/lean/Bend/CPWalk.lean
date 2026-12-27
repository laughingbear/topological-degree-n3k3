import Bend.Count

/-!
# The counting engine of Theorem 1 of P1083 (Clarkson-Shor sampling along time), abstract form

`none` stands for the two corners that are in every sample.  `r` cuts the members, in order of time, into `G` groups.
-/
open Finset
namespace Shapes.CP
open Shapes.Bend

variable {A B : Type}
def inA (R : Finset (A ⊕ B)) (a : Option A) : Prop := ∀ a', a = some a' → Sum.inl a' ∈ R
def inB (R : Finset (A ⊕ B)) (b : Option B) : Prop := ∀ b', b = some b' → Sum.inr b' ∈ R

noncomputable def LA [Fintype A] [DecidableEq A] (R : Finset (A ⊕ B)) : Finset (Option A) := by classical exact univ.filter (inA R)
noncomputable def LB [Fintype B] [DecidableEq B] (R : Finset (A ⊕ B)) : Finset (Option B) := by classical exact univ.filter (inB R)

/-- `(a, b)` is the pair of the central triangle of the sample `R` -/
def OptP (viol : ℕ → Option A → Option B → A ⊕ B → Prop) (NV : ℕ → Option A → Option B → Prop) (R : Finset (A ⊕ B)) (k : ℕ)
    (a : Option A) (b : Option B) : Prop := inA R a ∧ inB R b ∧ NV k a b ∧ ∀ e ∈ R, ¬ viol k a b e

structure Walk (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (M G : ℕ) where
  viol : ℕ → Option A → Option B → A ⊕ B → Prop
  NV : ℕ → Option A → Option B → Prop
  a : ℕ → A
  b : ℕ → B
  r : ℕ → ℕ
  uniq : ∀ (R : Finset (A ⊕ B)) (k : ℕ) (a a' : Option A) (b b' : Option B), k < M → OptP viol NV R k a b → OptP viol NV R k a' b' → a = a' ∧ b = b'
  exO : ∀ (R : Finset (A ⊕ B)) (k : ℕ), k < M → ∃ o : Option A × Option B, OptP viol NV R k o.1 o.2
  changes : ∀ (R : Finset (A ⊕ B)) (o : ℕ → Option A × Option B), (∀ k, k < M → OptP viol NV R k (o k).1 (o k).2) →
    ((range M).filter fun k => k + 1 < M ∧ o k ≠ o (k + 1)).card ≤ 2 * ((LA R).card * (LB R).card)
  miss : ∀ k, k < M → ∀ a' b', NV k a' b' → (some (a k) = a' ∧ some (b k) = b') ∨ viol k a' b' (.inl (a k)) ∨ viol k a' b' (.inr (b k))
  rch : ((range M).filter fun k => k + 1 < M ∧ r k ≠ r (k + 1)).card ≤ G
  fa : ∀ i j, i < M → j < M → r i = r j → a i = a j → i = j
  fb : ∀ i j, i < M → j < M → r i = r j → b i = b j → i = j
  fx : ∀ i j, i < M → j < M → a i = a j → b i = b j → i = j

namespace Walk
variable {M G : ℕ} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (S : Walk A B M G)

def Opt (R : Finset (A ⊕ B)) (k : ℕ) (a : Option A) (b : Option B) : Prop := OptP S.viol S.NV R k a b

open Classical in
noncomputable def oo (R : Finset (A ⊕ B)) (k : ℕ) : Option A × Option B := if h : k < M then (S.exO R k h).choose else (none, none)
lemma oo_spec (R : Finset (A ⊕ B)) {k : ℕ} (hk : k < M) : S.Opt R k (S.oo R k).1 (S.oo R k).2 := by
  unfold oo; rw [dif_pos hk]; exact (S.exO R k hk).choose_spec

/-- a piece of the curve: pair, first and last moment, the corners that end it on the left and on the right -/
abbrev Cfg (A B : Type) := Option A × Option B × ℕ × ℕ × Option (A ⊕ B) × Option (A ⊕ B)

def Free (n : ℕ) (P : Prop) (i : ℕ) (a : Option A) (b : Option B) : Prop := P ∨ S.r n ≠ S.r i ∨ ¬ S.NV n a b

def Valid : Cfg A B → Prop := fun (a, b, i, j, c, c') =>
  i ≤ j ∧ j < M ∧ (∀ k, i ≤ k → k ≤ j → S.r k = S.r i ∧ S.NV k a b) ∧
  ((c = none ∧ S.Free (i - 1) (i = 0) i a b) ∨ (¬ S.Free (i - 1) (i = 0) i a b ∧ ∃ e, c = some e ∧ S.viol (i - 1) a b e)) ∧
  ((c' = none ∧ S.Free (j + 1) (j + 1 = M) i a b) ∨ (¬ S.Free (j + 1) (j + 1 = M) i a b ∧ ∃ e, c' = some e ∧ S.viol (j + 1) a b e))

/-- the corners that define a piece -/
def Def (z : Cfg A B) : Finset (A ⊕ B) := (z.1.toFinset.image .inl ∪ z.2.1.toFinset.image .inr) ∪ (z.2.2.2.2.1.toFinset ∪ z.2.2.2.2.2.toFinset)

lemma card_Def (z : Cfg A B) : (Def z).card ≤ 4 := by
  have t : ∀ {γ : Type} (o : Option γ), o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
  have h1 := card_union_le (z.1.toFinset.image .inl ∪ z.2.1.toFinset.image .inr) (z.2.2.2.2.1.toFinset ∪ z.2.2.2.2.2.toFinset)
  have h2 := card_union_le (z.1.toFinset.image (Sum.inl : A → A ⊕ B)) (z.2.1.toFinset.image .inr)
  have h3 := card_union_le z.2.2.2.2.1.toFinset z.2.2.2.2.2.toFinset
  have h4 := (card_image_le (s := z.1.toFinset) (f := (Sum.inl : A → A ⊕ B))).trans (t _)
  have h5 := (card_image_le (s := z.2.1.toFinset) (f := (Sum.inr : B → A ⊕ B))).trans (t _)
  have h6 := t z.2.2.2.2.1
  have h7 := t z.2.2.2.2.2
  unfold Def; omega

noncomputable def rk (e : A ⊕ B) : ℕ := (Fintype.equivFin (A ⊕ B) e).val
lemma rk_inj {e f : A ⊕ B} (h : rk e = rk f) : e = f := (Fintype.equivFin (A ⊕ B)).injective (Fin.ext h)

/-- the conflict list of a piece -/
noncomputable def Con (z : Cfg A B) : Finset (A ⊕ B) := by
  classical exact univ.filter fun e => (∃ k, z.2.2.1 ≤ k ∧ k ≤ z.2.2.2.1 ∧ S.viol k z.1 z.2.1 e) ∨
    (∃ f, z.2.2.2.2.1 = some f ∧ S.viol (z.2.2.1 - 1) z.1 z.2.1 e ∧ rk e < rk f) ∨
    (∃ f, z.2.2.2.2.2 = some f ∧ S.viol (z.2.2.2.1 + 1) z.1 z.2.1 e ∧ rk e < rk f)

/-- the piece is there for the sample `R` -/
def Act (z : Cfg A B) (R : Finset (A ⊕ B)) : Prop := Def z ⊆ R ∧ Disjoint (S.Con z) R

lemma mem_Con {z : Cfg A B} {e : A ⊕ B} : e ∈ S.Con z ↔ (∃ k, z.2.2.1 ≤ k ∧ k ≤ z.2.2.2.1 ∧ S.viol k z.1 z.2.1 e) ∨
    (∃ f, z.2.2.2.2.1 = some f ∧ S.viol (z.2.2.1 - 1) z.1 z.2.1 e ∧ rk e < rk f) ∨
    (∃ f, z.2.2.2.2.2 = some f ∧ S.viol (z.2.2.2.1 + 1) z.1 z.2.1 e ∧ rk e < rk f) := by
  unfold Con; simp only [mem_filter, mem_univ, true_and]

lemma opt_of_act {a : Option A} {b : Option B} {i j : ℕ} {c c' : Option (A ⊕ B)} {R : Finset (A ⊕ B)} (v : S.Valid (a, b, i, j, c, c'))
    (h : S.Act (a, b, i, j, c, c') R) {k : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) : S.Opt R k a b := by
  obtain ⟨_, _, n, _⟩ := v
  refine ⟨fun a' e => h.1 ?_, fun b' e => h.1 ?_, (n k h1 h2).2, fun e he hv => disjoint_left.mp h.2 (S.mem_Con.mpr (Or.inl ⟨k, h1, h2, hv⟩)) he⟩
  · simp [Def, e]
  · simp [Def, e]

/-- two pieces of one sample that begin at the same moment are equal -/
lemma act_inj {R : Finset (A ⊕ B)} {z z' : Cfg A B} (v : S.Valid z) (v' : S.Valid z') (h : S.Act z R) (h' : S.Act z' R) (e : z.2.2.1 = z'.2.2.1) :
    z = z' := by
  obtain ⟨a, b, i, j, c, d⟩ := z
  obtain ⟨a', b', i', j', c', d'⟩ := z'
  simp only at e; subst e
  have v0 := v; have v0' := v'
  obtain ⟨q1, q2, n, l, r⟩ := v
  obtain ⟨q1', q2', n', l', r'⟩ := v'
  obtain ⟨ea, eb⟩ := S.uniq _ _ _ _ _ _ (by omega) (S.opt_of_act v0 h le_rfl q1) (S.opt_of_act v0' h' le_rfl q1')
  subst ea; subst eb
  -- the later end of one piece is impossible if the other goes on
  have key : ∀ {j j' : ℕ} {c c' d d' : Option (A ⊕ B)}, S.Valid (a, b, i, j, c, d) → S.Valid (a, b, i, j', c', d') → S.Act (a, b, i, j, c, d) R →
      S.Act (a, b, i, j', c', d') R → ¬ j < j' := by
    intro j j' c c' d d' v v' h h' lt
    obtain ⟨q1, _, _, _, r⟩ := v
    have O := S.opt_of_act v' h' (k := j + 1) (by omega) (by omega)
    have nf : ¬ S.Free (j + 1) (j + 1 = M) i a b := by
      have := v'.2.1
      rintro (h | h | h)
      · omega
      · exact h (v'.2.2.1 (j + 1) (by omega) (by omega)).1
      · exact h O.2.2.1
    rcases r with ⟨_, r⟩ | ⟨_, e, r, w⟩
    · exact nf r
    · exact O.2.2.2 e (h.1 (by simp [Def, r])) w
  have ej : j = j' := le_antisymm (not_lt.mp (key v0' v0 h' h)) (not_lt.mp (key v0 v0' h h'))
  subst ej
  have cc : ∀ {n : ℕ} {F : Prop} {c c' : Option (A ⊕ B)}, ((c = none ∧ F) ∨ (¬ F ∧ ∃ e, c = some e ∧ S.viol n a b e)) →
      ((c' = none ∧ F) ∨ (¬ F ∧ ∃ e, c' = some e ∧ S.viol n a b e)) → (∀ e, c = some e → e ∈ R) → (∀ e, c' = some e → e ∈ R) →
      (∀ e f, c = some f → S.viol n a b e → rk e < rk f → e ∉ R) → (∀ e f, c' = some f → S.viol n a b e → rk e < rk f → e ∉ R) → c = c' := by
    intro n F c c' h h' m m' s s'
    rcases h with ⟨h1, h2⟩ | ⟨h1, e, h2, h3⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', e', h2', h3'⟩
    · rw [h1, h1']
    · exact absurd h2 h1'
    · exact absurd h2' h1
    · rcases lt_trichotomy (rk e) (rk e') with l | l | l
      · exact absurd (m e h2) (s' e e' h2' h3 l)
      · rw [h2, h2', rk_inj l]
      · exact absurd (m' e' h2') (s e' e h2 h3' l)
  have e1 : c = c' := cc l l' (fun e he => h.1 (by simp [Def, he])) (fun e he => h'.1 (by simp [Def, he]))
    (fun e f hf w lt he => disjoint_left.mp h.2 (S.mem_Con.mpr (Or.inr (Or.inl ⟨f, hf, w, lt⟩))) he)
    (fun e f hf w lt he => disjoint_left.mp h'.2 (S.mem_Con.mpr (Or.inr (Or.inl ⟨f, hf, w, lt⟩))) he)
  have e2 : d = d' := cc r r' (fun e he => h.1 (by simp [Def, he])) (fun e he => h'.1 (by simp [Def, he]))
    (fun e f hf w lt he => disjoint_left.mp h.2 (S.mem_Con.mpr (Or.inr (Or.inr ⟨f, hf, w, lt⟩))) he)
    (fun e f hf w lt he => disjoint_left.mp h'.2 (S.mem_Con.mpr (Or.inr (Or.inr ⟨f, hf, w, lt⟩))) he)
  rw [e1, e2]

/-- every moment lies in a piece of the sample -/
lemma cover (R : Finset (A ⊕ B)) {k : ℕ} (hk : k < M) : ∃ z, S.Valid z ∧ S.Act z R ∧ z.2.2.1 ≤ k ∧ k ≤ z.2.2.2.1 := by
  classical
  have O := S.oo_spec R hk
  set a := (S.oo R k).1
  set b := (S.oo R k).2
  let P : ℕ → Prop := fun m => S.r m = S.r k ∧ S.Opt R m a b
  obtain ⟨i, hi, mi⟩ := exists_min_image ((range M).filter fun i => i ≤ k ∧ ∀ m, i ≤ m → m ≤ k → P m) id
    ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, le_rfl, fun m h1 h2 => by rw [le_antisymm h2 h1]; exact ⟨rfl, O⟩⟩⟩
  obtain ⟨j, hj, mj⟩ := exists_max_image ((range M).filter fun j => k ≤ j ∧ ∀ m, k ≤ m → m ≤ j → P m) id
    ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, le_rfl, fun m h1 h2 => by rw [le_antisymm h2 h1]; exact ⟨rfl, O⟩⟩⟩
  obtain ⟨_, ik, hi⟩ := mem_filter.mp hi
  obtain ⟨jM, kj, hj⟩ := mem_filter.mp hj
  have jM := mem_range.mp jM
  have PP : ∀ m, i ≤ m → m ≤ j → P m := fun m h1 h2 => by
    rcases le_total m k with h | h
    · exact hi m h1 h
    · exact hj m h h2
  have xi := (PP i le_rfl (by omega)).1
  -- an end that is not free has a first corner that cuts
  have en : ∀ n, n < M → S.r n = S.r k → S.NV n a b → ¬ P n → ∃ e ∈ R, S.viol n a b e ∧ ∀ e' ∈ R, S.viol n a b e' → rk e ≤ rk e' := by
    intro n hn hx hv hP
    have : ∃ e ∈ R, S.viol n a b e := by
      by_contra hc
      push Not at hc
      exact hP ⟨hx, O.1, O.2.1, hv, hc⟩
    obtain ⟨e, he, w⟩ := this
    obtain ⟨e, he, m⟩ := exists_min_image (R.filter fun e => S.viol n a b e) rk ⟨e, mem_filter.mpr ⟨he, w⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    exact ⟨e, h1, h2, fun e' h h' => m e' (mem_filter.mpr ⟨h, h'⟩)⟩
  have L : ∃ c : Option (A ⊕ B), ((c = none ∧ S.Free (i - 1) (i = 0) i a b) ∨ (¬ S.Free (i - 1) (i = 0) i a b ∧ ∃ e, c = some e ∧ S.viol (i - 1) a b e)) ∧
      (∀ e, c = some e → e ∈ R) ∧ ∀ f, c = some f → ∀ e ∈ R, S.viol (i - 1) a b e → rk f ≤ rk e := by
    by_cases F : S.Free (i - 1) (i = 0) i a b
    · exact ⟨none, Or.inl ⟨rfl, F⟩, by simp, by simp⟩
    · have F' := F
      unfold Free at F
      push Not at F
      obtain ⟨f1, f2, f3⟩ := F
      obtain ⟨e, he, w, m⟩ := en (i - 1) (by omega) (f2.trans xi) f3 fun h => by
        have := mi (i - 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, fun m h1 h2 => by
          rcases Nat.lt_or_ge m i with h' | h'
          · rw [show m = i - 1 by omega]; exact h
          · exact hi m h' h2⟩)
        simp only [id] at this; omega
      refine ⟨some e, Or.inr ⟨F', e, rfl, w⟩, fun f h => by rw [← Option.some.inj h]; exact he, fun f h => by rw [← Option.some.inj h]; exact m⟩
  have L' : ∃ c : Option (A ⊕ B), ((c = none ∧ S.Free (j + 1) (j + 1 = M) i a b) ∨ (¬ S.Free (j + 1) (j + 1 = M) i a b ∧ ∃ e, c = some e ∧ S.viol (j + 1) a b e)) ∧
      (∀ e, c = some e → e ∈ R) ∧ ∀ f, c = some f → ∀ e ∈ R, S.viol (j + 1) a b e → rk f ≤ rk e := by
    by_cases F : S.Free (j + 1) (j + 1 = M) i a b
    · exact ⟨none, Or.inl ⟨rfl, F⟩, by simp, by simp⟩
    · have F' := F
      unfold Free at F
      push Not at F
      obtain ⟨f1, f2, f3⟩ := F
      obtain ⟨e, he, w, m⟩ := en (j + 1) (by omega) (f2.trans xi) f3 fun h => by
        have := mj (j + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, fun m h1 h2 => by
          rcases Nat.lt_or_ge j m with h' | h'
          · rw [show m = j + 1 by omega]; exact h
          · exact hj m h1 h'⟩)
        simp only [id] at this; omega
      refine ⟨some e, Or.inr ⟨F', e, rfl, w⟩, fun f h => by rw [← Option.some.inj h]; exact he, fun f h => by rw [← Option.some.inj h]; exact m⟩
  obtain ⟨c, c1, c2, c3⟩ := L
  obtain ⟨d, d1, d2, d3⟩ := L'
  refine ⟨(a, b, i, j, c, d), ⟨by omega, jM, fun m h1 h2 => ⟨(PP m h1 h2).1.trans xi.symm, (PP m h1 h2).2.2.2.1⟩, c1, d1⟩, ⟨?_, ?_⟩, ik, kj⟩
  · intro e he
    simp only [Def, mem_union, mem_image, Option.mem_toFinset, Option.mem_def] at he
    rcases he with (⟨a', h, rfl⟩ | ⟨b', h, rfl⟩) | h | h
    · exact O.1 a' h
    · exact O.2.1 b' h
    · exact c2 e h
    · exact d2 e h
  · refine disjoint_left.mpr fun e he hR => ?_
    rcases S.mem_Con.mp he with ⟨m, h1, h2, w⟩ | ⟨f, h1, w, l⟩ | ⟨f, h1, w, l⟩
    · exact (PP m h1 h2).2.2.2.2 e hR w
    · exact absurd (c3 f h1 e hR w) (not_le.mpr l)
    · exact absurd (d3 f h1 e hR w) (not_le.mpr l)

/-- a piece holds at most one member more than its conflict list is long -/
lemma piece {z : Cfg A B} (v : S.Valid z) : (Icc z.2.2.1 z.2.2.2.1).card ≤ 1 + (S.Con z).card := by
  classical
  obtain ⟨a, b, i, j, c, d⟩ := z
  obtain ⟨q1, q2, n, _⟩ := v
  simp only
  have w : ∀ k ∈ Icc i j, (some (S.a k) = a ∧ some (S.b k) = b) ∨ Sum.inl (S.a k) ∈ S.Con (a, b, i, j, c, d) ∨ Sum.inr (S.b k) ∈ S.Con (a, b, i, j, c, d) := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    rcases S.miss k (by omega) a b (n k h1 h2).2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (S.mem_Con.mpr (Or.inl ⟨k, h1, h2, h⟩)))
    · exact Or.inr (Or.inr (S.mem_Con.mpr (Or.inl ⟨k, h1, h2, h⟩)))
  let f : ℕ → Option (A ⊕ B) := fun k => if some (S.a k) = a ∧ some (S.b k) = b then none else
    if Sum.inl (S.a k) ∈ S.Con (a, b, i, j, c, d) then some (.inl (S.a k)) else some (.inr (S.b k))
  have xx : ∀ k ∈ Icc i j, ∀ l ∈ Icc i j, S.r k = S.r l := fun k hk l hl =>
    (n k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1.trans (n l (mem_Icc.mp hl).1 (mem_Icc.mp hl).2).1.symm
  have lt : ∀ k ∈ Icc i j, k < M := fun k hk => by have := (mem_Icc.mp hk).2; omega
  have hc : (Icc i j).card ≤ (insert none ((S.Con (a, b, i, j, c, d)).image some)).card := by
    refine card_le_card_of_injOn f (fun k hk => ?_) fun k hk l hl e => ?_
    · by_cases h1 : some (S.a k) = a ∧ some (S.b k) = b
      · simp [f, h1]
      · by_cases h2 : Sum.inl (S.a k) ∈ S.Con (a, b, i, j, c, d)
        · simp [f, h1, h2]
        · have := ((w k hk).resolve_left h1).resolve_left h2
          simp [f, h1, h2, this]
    · have X := xx k hk l hl
      by_cases h1 : some (S.a k) = a ∧ some (S.b k) = b <;> by_cases h1' : some (S.a l) = a ∧ some (S.b l) = b
      · exact S.fa k l (lt k hk) (lt l hl) X (Option.some.inj (h1.1.trans h1'.1.symm))
      · by_cases h2' : Sum.inl (S.a l) ∈ S.Con (a, b, i, j, c, d) <;> simp only [f, if_pos h1, if_neg h1', h2', if_true, if_false] at e <;> exact absurd e (by simp)
      · by_cases h2 : Sum.inl (S.a k) ∈ S.Con (a, b, i, j, c, d) <;> simp only [f, if_neg h1, if_pos h1', h2, if_true, if_false] at e <;> exact absurd e (by simp)
      · by_cases h2 : Sum.inl (S.a k) ∈ S.Con (a, b, i, j, c, d) <;> by_cases h2' : Sum.inl (S.a l) ∈ S.Con (a, b, i, j, c, d) <;>
          simp only [f, if_neg h1, if_neg h1', h2, h2', if_true, if_false, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
        · exact S.fa k l (lt k hk) (lt l hl) X e
        · exact S.fb k l (lt k hk) (lt l hl) X e
  refine hc.trans ((card_insert_le _ _).trans ?_)
  have := card_image_le (s := S.Con (a, b, i, j, c, d)) (f := some)
  omega

noncomputable def V : Finset (Cfg A B) := by
  classical exact (univ ×ˢ univ ×ˢ range M ×ˢ range M ×ˢ univ ×ˢ univ : Finset (Cfg A B)).filter S.Valid

lemma mem_V {z : Cfg A B} : z ∈ S.V ↔ S.Valid z := by
  unfold V
  simp only [mem_filter, mem_product, mem_univ, true_and, mem_range, and_true, and_iff_right_iff_imp]
  rintro ⟨h1, h2, _⟩; exact ⟨lt_of_le_of_lt h1 h2, h2⟩

open Classical in
/-- number of pieces of one sample; `K` = number of hubs -/
lemma pieces (R : Finset (A ⊕ B)) : (S.V.filter fun z => S.Act z R).card ≤ 1 + G + 2 * ((LA R).card * (LB R).card) := by
  classical
  have c1 := S.rch
  have c2 := S.changes R (S.oo R) fun k hk => S.oo_spec R hk
  set W1 := (range M).filter fun k => k + 1 < M ∧ S.r k ≠ S.r (k + 1)
  set W2 := (range M).filter fun k => k + 1 < M ∧ S.oo R k ≠ S.oo R (k + 1)
  have hc : (S.V.filter fun z => S.Act z R).card ≤ (insert 0 ((W1 ∪ W2).image (· + 1))).card := by
    refine card_le_card_of_injOn (fun z => z.2.2.1) (fun z hz => ?_) fun z hz z' hz' e => ?_
    · obtain ⟨v, h⟩ := mem_filter.mp hz
      have v := S.mem_V.mp v
      obtain ⟨a, b, i, j, c, d⟩ := z
      have O := S.opt_of_act v h le_rfl v.1
      obtain ⟨q1, q2, n, l, _⟩ := v
      simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_image]
      by_cases i0 : i = 0
      · exact Or.inl i0
      right
      refine ⟨i - 1, ?_, by omega⟩
      have e1 : i - 1 + 1 = i := by omega
      by_cases hx : S.r (i - 1) = S.r i
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, fun e => ?_⟩)
        rw [e1] at e
        obtain ⟨u1, u2⟩ := S.uniq _ _ _ _ _ _ (by omega) O (S.oo_spec R (by omega))
        have O' := S.oo_spec R (k := i - 1) (by omega)
        rw [e, ← u1, ← u2] at O'
        rcases l with ⟨_, l⟩ | ⟨_, f, l, w⟩
        · rcases l with l | l | l
          · exact i0 l
          · exact l hx
          · exact l O'.2.2.1
        · exact O'.2.2.2 f (h.1 (by simp only [Def]; simp [show c = some f from l])) w
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by rw [e1]; exact hx⟩)
    · obtain ⟨v, h⟩ := mem_filter.mp hz
      obtain ⟨v', h'⟩ := mem_filter.mp hz'
      exact S.act_inj (S.mem_V.mp v) (S.mem_V.mp v') h h' e
  have c3 := card_insert_le 0 ((W1 ∪ W2).image (· + 1))
  have c4 := card_image_le (s := W1 ∪ W2) (f := (· + 1))
  have c5 := card_union_le W1 W2
  omega
end Walk
end Shapes.CP
