import Bend.Comb

/-!
# Theorem 4 of P1062, combinatorial form: at most `C N K^(1/2)` members
-/
open Finset
namespace Shapes.Bend

section moment
variable {γ : Type} [DecidableEq γ]
/-- mean square of the size of a random sample -/
lemma second (p : ℝ) (h0 : 0 ≤ p) (C : Finset γ) : ∑ R ∈ C.powerset, wt p C R * (R.card : ℝ) ^ 2 ≤ C.card * p + (C.card * p) ^ 2 := by
  classical
  have e : ∀ R ∈ C.powerset, wt p C R * (R.card : ℝ) ^ 2 = ∑ e ∈ C, ∑ f ∈ C, if {e, f} ⊆ R then wt p C R else 0 := fun R hR => by
    have hR := mem_powerset.mp hR
    have : ∀ e f : γ, (if {e, f} ⊆ R then wt p C R else 0) = wt p C R * ((if e ∈ R then 1 else 0) * (if f ∈ R then 1 else 0)) := fun e f => by
      by_cases h1 : e ∈ R <;> by_cases h2 : f ∈ R <;> simp [insert_subset_iff, h1, h2]
    simp only [this, ← mul_sum, ← sum_mul]
    have s : ∑ e ∈ C, (if e ∈ R then (1 : ℝ) else 0) = R.card := by
      rw [sum_ite_mem, inter_eq_right.mpr hR]; simp
    rw [s]; ring
  rw [sum_congr rfl e, sum_comm]
  have b : ∀ e ∈ C, ∑ R ∈ C.powerset, ∑ f ∈ C, (if {e, f} ⊆ R then wt p C R else 0) ≤ p + C.card * p ^ 2 := fun e he => by
    rw [sum_comm]
    have : ∀ f ∈ C, ∑ R ∈ C.powerset, (if {e, f} ⊆ R then wt p C R else 0) ≤ (if e = f then p else 0) + p ^ 2 := fun f hf => by
      rw [← sum_filter, wt_sup p (insert_subset he (singleton_subset_iff.mpr hf))]
      by_cases h : e = f
      · subst h; simp; positivity
      · rw [card_pair h]; simp [h]
    refine (sum_le_sum this).trans ?_
    rw [sum_add_distrib, sum_ite_eq, if_pos he, sum_const, nsmul_eq_mul]
  refine (sum_le_sum b).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply le_of_eq; ring
end moment

namespace Run
variable {A B X : Type} {M : ℕ} (S : Run A B X M) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- a piece of the curve: pair, first and last moment, the corners that end it on the left and on the right -/
abbrev Cfg (A B : Type) := Option A × Option B × ℕ × ℕ × Option (A ⊕ B) × Option (A ⊕ B)

def Free (n : ℕ) (P : Prop) (i : ℕ) (a : Option A) (b : Option B) : Prop := P ∨ S.x n ≠ S.x i ∨ ¬ S.NV n a b

def Valid : Cfg A B → Prop := fun (a, b, i, j, c, c') =>
  i ≤ j ∧ j < M ∧ S.good a b ∧ (∀ k, i ≤ k → k ≤ j → S.x k = S.x i ∧ S.NV k a b) ∧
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
  obtain ⟨_, _, g, n, _⟩ := v
  refine ⟨fun a' e => h.1 ?_, fun b' e => h.1 ?_, g, (n k h1 h2).2, fun e he hv => disjoint_left.mp h.2 (S.mem_Con.mpr (Or.inl ⟨k, h1, h2, hv⟩)) he⟩
  · simp [Def, e]
  · simp [Def, e]

/-- two pieces of one sample that begin at the same moment are equal -/
lemma act_inj {R : Finset (A ⊕ B)} {z z' : Cfg A B} (v : S.Valid z) (v' : S.Valid z') (h : S.Act z R) (h' : S.Act z' R) (e : z.2.2.1 = z'.2.2.1) :
    z = z' := by
  obtain ⟨a, b, i, j, c, d⟩ := z
  obtain ⟨a', b', i', j', c', d'⟩ := z'
  simp only at e; subst e
  have v0 := v; have v0' := v'
  obtain ⟨q1, q2, g, n, l, r⟩ := v
  obtain ⟨q1', q2', g', n', l', r'⟩ := v'
  obtain ⟨ea, eb⟩ := Opt.uniq S (by omega) (S.opt_of_act v0 h le_rfl q1) (S.opt_of_act v0' h' le_rfl q1')
  subst ea; subst eb
  -- the later end of one piece is impossible if the other goes on
  have key : ∀ {j j' : ℕ} {c c' d d' : Option (A ⊕ B)}, S.Valid (a, b, i, j, c, d) → S.Valid (a, b, i, j', c', d') → S.Act (a, b, i, j, c, d) R →
      S.Act (a, b, i, j', c', d') R → ¬ j < j' := by
    intro j j' c c' d d' v v' h h' lt
    obtain ⟨q1, _, _, _, _, r⟩ := v
    have O := S.opt_of_act v' h' (k := j + 1) (by omega) (by omega)
    have nf : ¬ S.Free (j + 1) (j + 1 = M) i a b := by
      have := v'.2.1
      rintro (h | h | h)
      · omega
      · exact h (v'.2.2.2.1 (j + 1) (by omega) (by omega)).1
      · exact h O.2.2.2.1
    rcases r with ⟨_, r⟩ | ⟨_, e, r, w⟩
    · exact nf r
    · exact O.2.2.2.2 e (h.1 (by simp [Def, r])) w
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
  have O := S.oo_spec R k
  set a := (S.oo R k).1
  set b := (S.oo R k).2
  let P : ℕ → Prop := fun m => S.x m = S.x k ∧ S.Opt R m a b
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
  have en : ∀ n, n < M → S.x n = S.x k → S.NV n a b → ¬ P n → ∃ e ∈ R, S.viol n a b e ∧ ∀ e' ∈ R, S.viol n a b e' → rk e ≤ rk e' := by
    intro n hn hx hv hP
    have : ∃ e ∈ R, S.viol n a b e := by
      by_contra hc
      push Not at hc
      exact hP ⟨hx, O.1, O.2.1, O.2.2.1, hv, hc⟩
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
  refine ⟨(a, b, i, j, c, d), ⟨by omega, jM, O.2.2.1, fun m h1 h2 => ⟨(PP m h1 h2).1.trans xi.symm, (PP m h1 h2).2.2.2.2.1⟩, c1, d1⟩, ⟨?_, ?_⟩, ik, kj⟩
  · intro e he
    simp only [Def, mem_union, mem_image, Option.mem_toFinset, Option.mem_def] at he
    rcases he with (⟨a', h, rfl⟩ | ⟨b', h, rfl⟩) | h | h
    · exact O.1 a' h
    · exact O.2.1 b' h
    · exact c2 e h
    · exact d2 e h
  · refine disjoint_left.mpr fun e he hR => ?_
    rcases S.mem_Con.mp he with ⟨m, h1, h2, w⟩ | ⟨f, h1, w, l⟩ | ⟨f, h1, w, l⟩
    · exact (PP m h1 h2).2.2.2.2.2 e hR w
    · exact absurd (c3 f h1 e hR w) (not_le.mpr l)
    · exact absurd (d3 f h1 e hR w) (not_le.mpr l)

/-- a piece holds at most one member more than its conflict list is long -/
lemma piece {z : Cfg A B} (v : S.Valid z) : (Icc z.2.2.1 z.2.2.2.1).card ≤ 1 + (S.Con z).card := by
  classical
  obtain ⟨a, b, i, j, c, d⟩ := z
  obtain ⟨q1, q2, g, n, _⟩ := v
  simp only
  have w : ∀ k ∈ Icc i j, (some (S.a k) = a ∧ some (S.b k) = b) ∨ Sum.inl (S.a k) ∈ S.Con (a, b, i, j, c, d) ∨ Sum.inr (S.b k) ∈ S.Con (a, b, i, j, c, d) := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    obtain ⟨t1, t2⟩ := S.top k (by omega)
    rcases (t2 a b g).lt_or_eq with l | l
    · right
      rcases S.ex k (by omega) _ _ _ _ g t1 l with h | h
      · exact Or.inl (S.mem_Con.mpr (Or.inl ⟨k, h1, h2, h⟩))
      · exact Or.inr (S.mem_Con.mpr (Or.inl ⟨k, h1, h2, h⟩))
    · obtain ⟨e1, e2⟩ := S.ne k (by omega) _ _ _ _ g t1 l
      exact Or.inl ⟨e1.symm, e2.symm⟩
  let f : ℕ → Option (A ⊕ B) := fun k => if some (S.a k) = a ∧ some (S.b k) = b then none else
    if Sum.inl (S.a k) ∈ S.Con (a, b, i, j, c, d) then some (.inl (S.a k)) else some (.inr (S.b k))
  have xx : ∀ k ∈ Icc i j, ∀ l ∈ Icc i j, S.x k = S.x l := fun k hk l hl =>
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

variable [DecidableEq X]
noncomputable def V : Finset (Cfg A B) := by
  classical exact (univ ×ˢ univ ×ˢ range M ×ˢ range M ×ˢ univ ×ˢ univ : Finset (Cfg A B)).filter S.Valid

lemma mem_V {z : Cfg A B} : z ∈ S.V ↔ S.Valid z := by
  unfold V
  simp only [mem_filter, mem_product, mem_univ, true_and, mem_range, and_true, and_iff_right_iff_imp]
  rintro ⟨h1, h2, _⟩; exact ⟨lt_of_le_of_lt h1 h2, h2⟩

open Classical in
/-- number of pieces of one sample; `K` = number of hubs -/
lemma pieces (R : Finset (A ⊕ B)) : (S.V.filter fun z => S.Act z R).card ≤ 1 + 2 * ((range M).image S.x).card + (R.card + 2) ^ 2 := by
  classical
  have c1 := ds S.x ((range M).image S.x) M (fun k h => mem_image_of_mem _ (mem_range.mpr h)) S.pX
  have c2 := S.changes R
  set W1 := (range M).filter fun k => k + 1 < M ∧ S.x k ≠ S.x (k + 1)
  set W2 := (range M).filter fun k => k + 1 < M ∧ S.oo R k ≠ S.oo R (k + 1)
  have hc : (S.V.filter fun z => S.Act z R).card ≤ (insert 0 ((W1 ∪ W2).image (· + 1))).card := by
    refine card_le_card_of_injOn (fun z => z.2.2.1) (fun z hz => ?_) fun z hz z' hz' e => ?_
    · obtain ⟨v, h⟩ := mem_filter.mp hz
      have v := S.mem_V.mp v
      obtain ⟨a, b, i, j, c, d⟩ := z
      have O := S.opt_of_act v h le_rfl v.1
      obtain ⟨q1, q2, g, n, l, _⟩ := v
      simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_image]
      by_cases i0 : i = 0
      · exact Or.inl i0
      right
      refine ⟨i - 1, ?_, by omega⟩
      have e1 : i - 1 + 1 = i := by omega
      by_cases hx : S.x (i - 1) = S.x i
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, fun e => ?_⟩)
        rw [e1] at e
        obtain ⟨u1, u2⟩ := Opt.uniq S (by omega) O (S.oo_spec R i)
        have O' := S.oo_spec R (i - 1)
        rw [e, ← u1, ← u2] at O'
        rcases l with ⟨_, l⟩ | ⟨_, f, l, w⟩
        · rcases l with l | l | l
          · exact i0 l
          · exact l hx
          · exact l O'.2.2.2.1
        · exact O'.2.2.2.2 f (h.1 (by simp only [Def]; simp [show c = some f from l])) w
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by rw [e1]; exact hx⟩)
    · obtain ⟨v, h⟩ := mem_filter.mp hz
      obtain ⟨v', h'⟩ := mem_filter.mp hz'
      exact S.act_inj (S.mem_V.mp v) (S.mem_V.mp v') h h' e
  have c3 := card_insert_le 0 ((W1 ∪ W2).image (· + 1))
  have c4 := card_image_le (s := W1 ∪ W2) (f := (· + 1))
  have c5 := card_union_le W1 W2
  have c6 : 4 * ((LA R).card * (LB R).card) ≤ (R.card + 2) ^ 2 := by
    have := card_L R
    have h2 : 4 * ((LA R).card * (LB R).card) ≤ ((LA R).card + (LB R).card) ^ 2 := by
      zify; nlinarith [sq_nonneg (((LA R).card : ℤ) - (LB R).card)]
    exact h2.trans (Nat.pow_le_pow_left this 2)
  omega

open Classical in
/-- mean number of pieces of a random sample -/
lemma mean {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : ∑ z ∈ S.V, ∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt q univ R ≤
    9 + 2 * (((range M).image S.x).card : ℝ) + 2 * (((Fintype.card A + Fintype.card B : ℕ) : ℝ) * q + (((Fintype.card A + Fintype.card B : ℕ) : ℝ) * q) ^ 2) := by
  have CN : (univ : Finset (A ⊕ B)).card = Fintype.card A + Fintype.card B := by rw [card_univ, Fintype.card_sum]
  have s := second q h0 (univ : Finset (A ⊕ B))
  rw [CN] at s
  have t := wt_sum q (univ : Finset (A ⊕ B))
  have e : ∑ z ∈ S.V, ∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt q univ R =
      ∑ R ∈ (univ : Finset (A ⊕ B)).powerset, wt q univ R * ((S.V.filter fun z => S.Act z R).card : ℝ) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun R _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [e]
  have b : ∀ R ∈ (univ : Finset (A ⊕ B)).powerset, wt q univ R * ((S.V.filter fun z => S.Act z R).card : ℝ) ≤
      (9 + 2 * (((range M).image S.x).card : ℝ)) * wt q univ R + 2 * (wt q univ R * (R.card : ℝ) ^ 2) := fun R _ => by
    have h : ((S.V.filter fun z => S.Act z R).card : ℝ) ≤ 1 + 2 * (((range M).image S.x).card : ℝ) + ((R.card : ℝ) + 2) ^ 2 := by exact_mod_cast S.pieces R
    have w := wt_nonneg h0 h1 (univ : Finset (A ⊕ B)) R
    have := mul_le_mul_of_nonneg_left h w
    nlinarith [mul_nonneg w (sq_nonneg ((R.card : ℝ) - 2))]
  refine (sum_le_sum b).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, t]
  linarith

/-- **Theorem 4 of P1062, combinatorial form** -/
theorem bound : (M : ℝ) ≤ 500 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt ((range M).image S.x).card := by
  classical
  by_cases h0 : M = 0
  · have : (M : ℝ) = 0 := by exact_mod_cast h0
    rw [this]; positivity
  have h0 : 0 < M := Nat.pos_of_ne_zero h0
  have K1 : 1 ≤ ((range M).image S.x).card := card_pos.mpr ⟨S.x 0, mem_image_of_mem _ (mem_range.mpr h0)⟩
  have KM : ((range M).image S.x).card ≤ M := by have := card_image_le (s := range M) (f := S.x); rwa [card_range] at this
  have MN : M ≤ (Fintype.card A + Fintype.card B) ^ 2 := by
    have : (range M).card ≤ (univ : Finset (A × B)).card := card_le_card_of_injOn (fun k => (S.a k, S.b k)) (fun _ _ => mem_coe.mpr (mem_univ _))
      fun k hk l hl e => S.fx k l (mem_range.mp hk) (mem_range.mp hl) (Prod.ext_iff.mp e).1 (Prod.ext_iff.mp e).2
    rw [card_range, card_univ, Fintype.card_prod] at this
    refine this.trans ?_
    nlinarith
  have me := fun (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) => S.mean h0 h1
  generalize ((range M).image S.x).card = K at *
  generalize Fintype.card A + Fintype.card B = N at *
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast K1
  have kn : (K : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast KM.trans MN
  have n0 : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg (α := ℝ) N).lt_or_eq with h | h
    · exact h
    · rw [← h] at kn; linarith
  set s := Real.sqrt K with hs
  have ss : s * s = K := Real.mul_self_sqrt (by linarith)
  have s1 : 1 ≤ s := Real.one_le_sqrt.mpr k1
  have sn : s ≤ N := by rw [hs]; exact Real.sqrt_le_iff.mpr ⟨n0.le, kn⟩
  have sK : s ≤ K := by nlinarith
  set p := s / N with hp
  have p0 : 0 < p := div_pos (by linarith) n0
  have p1 : p ≤ 1 := (div_le_one n0).mpr sn
  have Np : N * p = s := by rw [hp]; field_simp
  have m1 := me p p0.le p1
  have m2 := me (p / 2) (by linarith) (by linarith)
  rw [Np] at m1
  rw [show (N : ℝ) * (p / 2) = s / 2 by rw [← Np]; ring] at m2
  have a1 : ∀ R ∈ (univ : Finset (A ⊕ B)).powerset, wt p univ R * (M : ℝ) ≤ wt p univ R * ∑ z ∈ S.V.filter fun z => S.Act z R, (1 + ((S.Con z).card : ℝ)) := fun R _ => by
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg p0.le p1 _ _)
    have h1 : (range M).card ≤ ((S.V.filter fun z => S.Act z R).biUnion fun z => Icc z.2.2.1 z.2.2.2.1).card := card_le_card fun k hk => by
      obtain ⟨z, v, h, h1, h2⟩ := S.cover R (mem_range.mp hk)
      exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨S.mem_V.mpr v, h⟩, mem_Icc.mpr ⟨h1, h2⟩⟩
    have h2 : M ≤ ∑ z ∈ S.V.filter fun z => S.Act z R, (1 + (S.Con z).card) := by
      rw [card_range] at h1
      exact h1.trans (card_biUnion_le.trans (sum_le_sum fun z hz => S.piece (S.mem_V.mp (mem_filter.mp hz).1)))
    exact_mod_cast h2
  have a2 := sum_le_sum a1
  rw [← sum_mul, wt_sum, one_mul] at a2
  have a3 : ∑ R ∈ (univ : Finset (A ⊕ B)).powerset, wt p univ R * ∑ z ∈ S.V.filter fun z => S.Act z R, (1 + ((S.Con z).card : ℝ)) =
      ∑ z ∈ S.V, ((∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt p univ R) + (∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt p univ R) * ((S.Con z).card : ℝ)) := by
    simp only [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun R _ => ?_
    by_cases h : S.Act z R <;> simp [h]; ring
  rw [a3, sum_add_distrib] at a2
  have a4 : ∑ z ∈ S.V, (∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt p univ R) * ((S.Con z).card : ℝ) ≤
      2 ^ (4 + 1) / p * ∑ z ∈ S.V, ∑ R ∈ (univ : Finset (A ⊕ B)).powerset.filter (S.Act z), wt (p / 2) univ R := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => one_config (D := Def z) (I := S.Con z) (S.Act z) 4 (card_Def z) (subset_univ _) (fun R _ h => h)
      (fun R _ h R' h' hD => ⟨hD, h.2.mono_right h'⟩) p0 p1
  have e1 : 9 + 2 * (K : ℝ) + 2 * (s + s ^ 2) ≤ 15 * K := by nlinarith
  have e2 : 9 + 2 * (K : ℝ) + 2 * (s / 2 + (s / 2) ^ 2) ≤ 15 * K := by nlinarith
  have ip : 1 / p = N / s := by rw [hp, one_div_div]
  have i1 : 1 ≤ N / s := (one_le_div (by linarith)).mpr sn
  have a5 := a4.trans (mul_le_mul_of_nonneg_left (m2.trans e2) (by positivity))
  have a6 : (2 : ℝ) ^ (4 + 1) / p * (15 * K) = 480 * (N / s * K) := by rw [← ip]; ring
  have a7 : N / s * (K : ℝ) = N * s := by rw [← ss]; field_simp
  have a8 : (K : ℝ) ≤ N / s * K := by nlinarith
  rw [a6] at a5
  rw [a7] at a5 a8
  nlinarith
end Run
end Shapes.Bend
#print axioms Shapes.Bend.Run.bound
