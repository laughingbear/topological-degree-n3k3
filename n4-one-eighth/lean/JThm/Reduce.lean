import JThm.Statement

/-!
# Theorem J, the reduction to families sorted by `b` (steps (a) to (c) of case I), in terms of order only
-/
open Finset
namespace Shapes.JThm

/-- cutting an ordered finite set into windows with at most `w` elements -/
lemma cut {β : Type} (S : Finset β) (τ : β → ℝ) (inj : ∀ m ∈ S, ∀ m' ∈ S, τ m = τ m' → m = m') (w : ℕ) (hw : 0 < w) :
    ∃ κ : β → ℕ, (∀ m ∈ S, ∀ m' ∈ S, τ m ≤ τ m' → κ m ≤ κ m') ∧ (∀ k, (S.filter fun m => κ m = k).card ≤ w) ∧ ∀ m ∈ S, κ m < S.card / w + 1 := by
  classical
  let r : β → ℕ := fun m => (S.filter fun m' => τ m' < τ m).card
  refine ⟨fun m => r m / w, fun m _ m' _ h => ?_, fun k => ?_, fun m _ => ?_⟩
  · refine Nat.div_le_div_right (card_le_card fun x hx => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, h2.trans_le h⟩
  · have : (S.filter fun m => r m / w = k).card ≤ (Finset.Ico (k * w) (k * w + w)).card := by
      refine card_le_card_of_injOn r (fun m hm => ?_) fun m hm m' hm' h => ?_
      · have h2 := (mem_filter.mp hm).2
        have a := Nat.div_add_mod (r m) w
        have b := Nat.mod_lt (r m) hw
        rw [h2, mul_comm] at a
        exact mem_coe.mpr (mem_Ico.mpr ⟨Nat.le.intro a, a.symm.trans_lt (Nat.add_lt_add_left b _)⟩)
      · have h1 := (mem_filter.mp hm).1
        have h1' := (mem_filter.mp hm').1
        have lt : ∀ {x y}, x ∈ S → y ∈ S → τ x < τ y → r x < r y := fun {x y} hx _ hxy =>
          card_lt_card ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hxy⟩, fun hh => lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨hx, hxy⟩))).2⟩
        rcases lt_trichotomy (τ m) (τ m') with o | o | o
        · exact absurd h (lt h1 h1' o).ne
        · exact inj _ h1 _ h1' o
        · exact absurd h (lt h1' h1 o).ne'
    simpa using this
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (card_le_card (filter_subset _ _)))

/-- a threshold that cuts off at least `c` and at most `c + n` elements -/
lemma cutoff {β : Type} (V : Finset β) (σ : β → ℝ) (n : ℕ) (lv : ∀ s, (V.filter fun m => σ m = s).card ≤ n) (c : ℝ) (c0 : 0 < c) (hc : c ≤ V.card) :
    ∃ a : ℝ, c ≤ ((V.filter fun m => σ m ≤ a).card : ℝ) ∧ ((V.filter fun m => σ m ≤ a).card : ℝ) ≤ c + n := by
  classical
  let A := V.filter fun x => c ≤ ((V.filter fun m => σ m ≤ σ x).card : ℝ)
  have ne : V.Nonempty := card_pos.mp (by have := c0.trans_le hc; exact_mod_cast this)
  have hA : A.Nonempty := by
    obtain ⟨x, hx, h⟩ := V.exists_max_image σ ne
    refine ⟨x, mem_filter.mpr ⟨hx, ?_⟩⟩
    rwa [filter_true_of_mem h]
  obtain ⟨x, hx, h⟩ := A.exists_min_image σ hA
  refine ⟨σ x, (mem_filter.mp hx).2, ?_⟩
  have lt : ((V.filter fun m => σ m < σ x).card : ℝ) ≤ c := by
    rcases (V.filter fun m => σ m < σ x).eq_empty_or_nonempty with e | e
    · rw [e]; simpa using c0.le
    · obtain ⟨y, hy, hm⟩ := exists_max_image _ σ e
      obtain ⟨y1, y2⟩ := mem_filter.mp hy
      have : y ∉ A := fun hh => absurd (h y hh) (not_le.mpr y2)
      have : ¬ c ≤ ((V.filter fun m => σ m ≤ σ y).card : ℝ) := fun hh => this (mem_filter.mpr ⟨y1, hh⟩)
      refine le_trans (Nat.cast_le.mpr (card_le_card fun z hz => ?_)) (not_le.mp this).le
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, hm z hz⟩
  have : (V.filter fun m => σ m ≤ σ x).card ≤ (V.filter fun m => σ m < σ x).card + (V.filter fun m => σ m = σ x).card := by
    refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
    obtain ⟨h1, h2⟩ := mem_filter.mp hz
    rcases h2.lt_or_eq with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨h1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h1, h⟩)
  have := (Nat.cast_le (α := ℝ)).mpr (this.trans (Nat.add_le_add_left (lv (σ x)) _))
  push_cast at this
  linarith

/-- three levels: more than `6n` elements split into an upper and a middle part, each at least a third, and a lower part that is not empty -/
lemma thirds {β : Type} (V : Finset β) (σ : β → ℝ) (n : ℕ) (lv : ∀ s, (V.filter fun m => σ m = s).card ≤ n) (big : 6 * n < V.card) :
    ∃ a b : ℝ, V.card ≤ 3 * (V.filter fun m => σ m ≤ a).card ∧ V.card ≤ 3 * (V.filter fun m => a < σ m ∧ σ m ≤ b).card ∧ ∃ m ∈ V, b < σ m := by
  classical
  have big' : 6 * (n : ℝ) < V.card := by exact_mod_cast big
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨a, a1, a2⟩ := cutoff V σ n lv (V.card / 3) (by linarith) (by linarith)
  let V' := V.filter fun m => a < σ m
  have e : ((V.filter fun m => σ m ≤ a).card : ℝ) + V'.card = V.card := by
    have := card_filter_add_card_filter_not (s := V) fun m => σ m ≤ a
    simp only [not_le] at this
    exact_mod_cast this
  obtain ⟨b, b1, b2⟩ := cutoff V' σ n (fun s => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (lv s)) (V.card / 3) (by linarith) (by linarith)
  have e2 : V'.filter (fun m => σ m ≤ b) = V.filter fun m => a < σ m ∧ σ m ≤ b := by rw [filter_filter]
  refine ⟨a, b, ?_, ?_, ?_⟩
  · have : (V.card : ℝ) ≤ 3 * (V.filter fun m => σ m ≤ a).card := by linarith
    exact_mod_cast this
  · rw [← e2]
    have : (V.card : ℝ) ≤ 3 * (V'.filter fun m => σ m ≤ b).card := by linarith
    exact_mod_cast this
  · by_contra hh; push Not at hh
    have : V'.filter (fun m => σ m ≤ b) = V' := filter_true_of_mem fun m hm => hh m (mem_filter.mp hm).1
    rw [this] at b2
    linarith

variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X]

/-- what is used of a set `S` of members whose `b`'s are all interior; `τ` = height (or minus height), `σ` = slope of `q` (small = high) -/
structure Ord (S : Finset (P × Q × X)) (τ : P × Q × X → ℝ) (σ : Q → ℝ) : Prop where
  dis : Disj S
  inj : ∀ m ∈ S, ∀ m' ∈ S, τ m = τ m' → m = m'
  sl : ∀ m ∈ S, ∀ m' ∈ S, σ m.2.1 = σ m'.2.1 → m.2.1 = m'.2.1
  ret : ∀ b ∈ S, ∀ z ∈ S, ∀ c ∈ S, b.2.2 = c.2.2 → τ b < τ z → τ z < τ c → ¬ (σ z.2.1 < σ b.2.1 ∧ σ z.2.1 < σ c.2.1)
  lev : ∀ z ∈ S, ∀ u ∈ S, ∀ z' ∈ S, ∀ j ∈ S, z.1 = z'.1 → τ z < τ u → τ u < τ z' → ¬ (σ z.2.1 < σ j.2.1 ∧ σ z'.2.1 < σ j.2.1 ∧ σ j.2.1 < σ u.2.1)

omit [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X] in
lemma Ord.sub {S T : Finset (P × Q × X)} {τ : P × Q × X → ℝ} {σ : Q → ℝ} (O : Ord S τ σ) (h : T ⊆ S) : Ord T τ σ :=
  ⟨fun m hm m' hm' => O.dis m (h hm) m' (h hm'), fun m hm m' hm' => O.inj m (h hm) m' (h hm'), fun m hm m' hm' => O.sl m (h hm) m' (h hm'),
    fun b hb z hz c hc => O.ret b (h hb) z (h hz) c (h hc), fun a ha b hb c hc d hd => O.lev a (h ha) b (h hb) c (h hc) d (h hd)⟩

omit [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X] in
lemma Ord.neg {S : Finset (P × Q × X)} {τ : P × Q × X → ℝ} {σ : Q → ℝ} (O : Ord S τ σ) : Ord S (fun m => - τ m) σ :=
  ⟨O.dis, fun m hm m' hm' h => O.inj m hm m' hm' (neg_injective h), O.sl,
    fun b hb z hz c hc e h1 h2 h => O.ret c hc z hz b hb e.symm (neg_lt_neg_iff.mp h2) (neg_lt_neg_iff.mp h1) ⟨h.2, h.1⟩,
    fun a ha b hb c hc d hd e h1 h2 h => O.lev c hc b hb a ha d hd e.symm (neg_lt_neg_iff.mp h2) (neg_lt_neg_iff.mp h1) ⟨h.2.1, h.1, h.2.2⟩⟩

/-- sorted by `b`, with respect to `τ` -/
def SortedBy (M : Finset (P × Q × X)) (τ : P × Q × X → ℝ) : Prop :=
  ∀ m1 ∈ M, ∀ m2 ∈ M, ∀ m3 ∈ M, τ m1 < τ m2 → τ m2 < τ m3 → m1.2.1 = m3.2.1 → m2.2.1 = m1.2.1

omit [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X] in
lemma SortedBy.neg {M : Finset (P × Q × X)} {τ : P × Q × X → ℝ} (h : SortedBy M fun m => - τ m) : SortedBy M τ :=
  fun m1 h1 m2 h2 m3 h3 o1 o2 e => (h m3 h3 m2 h2 m1 h1 (neg_lt_neg o2) (neg_lt_neg o1) e.symm).trans e.symm

/-- along each hub the rank of `q` rises -/
def Rising (T : Finset (P × Q × X)) (τ : P × Q × X → ℝ) (σ : Q → ℝ) : Prop := ∀ m ∈ T, ∀ m' ∈ T, m.2.2 = m'.2.2 → τ m < τ m' → σ m'.2.1 < σ m.2.1

omit [Fintype P] [Fintype Q] [Fintype X] [DecidableEq P] [DecidableEq Q] [DecidableEq X] in
/-- step (a): along each hub the ranks fall, then rise; one of the two parts holds half of the set -/
lemma Ord.half {S : Finset (P × Q × X)} {τ : P × Q × X → ℝ} {σ : Q → ℝ} (O : Ord S τ σ) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧ (Rising T τ σ ∨ Rising T (fun m => - τ m) σ) := by
  classical
  let R := S.filter fun m => ∀ m' ∈ S, m.2.2 = m'.2.2 → τ m < τ m' → σ m'.2.1 < σ m.2.1
  let F := S.filter fun m => ∀ m' ∈ S, m.2.2 = m'.2.2 → - τ m < - τ m' → σ m'.2.1 < σ m.2.1
  have cov : S ⊆ R ∪ F := fun m hm => by
    by_contra hh
    simp only [R, F, mem_union, mem_filter, hm, true_and, not_or] at hh
    push Not at hh
    obtain ⟨⟨c, hc, e1, o1, s1⟩, b, hb, e2, o2, s2⟩ := hh
    have ne : ∀ {y}, y ∈ S → m.2.2 = y.2.2 → σ m.2.1 ≤ σ y.2.1 → τ m ≠ τ y → σ m.2.1 < σ y.2.1 := fun {y} hy e s o => lt_of_le_of_ne s fun h => by
      have q := O.sl m hm y hy h
      have : m = y := by by_contra hn; exact (O.dis m hm y hy hn).2.2 ⟨q, e⟩
      exact o (by rw [this])
    exact O.ret b hb m hm c hc (e2.symm.trans e1) (neg_lt_neg_iff.mp o2) o1 ⟨ne hb e2 s2 (neg_lt_neg_iff.mp o2).ne', ne hc e1 s1 o1.ne⟩
  have c := (card_le_card cov).trans (card_union_le _ _)
  rcases le_total F.card R.card with h | h
  · exact ⟨R, filter_subset _ _, by omega, Or.inl fun m hm m' hm' e o => (mem_filter.mp hm).2 m' (mem_filter.mp hm').1 e o⟩
  · exact ⟨F, filter_subset _ _, by omega, Or.inr fun m hm m' hm' e o => (mem_filter.mp hm).2 m' (mem_filter.mp hm').1 e o⟩

/-- **steps (b), (c)**: a rising set is small when all its sorted subsets are; `w` = window size, `μ` a parameter -/
theorem Ord.windows {T : Finset (P × Q × X)} {τ : P × Q × X → ℝ} {σ : Q → ℝ} (O : Ord T τ σ) (R : Rising T τ σ) (n w : ℕ) (hw : 0 < w)
    (hP : Fintype.card P ≤ n) (hQ : Fintype.card Q ≤ n) (hX : Fintype.card X ≤ n) (G : ℝ) (hG : ∀ T' ⊆ T, SortedBy T' τ → (T'.card : ℝ) ≤ G) (μ : ℝ) (hμ : 0 < μ) :
    (T.card : ℝ) ≤ (T.card / w + 1) * (G + 6 * n) + 2 * w / μ ^ 2 + 3 * μ * n ^ 2 := by
  classical
  obtain ⟨κ, k1, k2, k3⟩ := cut T τ O.inj w hw
  have before : ∀ {m m'}, m ∈ T → m' ∈ T → κ m < κ m' → τ m < τ m' := fun {m m'} h h' o => by
    by_contra hh; exact absurd (k1 m' h' m h (not_lt.mp hh)) (not_le.mpr o)
  set r := T.card / w + 1 with hr
  let W : ℕ → Finset (P × Q × X) := fun k => T.filter fun m => κ m = k ∧ ∀ m' ∈ T, m'.2.2 = m.2.2 → k ≤ κ m'
  let Go : ℕ → Finset (P × Q × X) := fun k => T.filter fun m => κ m = k ∧ ∃ m' ∈ T, m'.2.2 = m.2.2 ∧ κ m' < k
  have hW : ∀ {k m}, m ∈ W k → m ∈ T ∧ κ m = k ∧ ∀ m' ∈ T, m'.2.2 = m.2.2 → k ≤ κ m' := fun h => mem_filter.mp h
  -- (c): the other members of a window are sorted
  have good : ∀ k, ((Go k).card : ℝ) ≤ G := fun k => by
    refine hG _ (filter_subset _ _) ?_
    have mono : ∀ m1 ∈ Go k, ∀ m2 ∈ Go k, τ m1 < τ m2 → σ m2.2.1 ≤ σ m1.2.1 := fun m1 h1 m2 h2 o => by
      obtain ⟨t1, e1, _⟩ := mem_filter.mp h1
      obtain ⟨t2, e2, b, hb, eb, ob⟩ := mem_filter.mp h2
      by_contra hh; push Not at hh
      have o1 : τ b < τ m1 := before hb t1 (by rw [e1]; exact ob)
      have s := R b hb m2 t2 eb (o1.trans o)
      exact O.ret b hb m1 t1 m2 t2 eb o1 o ⟨hh.trans s, hh⟩
    intro m1 h1 m2 h2 m3 h3 o1 o2 e
    have a := mono m1 h1 m2 h2 o1
    have b := mono m2 h2 m3 h3 o2
    rw [← e] at b
    exact O.sl m2 (mem_filter.mp h2).1 m1 (mem_filter.mp h1).1 (le_antisymm a b)
  -- the hubs that start in a window
  let H : ℕ → Finset X := fun k => (W k).image fun m => m.2.2
  let h : ℕ → ℝ := fun k => ((H k).card : ℝ)
  have h0 : ∀ k, 0 ≤ h k := fun k => Nat.cast_nonneg _
  have hsum : ∑ k ∈ range r, h k ≤ n := by
    have dj : ∀ k ∈ range r, ∀ l ∈ range r, k ≠ l → Disjoint (H k) (H l) := fun k _ l _ hne => by
      rw [disjoint_left]; intro x hx hx'
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      obtain ⟨m', hm', e⟩ := mem_image.mp hx'
      have a := (hW hm).2.2 m' (hW hm').1 e
      have b := (hW hm').2.2 m (hW hm).1 e.symm
      rw [(hW hm').2.1] at a; rw [(hW hm).2.1] at b
      exact hne (le_antisymm a b)
    have : ∑ k ∈ range r, (H k).card ≤ n := by
      rw [← card_biUnion dj]; exact (card_le_univ _).trans hX
    show ∑ k ∈ range r, ((H k).card : ℝ) ≤ n
    exact_mod_cast this
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have Ww : ∀ k, ((W k).card : ℝ) ≤ w := fun k => by
    refine (Nat.cast_le.mpr (card_le_card fun m hm => ?_)).trans (Nat.cast_le.mpr (k2 k))
    exact mem_filter.mpr ⟨(hW hm).1, (hW hm).2.1⟩
  -- the three levels in a window
  have lv : ∀ k s, ((W k).filter fun m => σ m.2.1 = s).card ≤ n := fun k s => by
    refine (card_le_card_of_injOn (fun m => m.1) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' e => ?_).trans (card_univ.trans_le hP)
    obtain ⟨a1, a2⟩ := mem_filter.mp hm
    obtain ⟨b1, b2⟩ := mem_filter.mp hm'
    by_contra hn
    exact (O.dis m (hW a1).1 m' (hW b1).1 hn).1 ⟨e, O.sl m (hW a1).1 m' (hW b1).1 (a2.trans b2.symm)⟩
  have th : ∀ k, ∃ a b : ℝ, 6 * n < (W k).card → (W k).card ≤ 3 * ((W k).filter fun m => σ m.2.1 ≤ a).card ∧
      (W k).card ≤ 3 * ((W k).filter fun m => a < σ m.2.1 ∧ σ m.2.1 ≤ b).card ∧ ∃ m ∈ W k, b < σ m.2.1 := fun k => by
    by_cases big : 6 * n < (W k).card
    · obtain ⟨a, b, t⟩ := thirds (W k) (fun m => σ m.2.1) n (lv k) big
      exact ⟨a, b, fun _ => t⟩
    · exact ⟨0, 0, fun hh => absurd hh big⟩
  choose a b hab using th
  let L := (range r).filter fun k => 6 * n < (W k).card
  let A : ℕ → Finset P := fun k => ((W k).filter fun m => σ m.2.1 ≤ a k).image fun m => m.1
  let D : ℕ → Finset Q := fun k => ((W k).filter fun m => a k < σ m.2.1 ∧ σ m.2.1 ≤ b k).image fun m => m.2.1
  have cA : ∀ k, ((W k).filter fun m => σ m.2.1 ≤ a k).card ≤ (H k).card * (A k).card := fun k => by
    rw [← card_product]
    refine card_le_card_of_injOn (fun m => (m.2.2, m.1)) (fun m hm => ?_) fun m hm m' hm' e => ?_
    · exact mem_coe.mpr (mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mp hm).1, mem_image_of_mem _ hm⟩)
    · by_contra hn
      exact (O.dis m (hW (mem_filter.mp hm).1).1 m' (hW (mem_filter.mp hm').1).1 hn).2.1 ⟨(Prod.mk.inj e).2, (Prod.mk.inj e).1⟩
  have cD : ∀ k, ((W k).filter fun m => a k < σ m.2.1 ∧ σ m.2.1 ≤ b k).card ≤ (H k).card * (D k).card := fun k => by
    rw [← card_product]
    refine card_le_card_of_injOn (fun m => (m.2.2, m.2.1)) (fun m hm => ?_) fun m hm m' hm' e => ?_
    · exact mem_coe.mpr (mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mp hm).1, mem_image_of_mem _ hm⟩)
    · by_contra hn
      exact (O.dis m (hW (mem_filter.mp hm).1).1 m' (hW (mem_filter.mp hm').1).1 hn).2.2 ⟨(Prod.mk.inj e).2, (Prod.mk.inj e).1⟩
  -- a pair `(a, b)` occurs in at most two windows
  have pairs2 : ∑ k ∈ L, (A k).card * (D k).card ≤ 2 * (n * n) := by
    have e : ∀ k ∈ L, (A k).card * (D k).card = ∑ f : P × Q, if f ∈ A k ×ˢ D k then 1 else 0 := fun k _ => by
      rw [← card_product, ← card_filter]; congr 1; ext f; simp
    rw [sum_congr rfl e, sum_comm]
    have : ∀ f ∈ (univ : Finset (P × Q)), (∑ k ∈ L, if f ∈ A k ×ˢ D k then 1 else 0) ≤ 2 := fun f _ => by
      rw [← card_filter]
      by_contra hh; push Not at hh
      have tri : ∀ x y z, x ∈ L → y ∈ L → z ∈ L → f ∈ A x ×ˢ D x → f ∈ A z ×ˢ D z → f ∈ A y ×ˢ D y → x < y → y < z → False := fun x y z hx hy hz fx fz fy xy yz => by
        obtain ⟨fx1, fx2⟩ := mem_product.mp fx
        obtain ⟨fz1, fz2⟩ := mem_product.mp fz
        obtain ⟨_, fy2⟩ := mem_product.mp fy
        obtain ⟨m1, u1, v1⟩ := mem_image.mp fx1
        obtain ⟨m3, u3, v3⟩ := mem_image.mp fz1
        obtain ⟨d1, u4, v4⟩ := mem_image.mp fx2
        obtain ⟨d3, u5, v5⟩ := mem_image.mp fz2
        obtain ⟨d2, u6, v6⟩ := mem_image.mp fy2
        obtain ⟨_, _, u, hu, su⟩ := hab y (mem_filter.mp hy).2
        obtain ⟨u1, w1⟩ := mem_filter.mp u1
        obtain ⟨u3, w3⟩ := mem_filter.mp u3
        obtain ⟨u4, w4⟩ := mem_filter.mp u4
        obtain ⟨u5, w5⟩ := mem_filter.mp u5
        obtain ⟨u6, w6⟩ := mem_filter.mp u6
        refine O.lev m1 (hW u1).1 u (hW hu).1 m3 (hW u3).1 d1 (hW u4).1 (v1.trans v3.symm) (before (hW u1).1 (hW hu).1 ?_) (before (hW hu).1 (hW u3).1 ?_) ⟨w1.trans_lt w4.1, ?_, ?_⟩
        · rw [(hW u1).2.1, (hW hu).2.1]; exact xy
        · rw [(hW u3).2.1, (hW hu).2.1]; exact yz
        · rw [v4, ← v5]; exact w3.trans_lt w5.1
        · rw [v4, ← v6]; exact w6.2.trans_lt su
      obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp hh
      obtain ⟨x1, x2⟩ := mem_filter.mp hx
      obtain ⟨y1, y2⟩ := mem_filter.mp hy
      obtain ⟨z1, z2⟩ := mem_filter.mp hz
      rcases lt_or_gt_of_ne xy with p | p <;> rcases lt_or_gt_of_ne xz with q | q <;> rcases lt_or_gt_of_ne yz with s | s
      · exact tri x y z x1 y1 z1 x2 z2 y2 p s
      · exact tri x z y x1 z1 y1 x2 y2 z2 q s
      · omega
      · exact tri z x y z1 x1 y1 z2 y2 x2 q p
      · exact tri y x z y1 x1 z1 y2 z2 x2 p q
      · omega
      · exact tri y z x y1 z1 x1 y2 x2 z2 s q
      · exact tri z y x z1 y1 x1 z2 x2 y2 s p
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hP hQ)
  -- the starting members, window by window
  let pd : ℕ → ℝ := fun k => if k ∈ L then ((A k).card * (D k).card : ℕ) else 0
  have pd0 : ∀ k, 0 ≤ pd k := fun k => by dsimp only [pd]; split_ifs <;> positivity
  have pds : ∑ k ∈ range r, pd k ≤ 2 * n ^ 2 := by
    have : ∑ k ∈ range r, pd k = ∑ k ∈ L, (((A k).card * (D k).card : ℕ) : ℝ) := by
      rw [← sum_filter]; congr 1; ext k; simp only [L, mem_filter]; tauto
    rw [this, ← Nat.cast_sum]
    calc _ ≤ ((2 * (n * n) : ℕ) : ℝ) := Nat.cast_le.mpr pairs2
      _ = _ := by push_cast; ring
  have one : ∀ k ∈ range r, ((W k).card : ℝ) ≤ 6 * n + h k * (2 * w / (μ ^ 2 * n)) + 3 / 2 * (h k * n * μ + μ / 2 * pd k) := fun k hk => by
    have p0 := pd0 k
    have hk0 := h0 k
    have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    by_cases big : 6 * n < (W k).card
    swap
    · have : ((W k).card : ℝ) ≤ 6 * n := by exact_mod_cast not_lt.mp big
      have : 0 ≤ h k * (2 * w / (μ ^ 2 * n)) + 3 / 2 * (h k * n * μ + μ / 2 * pd k) := by positivity
      linarith
    have np : (0 : ℝ) < n := by
      rcases Nat.eq_zero_or_pos n with e | e
      · exfalso
        have := lv k
        have : W k = ∅ := by
          by_contra hne
          obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.mpr hne
          have := (lv k (σ m.2.1))
          rw [e, Nat.le_zero, card_eq_zero] at this
          exact notMem_empty m (this ▸ mem_filter.mpr ⟨hm, rfl⟩)
        rw [this, card_empty] at big; omega
      · exact_mod_cast e
    by_cases hv : μ ^ 2 * n / 2 < h k
    · have : (w : ℝ) ≤ h k * (2 * w / (μ ^ 2 * n)) := by
        have : (w : ℝ) = μ ^ 2 * n / 2 * (2 * w / (μ ^ 2 * n)) := by field_simp
        calc (w : ℝ) = _ := this
          _ ≤ _ := mul_le_mul_of_nonneg_right hv.le (by positivity)
      have := Ww k
      have : 0 ≤ 3 / 2 * (h k * n * μ + μ / 2 * pd k) := by positivity
      linarith
    push Not at hv
    obtain ⟨t1, t2, _⟩ := hab k big
    have q1 : ((W k).card : ℝ) ≤ 3 * (h k * (A k).card) := by
      have := t1.trans (Nat.mul_le_mul_left 3 (cA k))
      show ((W k).card : ℝ) ≤ 3 * (((H k).card : ℝ) * (A k).card)
      exact_mod_cast this
    have q2 : ((W k).card : ℝ) ≤ 3 * (h k * (D k).card) := by
      have := t2.trans (Nat.mul_le_mul_left 3 (cD k))
      show ((W k).card : ℝ) ≤ 3 * (((H k).card : ℝ) * (D k).card)
      exact_mod_cast this
    have pe : pd k = ((A k).card : ℝ) * (D k).card := by
      dsimp only [pd]; rw [if_pos (mem_filter.mpr ⟨hk, big⟩)]; push_cast; rfl
    have q3 : ((W k).card : ℝ) ^ 2 ≤ 9 * h k ^ 2 * pd k := by
      rw [pe, sq]
      calc _ ≤ 3 * (h k * (A k).card) * (3 * (h k * (D k).card)) := mul_le_mul q1 q2 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    have q4 : h k ^ 2 ≤ h k * n * μ * (μ / 2) := by nlinarith
    have q5 : ((W k).card : ℝ) ≤ 3 / 2 * (h k * n * μ + μ / 2 * pd k) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have := mul_le_mul_of_nonneg_right q4 p0
      nlinarith [sq_nonneg (h k * n * μ - μ / 2 * pd k)]
    have : 0 ≤ h k * (2 * w / (μ ^ 2 * n)) := by positivity
    linarith
  have bad : ∑ k ∈ range r, ((W k).card : ℝ) ≤ r * (6 * n) + 2 * w / μ ^ 2 + 3 * μ * n ^ 2 := by
    have t := sum_le_sum one
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_range, nsmul_eq_mul] at t
    have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    have t1 : (∑ k ∈ range r, h k) * (2 * w / (μ ^ 2 * n)) ≤ 2 * w / μ ^ 2 := by
      refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans ?_
      rcases n0.eq_or_lt with e | e
      · rw [← e]; simp; positivity
      · refine le_of_eq ?_; field_simp
    have t2 : (∑ k ∈ range r, h k) * n * μ ≤ n ^ 2 * μ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum n0) hμ.le
      linarith
    have t3 := mul_le_mul_of_nonneg_left pds (show 0 ≤ μ / 2 by positivity)
    linarith
  -- all members
  have cov : (T.card : ℝ) ≤ ∑ k ∈ range r, (((W k).card : ℝ) + (Go k).card) := by
    have : T.card ≤ ∑ k ∈ range r, ((W k).card + (Go k).card) := by
      rw [card_eq_sum_card_fiberwise (f := κ) (t := range r) fun m hm => mem_coe.mpr (mem_range.mpr (k3 m hm))]
      refine sum_le_sum fun k _ => (card_le_card fun m hm => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_filter.mp hm
      by_cases hh : ∀ m' ∈ T, m'.2.2 = m.2.2 → k ≤ κ m'
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2, hh⟩)
      · push Not at hh; exact mem_union_right _ (mem_filter.mpr ⟨h1, h2, hh⟩)
    exact_mod_cast this
  rw [sum_add_distrib] at cov
  have g : ∑ k ∈ range r, ((Go k).card : ℝ) ≤ r * G := by
    refine (sum_le_sum fun k _ => good k).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have G0 : 0 ≤ G := (Nat.cast_nonneg _).trans (good 0)
  have rr : (r : ℝ) ≤ T.card / w + 1 := by
    rw [hr]; push_cast; linarith [Nat.cast_div_le (α := ℝ) (m := T.card) (n := w)]
  have := mul_le_mul_of_nonneg_right rr (show 0 ≤ G + 6 * n by positivity)
  linarith
end Shapes.JThm
#print axioms Shapes.JThm.Ord.windows
#print axioms Shapes.JThm.Ord.half
