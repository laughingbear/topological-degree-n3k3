import BelowSixth.Rule

/-!
# P707, step 2, part 6: the product rule at all levels (rule (iii))
A pair `(T,v)` has level `L` if `L` corners (with `v`) lie on the side of `v` of the hyperplane through `T`.
Every pair with an even number of positive faces costs `24 / (L (L+1) (L+2) (L+3) (L+4))` in `numBad`.
(Simpler and sharper than the averaging over random smaller shapes in P692; induction over the corners.)
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {u : V4}

open Classical in
noncomputable def side (X T : Finset V5) (v : V5) : Finset V5 := X.filter fun x => x ∉ T ∧ 0 < dL T x * dL T v

noncomputable def lev (X T : Finset V5) (v : V5) : ℕ := (side X T v).card

/-- even number of positive faces -/
def EvenP (C : V5 → V4) (T : Finset V5) (v : V5) : Prop := ¬ Odd (posSet C (insert v T)).card

noncomputable def wL (L : ℕ) : ℝ := 24 / (L * (L + 1) * (L + 2) * (L + 3) * (L + 4))

lemma wL_pos {L : ℕ} (h : 1 ≤ L) : 0 < wL L := by
  have : (0 : ℝ) < L := by exact_mod_cast h
  unfold wL; positivity

lemma wL_nonneg (L : ℕ) : 0 ≤ wL L := by unfold wL; positivity

lemma wL_step {L : ℕ} (h : 1 ≤ L) :
    (L - 1 : ℝ) * wL (L - 1) + (if L = 1 then 1 else 0) = (L + 4) * wL L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold wL; norm_num
  · have : (0 : ℝ) < m := by exact_mod_cast hm
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    unfold wL; push_cast; field_simp; ring

lemma mem_side {T : Finset V5} {v x : V5} : x ∈ side X T v ↔ x ∈ X ∧ x ∉ T ∧ 0 < dL T x * dL T v := by
  classical
  unfold side; rw [mem_filter]

lemma side_self (hX : Config X) {T : Finset V5} (hT : T ⊆ X) (h4 : T.card = 4) {v : V5} (hv : v ∈ X) (hvT : v ∉ T) :
    v ∈ side X T v := mem_side.mpr ⟨hv, hvT, mul_self_pos.mpr (dL_ne hX hT h4 hv hvT)⟩

/-- the side of `v` is the set of all corners beyond `T` -/
lemma side_beyond (hX : Config X) {T : Finset V5} (hT : T ⊆ X) (h4 : T.card = 4) {v : V5} (hv : v ∈ X) (hvT : v ∉ T) :
    Beyond X T (side X T v) := by
  have n := dL_ne hX hT h4 hv hvT
  refine ⟨hT, h4, fun x hx => mem_sdiff.mpr ⟨(mem_side.mp hx).1, (mem_side.mp hx).2.1⟩, - dL T v • dL T,
    fun x hx => by simp [dL_zero h4 hx], fun x hx => ?_, fun x hx hxT hxs => ?_⟩
  · have := (mem_side.mp hx).2.2
    simp only [LinearMap.smul_apply, smul_eq_mul]; linarith
  · have h1 : ¬ 0 < dL T x * dL T v := fun h => hxs (mem_side.mpr ⟨hx, hxT, h⟩)
    have h2 := mul_ne_zero (dL_ne hX hT h4 hx hxT) n
    have := lt_of_le_of_ne (not_lt.mp h1) h2
    simp only [LinearMap.smul_apply, smul_eq_mul]; linarith

/-- the set beyond is determined by one of its corners -/
lemma beyond_eq_side (hX : Config X) {T B : Finset V5} (h : Beyond X T B) {v : V5} (hv : v ∈ B) : B = side X T v := by
  have hB := h.2.2.1
  ext x
  rw [mem_side]
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (hB hx)
    refine ⟨h1, h2, ?_⟩
    obtain ⟨a1, a2, _, z, z0, z1, _⟩ := h
    have e := dL_prop hX a1 a2 h1 h2 z0 v
    have n := dL_ne hX a1 a2 h1 h2
    have : z v * dL T x ^ 2 = z x * (dL T x * dL T v) := by linear_combination dL T x * e
    have l : z v * dL T x ^ 2 < 0 := mul_neg_of_neg_of_pos (z1 v hv) (by positivity)
    rw [this] at l
    exact (mnegn (z1 x hx)).mp l
  · rintro ⟨h1, h2, h3⟩
    by_contra hx
    have := beyond_side hX h hv h1 h2 hx
    linarith

open Classical in
/-- total cost of the pairs with an even number of positive faces -/
noncomputable def costE (X : Finset V5) (C : V5 → V4) : ℝ :=
  ∑ T ∈ X.powersetCard 4, ∑ v ∈ X \ T, if EvenP C T v then wL (lev X T v) else 0

lemma lev_one (hX : Config X) {T : Finset V5} (hT : T ⊆ X) (h4 : T.card = 4) {v : V5} (hv : v ∈ X) (hvT : v ∉ T) :
    lev X T v = 1 ↔ T ∈ hole X v := by
  have s := side_self hX hT h4 hv hvT
  rw [mem_hole]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := card_eq_one.mp h
    rw [ha, mem_singleton] at s
    have := side_beyond hX hT h4 hv hvT
    rw [ha, ← s] at this; exact this
  · intro h
    unfold lev; rw [← beyond_eq_side hX h (mem_singleton_self v), card_singleton]

lemma GenU.mono (g : GenU X C u) {Y : Finset V5} (h : Y ⊆ X) : GenU Y C u :=
  ⟨fun a ha b hb c hc d hd => g.g4 a (h ha) b (h hb) c (h hc) d (h hd),
    fun a ha b hb c hc => g.gu a (h ha) b (h hb) c (h hc)⟩

open Classical in
/-- step of the induction: removing one corner at a time -/
lemma costE_step (hX : Config X) (h6 : 6 ≤ X.card) (hall : AllEdges X) (g : GenU X C u)
    (ih : ∀ x ∈ X, costE (X.erase x) C ≤ numBad (X.erase x) C u) : costE X C ≤ numBad X C u := by
  have id := sum_congr rfl fun v hv => numBad_erase hX h6 hall g (v := v) hv
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at id
  have id' : (X.card : ℝ) * numBad X C u = ∑ x ∈ X, (numBad (X.erase x) C u : ℝ) + ∑ x ∈ X, (evenAt X C x : ℝ) + X.card := by
    exact_mod_cast id
  have s := sum_le_sum ih
  -- the sum over all smaller shapes, rearranged
  have e1 : ∑ x ∈ X, costE (X.erase x) C = ∑ T ∈ X.powersetCard 4, ∑ v ∈ X \ T,
      ∑ x ∈ X \ insert v T, if EvenP C T v then wL (lev (X.erase x) T v) else 0 := by
    unfold costE
    have a : ∀ x ∈ X, (∑ T ∈ (X.erase x).powersetCard 4, ∑ v ∈ X.erase x \ T,
        if EvenP C T v then wL (lev (X.erase x) T v) else 0) = ∑ T ∈ X.powersetCard 4, ∑ v ∈ X \ T,
          if x ∈ X \ insert v T then (if EvenP C T v then wL (lev (X.erase x) T v) else 0) else 0 := by
      intro x hx
      have : (X.erase x).powersetCard 4 = (X.powersetCard 4).filter fun T => x ∉ T := by
        ext T; simp only [mem_powersetCard, mem_filter, subset_erase]; tauto
      rw [this, sum_filter]
      refine sum_congr rfl fun T hT => ?_
      by_cases hxT : x ∈ T
      · rw [ite_eq_right (by simpa using hxT)]
        symm; refine sum_eq_zero fun v _ => ite_eq_right ?_
        simp [hxT]
      · rw [ite_eq_left hxT]
        have : X.erase x \ T = (X \ T).filter fun v => x ∈ X \ insert v T := by
          ext v; simp only [mem_sdiff, mem_erase, mem_filter, mem_insert, hx, hxT, or_false, true_and]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3⟩, fun e => h1 e.symm⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨fun e => h3 e.symm, h1⟩, h2⟩
        rw [this, sum_filter]
    rw [sum_congr rfl a, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_filter]; congr 1
    ext x; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_sdiff.mp h).1, h⟩⟩
  have e2 : ∑ v ∈ X, (evenAt X C v : ℝ) = ∑ T ∈ X.powersetCard 4, ∑ v ∈ X \ T,
      if EvenP C T v then (if lev X T v = 1 then 1 else 0) else 0 := by
    have a : ∀ v ∈ X, (evenAt X C v : ℝ) = ∑ T ∈ X.powersetCard 4, if v ∈ X \ T then
        (if EvenP C T v then (if lev X T v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
      intro v hv
      unfold evenAt
      rw [card_filter]; push_cast
      have : hole X v = (X.powersetCard 4).filter fun T => v ∈ X \ T ∧ lev X T v = 1 := by
        ext T
        rw [mem_filter, mem_powersetCard]
        constructor
        · intro h
          have hh := mem_hole.mp h
          have hvT := mem_sdiff.mp (hh.2.2.1 (mem_singleton_self v))
          exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2.1 (mem_singleton_self v), (lev_one hX hh.1 hh.2.1 hv hvT.2).mpr h⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact (lev_one hX h1 h2 hv (mem_sdiff.mp h3).2).mp h4
      rw [this, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      unfold EvenP
      by_cases h1 : v ∈ X \ T <;> by_cases h2 : lev X T v = 1 <;> simp [h1, h2]
    rw [sum_congr rfl a, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← sum_filter]; congr 1
    ext x; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_sdiff.mp h).1, h⟩⟩
  -- one pair
  have pair : ∀ T ∈ X.powersetCard 4, ∀ v ∈ X \ T,
      (∑ x ∈ X \ insert v T, if EvenP C T v then wL (lev (X.erase x) T v) else 0)
        + (if EvenP C T v then (if lev X T v = 1 then 1 else 0) else 0)
      = X.card * if EvenP C T v then wL (lev X T v) else 0 := by
    intro T hT v hv
    obtain ⟨hT, h4⟩ := mem_powersetCard.mp hT
    obtain ⟨hv, hvT⟩ := mem_sdiff.mp hv
    by_cases ev : EvenP C T v
    swap
    · simp [ev]
    simp only [ev, ite_true]
    have sv := side_self hX hT h4 hv hvT
    have sX : side X T v ⊆ X := fun x hx => (mem_side.mp hx).1
    have sT : Disjoint (side X T v) T := disjoint_left.mpr fun x hx => (mem_side.mp hx).2.1
    set L := lev X T v with hL
    have hL1 : 1 ≤ L := card_pos.mpr ⟨v, sv⟩
    have lx : ∀ x ∈ X \ insert v T, wL (lev (X.erase x) T v) = if x ∈ side X T v then wL (L - 1) else wL L := by
      intro x hx
      have : side (X.erase x) T v = (side X T v).erase x := by
        ext y; rw [mem_erase, mem_side, mem_side, mem_erase]; tauto
      unfold lev; rw [this]
      split_ifs with h
      · rw [card_erase_of_mem h]; rfl
      · rw [erase_eq_of_notMem h]; rfl
    rw [sum_congr rfl lx, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have c1 : ((X \ insert v T).filter fun x => x ∈ side X T v).card = L - 1 := by
      rw [hL]; unfold lev
      rw [← card_erase_of_mem sv]; congr 1
      ext y; simp only [mem_filter, mem_sdiff, mem_insert, mem_erase, not_or]
      constructor
      · rintro ⟨⟨_, h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨sX h2, h1, (mem_side.mp h2).2.1⟩, h2⟩
    have c0 : (X \ insert v T).card = X.card - 5 := by
      rw [card_sdiff_of_subset (insert_subset hv hT), card_insert_of_notMem hvT, h4]
    have c2 := card_filter_add_card_filter_not (s := X \ insert v T) (fun x => x ∈ side X T v)
    have cL : L + 4 ≤ X.card := by
      rw [← h4]; have := card_le_card (union_subset sX hT); rw [card_union_of_disjoint sT] at this; exact this
    have c3 : ((X \ insert v T).filter fun x => ¬ x ∈ side X T v).card = X.card - 4 - L := by omega
    rw [c1, c3]
    have q1 : ((L - 1 : ℕ) : ℝ) = L - 1 := by push_cast [hL1]; ring
    have q2 : ((X.card - 4 - L : ℕ) : ℝ) = X.card - 4 - L := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [q1, q2]
    linear_combination wL_step hL1
  have tot : (X.card : ℝ) * costE X C = ∑ x ∈ X, costE (X.erase x) C + ∑ v ∈ X, (evenAt X C v : ℝ) := by
    rw [e1, e2, ← sum_add_distrib]
    unfold costE; rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun v hv => (pair T hT v hv).symm
  have hn : (0 : ℝ) < X.card := by
    have : 0 < X.card := by omega
    exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hn
  rw [tot, id']; linarith

open Classical in
/-- start of the induction: one simplex -/
lemma costE_five (hX : Config X) (h5 : X.card = 5) (g : GenU X C u) : costE X C ≤ numBad X C u := by
  have hf : ∀ v ∈ X, IsFacet X (X.erase v) := by
    intro v hv
    obtain ⟨y, hy⟩ := hX.exists_form subset_rfl h5.le fun x => if x = v then 1 else 0
    refine ⟨erase_subset _ _, by rw [card_erase_of_mem hv, h5], y, fun x hx => ?_, fun x hx hxv => ?_⟩
    · rw [hy x (mem_erase.mp hx).2, ite_eq_right (mem_erase.mp hx).1]
    · have : x = v := by by_contra h; exact hxv (mem_erase.mpr ⟨h, hx⟩)
      rw [hy x hx, ite_eq_left this]; norm_num
  have im : X.powersetCard 4 = X.image fun v => X.erase v := by
    ext T; rw [mem_powersetCard, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have : (X \ T).card = 1 := by rw [card_sdiff_of_subset h1, h5, h2]
      obtain ⟨v, hv⟩ := card_eq_one.mp this
      have hv' : v ∈ X \ T := by rw [hv]; exact mem_singleton_self v
      refine ⟨v, (mem_sdiff.mp hv').1, ?_⟩
      ext x; rw [mem_erase]
      constructor
      · rintro ⟨a, b⟩; by_contra hx
        have : x ∈ X \ T := mem_sdiff.mpr ⟨b, hx⟩
        rw [hv, mem_singleton] at this; exact a this
      · intro hx; exact ⟨fun e => (mem_sdiff.mp hv').2 (e ▸ hx), h1 hx⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨erase_subset _ _, by rw [card_erase_of_mem hv, h5]⟩
  have inj : Set.InjOn (fun v => X.erase v) X := by
    intro a ha b hb e
    by_contra hab
    have : a ∈ X.erase b := mem_erase.mpr ⟨hab, ha⟩
    rw [← show X.erase a = X.erase b from e] at this
    exact (mem_erase.mp this).1 rfl
  have bf := bad_faces hX g subset_rfl h5
  have nb : numBad X C u = (X.filter fun i => Bad C u (X.erase i) i).card := by
    have : tets X = X.image fun v => X.erase v := by
      rw [← im]; ext T; rw [mem_tets]
      constructor
      · intro h; exact mem_powersetCard.mpr ⟨h.1, h.2.1⟩
      · intro h; rw [im] at h; obtain ⟨v, hv, rfl⟩ := mem_image.mp h; exact hf v hv
    unfold numBad
    rw [this, filter_image, card_image_of_injOn (inj.mono (filter_subset _ _))]
    congr 1; refine filter_congr fun v hv => ?_
    exact badT_iff hX (hf v hv) hv (notMem_erase _ _)
  have ce : costE X C ≤ if Odd (posSet C X).card then 0 else 1 := by
    unfold costE
    rw [im, sum_image inj]
    have one : ∀ v ∈ X, (∑ w ∈ X \ X.erase v, if EvenP C (X.erase v) w then wL (lev X (X.erase v) w) else 0)
        ≤ if Odd (posSet C X).card then 0 else 1 / 5 := by
      intro v hv
      have : X \ X.erase v = {v} := by
        ext x; simp only [mem_sdiff, mem_erase, not_and, mem_singleton]
        constructor
        · intro h; by_contra e; exact h.2 e h.1
        · rintro rfl; exact ⟨hv, fun e => absurd rfl e⟩
      rw [this, sum_singleton]
      unfold EvenP; rw [insert_erase hv]
      have l : lev X (X.erase v) v ≤ 1 := by
        unfold lev
        rw [← card_singleton v]
        refine card_le_card fun x hx => ?_
        obtain ⟨h1, h2, _⟩ := mem_side.mp hx
        rw [mem_singleton]; by_contra e; exact h2 (mem_erase.mpr ⟨e, h1⟩)
      by_cases a : Odd (posSet C X).card
      · simp [a]
      · simp only [a, not_false_eq_true, ite_true, ite_false]
        interval_cases lev X (X.erase v) v <;> unfold wL <;> norm_num
    refine (sum_le_sum one).trans ?_
    rw [sum_const, h5]; split_ifs <;> norm_num
  refine ce.trans ?_
  rw [nb, bf, ← posSet_eq h5]
  split_ifs <;> norm_num

/-- **Rule (iii), all levels at once.** -/
theorem costE_le (u : V4) (C : V5 → V4) : ∀ (n : ℕ) (X : Finset V5), X.card = n → 5 ≤ n → Config X → AllEdges X → GenU X C u →
    costE X C ≤ numBad X C u := by
  intro n
  induction n with
  | zero => intro X _ h; omega
  | succ n ih =>
    intro X hn h5 hX hall g
    rcases Nat.lt_or_ge n 5 with h | h
    · exact costE_five hX (by omega) g
    · refine costE_step hX (by omega) hall g fun x hx => ?_
      exact ih _ (by rw [card_erase_of_mem hx, hn]; rfl) h (hX.mono (erase_subset _ _)) (hall.erase hX (by omega) hx)
        (g.mono (erase_subset _ _))

end Shapes.P707
