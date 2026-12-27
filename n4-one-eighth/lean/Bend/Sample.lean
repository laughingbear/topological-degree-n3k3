import Mathlib

/-!
# Random samples (Clarkson and Shor): the lemma "Lemma D" of P1062 in a general form

Each element of a finite set `C` is chosen with probability `p`; `wt p C R = p^|R| (1-p)^(|C|-|R|)` is the weight of the choice `R`.
-/
open Finset
namespace Shapes.Bend
variable {γ : Type} [DecidableEq γ]

/-- probability of the choice `R` -/
def wt (p : ℝ) (C R : Finset γ) : ℝ := p ^ R.card * (1 - p) ^ (C \ R).card

lemma wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (C R : Finset γ) : 0 ≤ wt p C R :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- the weights of all choices between `D` and `C`, more generally with two numbers `a`, `b` -/
lemma sum_between (a b : ℝ) {D C : Finset γ} (h : D ⊆ C) :
    ∑ R ∈ C.powerset.filter (D ⊆ ·), a ^ R.card * b ^ (C \ R).card = a ^ D.card * (a + b) ^ (C \ D).card := by
  have e : ∑ R ∈ C.powerset.filter (D ⊆ ·), a ^ R.card * b ^ (C \ R).card = ∑ T ∈ (C \ D).powerset, a ^ (D ∪ T).card * b ^ (C \ (D ∪ T)).card := by
    refine sum_bij' (fun R _ => R \ D) (fun T _ => D ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      obtain ⟨h1, h2⟩ := mem_filter.mp hR
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp h1) subset_rfl)
    · intro T hT
      have := mem_powerset.mp hT
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h (this.trans sdiff_subset)), subset_union_left⟩
    · intro R hR
      exact union_sdiff_of_subset (mem_filter.mp hR).2
    · intro T hT
      have := mem_powerset.mp hT
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (this hx)).2⟩
    · intro R hR
      rw [union_sdiff_of_subset (mem_filter.mp hR).2]
  rw [e]
  have e2 : ∀ T ∈ (C \ D).powerset, a ^ (D ∪ T).card * b ^ (C \ (D ∪ T)).card = a ^ D.card * (a ^ T.card * b ^ ((C \ D).card - T.card)) := fun T hT => by
    have hT := mem_powerset.mp hT
    have d : Disjoint D T := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hT h2)).2 h1
    rw [card_union_of_disjoint d, pow_add, ← sdiff_sdiff_left, card_sdiff_of_subset hT, mul_assoc]
  rw [sum_congr rfl e2, ← mul_sum, sum_pow_mul_eq_add_pow]

lemma wt_sum (p : ℝ) (C : Finset γ) : ∑ R ∈ C.powerset, wt p C R = 1 := by
  have := sum_between p (1 - p) (empty_subset C)
  simp only [empty_subset, filter_true, card_empty, pow_zero, one_mul, add_sub_cancel, one_pow] at this
  exact this

/-- probability that a given set is chosen -/
lemma wt_sup (p : ℝ) {D C : Finset γ} (h : D ⊆ C) : ∑ R ∈ C.powerset.filter (D ⊆ ·), wt p C R = p ^ D.card := by
  have := sum_between p (1 - p) h
  simp only [add_sub_cancel, one_pow, mul_one] at this
  exact this

/-- `i (1-p)^i ≤ (1/p) ... (1 - p/2)^i` -/
lemma decay {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (i : ℕ) : (i : ℝ) * (1 - p) ^ i ≤ 2 / p * (1 - p / 2) ^ i := by
  have a : 1 - p ≤ (1 - p / 2) ^ 2 := by nlinarith
  have b : (1 - p) ^ i ≤ (1 - p / 2) ^ i * (1 - p / 2) ^ i := by
    calc (1 - p) ^ i ≤ ((1 - p / 2) ^ 2) ^ i := pow_le_pow_left₀ (by linarith) a i
      _ = _ := by rw [← pow_mul, mul_comm 2 i, pow_mul, sq]
  have q0 : 0 < 1 - p / 2 := by linarith
  -- `i x (1-x)^i ≤ 1`
  have c : (i : ℝ) * (p / 2) * (1 - p / 2) ^ i ≤ 1 := by
    have h : (1 - p / 2) ^ i * (1 + i * (p / 2)) ≤ 1 := by
      have s1 : 1 + (i : ℝ) * (p / 2) ≤ (1 + p / 2) ^ i := one_add_mul_le_pow (by linarith) i
      calc _ ≤ (1 - p / 2) ^ i * (1 + p / 2) ^ i := mul_le_mul_of_nonneg_left s1 (pow_pos q0 i).le
        _ = (1 - (p / 2) ^ 2) ^ i := by rw [← mul_pow]; congr 1; ring
        _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    have := pow_pos q0 i
    nlinarith
  have d : (i : ℝ) * (1 - p / 2) ^ i ≤ 2 / p := by
    rw [le_div_iff₀ h0]; linarith
  calc (i : ℝ) * (1 - p) ^ i ≤ i * ((1 - p / 2) ^ i * (1 - p / 2) ^ i) := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
    _ = i * (1 - p / 2) ^ i * (1 - p / 2) ^ i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right d (pow_pos q0 i).le

/-- **Lemma D for one configuration.** `act R` = "the configuration is there for the choice `R`"; `D` = the elements that define it, `I` = its conflict list -/
lemma one_config {C D I : Finset γ} (act : Finset γ → Prop) [DecidablePred act] (d : ℕ) (hd : D.card ≤ d) (hI : I ⊆ C)
    (h1 : ∀ R ⊆ C, act R → D ⊆ R ∧ Disjoint I R) (h2 : ∀ R ⊆ C, act R → ∀ R' ⊆ R, D ⊆ R' → act R') {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1) :
    (∑ R ∈ C.powerset.filter act, wt p C R) * I.card ≤ 2 ^ (d + 1) / p * ∑ R ∈ C.powerset.filter act, wt (p / 2) C R := by
  classical
  set U := C \ I with hU
  have UC : U ⊆ C := sdiff_subset
  -- the choices with the configuration lie in `U`
  have sub : ∀ q : ℝ, ∑ R ∈ C.powerset.filter act, wt q C R = (1 - q) ^ I.card * ∑ R ∈ U.powerset.filter act, wt q U R := fun q => by
    have e : C.powerset.filter act = U.powerset.filter act := by
      ext R
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨subset_sdiff.mpr ⟨a, (h1 R a b).2.symm⟩, b⟩
      · rintro ⟨a, b⟩; exact ⟨a.trans UC, b⟩
    rw [e, mul_sum]
    refine sum_congr rfl fun R hR => ?_
    have hR := mem_powerset.mp (mem_filter.mp hR).1
    have : (C \ R).card = I.card + (U \ R).card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext x
        simp only [hU, mem_sdiff, mem_union]
        constructor
        · rintro ⟨a, b⟩; by_cases h : x ∈ I
          · exact Or.inl h
          · exact Or.inr ⟨⟨a, h⟩, b⟩
        · rintro (a | ⟨⟨a, _⟩, b⟩)
          · exact ⟨hI a, fun h => (mem_sdiff.mp (hR h)).2 a⟩
          · exact ⟨a, b⟩
      · exact disjoint_left.mpr fun x a b => (mem_sdiff.mp (mem_sdiff.mp b).1).2 a
    unfold wt; rw [this, pow_add]; ring
  -- thinning by one half inside `U`
  have thin : (∑ R ∈ U.powerset.filter act, wt p U R) ≤ 2 ^ d * ∑ R ∈ U.powerset.filter act, wt (p / 2) U R := by
    have e1 : ∀ R ∈ U.powerset.filter act, wt p U R ≤ 2 ^ d * ∑ R' ∈ R.powerset.filter act, (1 / 2) ^ R.card * wt p U R := fun R hR => by
      obtain ⟨a, b⟩ := mem_filter.mp hR
      have a := mem_powerset.mp a
      obtain ⟨c, _⟩ := h1 R (a.trans UC) b
      have w0 := wt_nonneg h0.le hp U R
      have n1 : (2 : ℝ) ^ (R.card - D.card) ≤ (R.powerset.filter act).card := by
        have : 2 ^ (R.card - D.card) ≤ (R.powerset.filter act).card := by
          rw [← card_sdiff_of_subset c, ← card_powerset]
          refine card_le_card_of_injOn (fun T => D ∪ T) (fun T hT => ?_) fun T hT T' hT' h => ?_
          · have hT := mem_powerset.mp (mem_coe.mp hT)
            have s : D ∪ T ⊆ R := union_subset c (hT.trans sdiff_subset)
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr s, h2 R (a.trans UC) b _ s subset_union_left⟩)
          · have k : ∀ {T}, T ∈ (R \ D).powerset → (D ∪ T) \ D = T := fun {T} hT => by
              have hT := mem_powerset.mp hT
              ext x; simp only [mem_sdiff, mem_union]
              exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, (mem_sdiff.mp (hT h)).2⟩⟩
            rw [← k (mem_coe.mp hT), ← k (mem_coe.mp hT')]; exact congrArg (· \ D) h
        exact_mod_cast this
      rw [sum_const, nsmul_eq_mul]
      have n2 : (1 : ℝ) ≤ 2 ^ d * ((R.powerset.filter act).card * (1 / 2) ^ R.card) := by
        have q : (2 : ℝ) ^ R.card = 2 ^ (R.card - D.card) * 2 ^ D.card := by rw [← pow_add, Nat.sub_add_cancel (card_le_card c)]
        have q2 : (2 : ℝ) ^ D.card ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
        rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, q, mul_comm]
        exact mul_le_mul q2 n1 (by positivity) (by positivity)
      calc wt p U R = 1 * wt p U R := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right n2 w0
        _ = _ := by ring
    refine (sum_le_sum e1).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_comm' (t' := U.powerset.filter act) (s' := fun R' => (U.powerset.filter act).filter (R' ⊆ ·)) (by
      intro R R'
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨⟨a, b⟩, c⟩, c.trans a, d⟩
      · rintro ⟨⟨⟨a, b⟩, c⟩, _, d⟩; exact ⟨⟨a, b⟩, c, d⟩)]
    refine sum_le_sum fun R' hR' => ?_
    have hR' := mem_powerset.mp (mem_filter.mp hR').1
    calc ∑ R ∈ (U.powerset.filter act).filter (R' ⊆ ·), (1 / 2 : ℝ) ^ R.card * wt p U R
        ≤ ∑ R ∈ U.powerset.filter (R' ⊆ ·), (1 / 2 : ℝ) ^ R.card * wt p U R :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _)) fun R _ _ => mul_nonneg (by positivity) (wt_nonneg h0.le hp _ _)
      _ = ∑ R ∈ U.powerset.filter (R' ⊆ ·), (p / 2) ^ R.card * (1 - p) ^ (U \ R).card := sum_congr rfl fun R _ => by
          unfold wt; rw [← mul_assoc, ← mul_pow]; congr 2; ring
      _ = wt (p / 2) U R' := by rw [sum_between _ _ hR']; unfold wt; congr 2; ring
  rw [sub, sub]
  have nn : 0 ≤ ∑ R ∈ U.powerset.filter act, wt (p / 2) U R := sum_nonneg fun R _ => wt_nonneg (by linarith) (by linarith) _ _
  have dc := decay h0 hp I.card
  have p1 : 0 ≤ (1 - p) ^ I.card := pow_nonneg (by linarith) _
  calc (1 - p) ^ I.card * (∑ R ∈ U.powerset.filter act, wt p U R) * I.card
      = (I.card * (1 - p) ^ I.card) * ∑ R ∈ U.powerset.filter act, wt p U R := by ring
    _ ≤ (I.card * (1 - p) ^ I.card) * (2 ^ d * ∑ R ∈ U.powerset.filter act, wt (p / 2) U R) :=
        mul_le_mul_of_nonneg_left thin (mul_nonneg (Nat.cast_nonneg _) p1)
    _ ≤ (2 / p * (1 - p / 2) ^ I.card) * (2 ^ d * ∑ R ∈ U.powerset.filter act, wt (p / 2) U R) :=
        mul_le_mul_of_nonneg_right dc (by positivity)
    _ = _ := by rw [pow_succ]; ring
end Shapes.Bend
#print axioms Shapes.Bend.one_config
