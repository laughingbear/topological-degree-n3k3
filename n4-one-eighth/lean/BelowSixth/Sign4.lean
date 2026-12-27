import BelowSixth.Sign3

/-!
# P707, section 6: the sign model, part 4: rules (i), (ii), (iii) and the kinds, as clauses
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {P : ℕ → V5} {N n : ℕ} {E : ℕ → Prop} {ω : ℝ}

lemma ne0 (hw : ω * ω = 1) : ω ≠ 0 := fun h => by rw [h] at hw; norm_num at hw

/-- entry of a list of Booleans -/
def nb : List Bool → ℕ → Bool
  | [], _ => false
  | a :: l, i => Nat.rec a (fun j _ => nb l j) i

/-- five increasing names -/
structure Five (N : ℕ) (S : List ℕ) : Prop where
  srt : S.Pairwise (· < ·)
  lt : ∀ i ∈ S, i < N
  len : S.length = 5

lemma Five.nd {S : List ℕ} (h : Five N S) : S.Nodup := h.srt.imp fun h => ne_of_lt h
lemma Five.tet {S : List ℕ} (h : Five N S) {i : ℕ} (hi : i < 5) : Tet N (dropAt S i) ∧ (dropAt S i).Pairwise (· < ·) :=
  ⟨⟨h.nd.sublist (dropAt_sub _ _), fun j hj => h.lt j ((dropAt_sub _ _).subset hj), by
    have := dropAt_len (l := S) (i := i) (by rw [h.len]; exact hi); have := h.len; omega⟩, h.srt.sublist (dropAt_sub _ _)⟩

lemma five_ex {S : List ℕ} (h : S.length = 5) : ∃ a b c d e, S = [a, b, c, d, e] := by
  match S, h with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

lemma nt_notMem {S : List ℕ} (h : Five N S) {i : ℕ} (hi : i < 5) : nt S i ∉ dropAt S i := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five_ex h.len
  have := h.nd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true] at this
  interval_cases i
  · show a ∉ ([b, c, d, e] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;> tauto
  · show b ∉ ([a, c, d, e] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;> tauto
  · show c ∉ ([a, b, d, e] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;> tauto
  · show d ∉ ([a, b, c, e] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;> tauto
  · show e ∉ ([a, b, c, d] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;> tauto

lemma mem_split {S : List ℕ} (h : Five N S) {i : ℕ} (hi : i < 5) (x : ℕ) : x ∈ S ↔ x = nt S i ∨ x ∈ dropAt S i := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five_ex h.len
  interval_cases i
  · show _ ↔ x = a ∨ x ∈ ([b, c, d, e] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  · show _ ↔ x = b ∨ x ∈ ([a, c, d, e] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  · show _ ↔ x = c ∨ x ∈ ([a, b, d, e] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  · show _ ↔ x = d ∨ x ∈ ([a, b, c, e] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  · show _ ↔ x = e ∨ x ∈ ([a, b, c, d] : List ℕ); simp only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto

lemma im_insert {S : List ℕ} (h : Five N S) {i : ℕ} (hi : i < 5) : insert (P (nt S i)) (im P (dropAt S i)) = im P S := by
  ext x
  rw [mem_insert, mem_im, mem_im]
  constructor
  · rintro (rfl | ⟨j, hj, e⟩)
    · exact ⟨_, (mem_split h hi _).mpr (Or.inl rfl), rfl⟩
    · exact ⟨j, (mem_split h hi _).mpr (Or.inr hj), e⟩
  · rintro ⟨j, hj, e⟩
    rcases (mem_split h hi _).mp hj with rfl | hj
    · exact Or.inl e.symm
    · exact Or.inr ⟨j, hj, e⟩

lemma im_erase (F : Fr X P N) {S : List ℕ} (h : Five N S) {i : ℕ} (hi : i < 5) : (im P S).erase (P (nt S i)) = im P (dropAt S i) := by
  rw [← im_insert h hi, erase_insert]
  rw [im_mem F (h.tet hi).1.lt (h.lt _ (nt_mem (by rw [h.len]; exact hi)))]
  exact nt_notMem h hi

/-- the side of corner `i` of a five-set against the other four is `± g` -/
lemma sd_drop {S : List ℕ} (h : S.length = 5) {i : ℕ} (hi : i < 5) : sd ω P (dropAt S i) (P (nt S i)) = sg (ev i) * vl ω C P S := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five_ex h
  interval_cases i
  · show ω * d5 (P b) (P c) (P d) (P e) (P a) = sg true * (ω * d5 _ _ _ _ _)
    rw [d5_sw4, d5_sw3, d5_sw2, d5_sw1]; simp [sg]
  · show ω * d5 (P a) (P c) (P d) (P e) (P b) = sg false * (ω * d5 _ _ _ _ _)
    rw [d5_sw4, d5_sw3, d5_sw2]; simp [sg]
  · show ω * d5 (P a) (P b) (P d) (P e) (P c) = sg true * (ω * d5 _ _ _ _ _)
    rw [d5_sw4, d5_sw3]; simp [sg]
  · show ω * d5 (P a) (P b) (P c) (P e) (P d) = sg false * (ω * d5 _ _ _ _ _)
    rw [d5_sw4]; simp [sg]
  · show ω * d5 (P a) (P b) (P c) (P d) (P e) = sg true * (ω * d5 _ _ _ _ _)
    simp [sg]

lemma lam_im (hw : ω * ω = 1) {T : List ℕ} (F : Fr X P N) (h : Tet N T) (x : V5) : lam C (im P T) x = - (sd ω P T x * vl ω C P T) := by
  have nd := nd_of F h.nd h.lt
  have c := im_card F h.lt h.nd
  obtain ⟨a, b, c', d, rfl⟩ : ∃ a b c d, T = [a, b, c, d] := by
    match T, h.len with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have e : im P [a, b, c', d] = {P a, P b, P c', P d} := by ext y; simp [mem_im, eq_comm]
  rw [e] at c ⊢
  rw [lam_eq c (inj4 c) img4]
  show d5 (P a) (P b) (P c') (P d) x * D (C (P a)) (C (P b)) (C (P c')) (C (P d)) = -((ω * d5 _ _ _ _ x) * - (ω * D _ _ _ _))
  linear_combination (- (d5 (P a) (P b) (P c') (P d) x * D (C (P a)) (C (P b)) (C (P c')) (C (P d)))) * hw

lemma sgn_iff_sgn {r : ℝ} {a b : Bool} (h : Sgn r a) : Sgn r b ↔ a = b := by
  constructor
  · intro k; by_contra ne
    exact sgn_excl h (by rwa [show (!a) = b by cases a <;> cases b <;> simp_all])
  · rintro rfl; exact h

/-- **the sign of face `i` of a five-set**, from the sign `g` of the five points and the sign `b` of minus the determinant -/
lemma pos_val (hw : ω * ω = 1) (F : Fr X P N) {S : List ℕ} (h : Five N S) {i : ℕ} (hi : i < 5) {g b : Bool} (hg : Sgn (vl ω C P S) g)
    (hb : Sgn (vl ω C P (dropAt S i)) b) : Pos C (im P (dropAt S i)) (P (nt S i)) ↔ ((g == ev i) != b) = true := by
  obtain ⟨t, _⟩ := h.tet hi
  rw [pos_iff (by rw [im_card F t.lt t.nd, t.len]), lam_im hw F t, sd_drop (ω := ω) (C := C) h.len hi]
  have e := sgn_prod hg hb
  have e2 : 0 < - (sg (ev i) * vl ω C P S * vl ω C P (dropAt S i)) ↔ Sgn (vl ω C P S * vl ω C P (dropAt S i)) (!(ev i)) := by
    unfold Sgn; rw [sg_not]; constructor <;> intro k <;> linarith
  rw [e2, sgn_iff_sgn e]
  cases g <;> cases b <;> cases ev i <;> simp

/-! ## Number of positive faces -/

lemma im_five {S : List ℕ} (h : S.length = 5) : im P S = (range 5).image fun i => P (nt S i) := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five_ex h
  ext x; simp only [mem_im, mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩, ⟨4, by omega, rfl⟩]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, nt_mem (by rw [h]; exact hi), rfl⟩

lemma nt_five_inj (F : Fr X P N) {S : List ℕ} (h : Five N S) {i j : ℕ} (hi : i < 5) (hj : j < 5) (e : P (nt S i) = P (nt S j)) : i = j :=
  nt_inj h.srt (by rw [h.len]; exact hi) (by rw [h.len]; exact hj)
    (F.inj _ (h.lt _ (nt_mem (by rw [h.len]; exact hi))) _ (h.lt _ (nt_mem (by rw [h.len]; exact hj))) e)

lemma mem_posSet (F : Fr X P N) {S : List ℕ} (h : Five N S) {i : ℕ} (hi : i < 5) :
    P (nt S i) ∈ posSet C (im P S) ↔ Pos C (im P (dropAt S i)) (P (nt S i)) := by
  classical
  unfold posSet
  rw [mem_filter, im_erase F h hi, im_mem F h.lt (h.lt _ (nt_mem (by rw [h.len]; exact hi)))]
  simp [nt_mem (show i < S.length by rw [h.len]; exact hi)]

/-- number of `true` among the first five -/
def cnt (l : List Bool) : ℕ := Nat.add (cond (nb l 0) 1 0) (Nat.add (cond (nb l 1) 1 0) (Nat.add (cond (nb l 2) 1 0)
  (Nat.add (cond (nb l 3) 1 0) (cond (nb l 4) 1 0))))

lemma cnt_eq (l : List Bool) : cnt l = ((range 5).filter fun i => nb l i = true).card := by
  rw [card_filter]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  unfold cnt
  cases nb l 0 <;> cases nb l 1 <;> cases nb l 2 <;> cases nb l 3 <;> cases nb l 4 <;> rfl

lemma card_posSet (F : Fr X P N) {S : List ℕ} (h : Five N S) {l : List Bool}
    (hl : ∀ i < 5, Pos C (im P (dropAt S i)) (P (nt S i)) ↔ nb l i = true) : (posSet C (im P S)).card = cnt l := by
  classical
  rw [cnt_eq]
  have : posSet C (im P S) = ((range 5).filter fun i => nb l i = true).image fun i => P (nt S i) := by
    ext x
    constructor
    · intro hx
      have h1 : x ∈ im P S := (mem_filter.mp hx).1
      rw [im_five h.len, mem_image] at h1
      obtain ⟨i, hi, rfl⟩ := h1
      have hi := mem_range.mp hi
      rw [mem_posSet F h hi, hl i hi] at hx
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hx⟩, rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      rw [mem_posSet F h (mem_range.mp h1), hl i (mem_range.mp h1)]; exact h2
  rw [this, card_image_of_injOn]
  intro i hi j hj e
  exact nt_five_inj F h (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) e

/-! ## Rules -/

/-- all facts that may be used are right -/
def RightAll (X : Finset V5) (C : V5 → V4) (P : ℕ → V5) (n : ℕ) (free : List (List ℕ)) : Prop :=
  ∀ T, T.Pairwise (· < ·) → Tet (n + 2) T → ∀ B ⊆ im P (List.range (n + 2)), Beyond X (im P T) B →
    (0 ∈ T ∨ 1 ∈ T ∨ P 0 ∈ B ∨ P 1 ∈ B) → (B = ∅ → 0 ∈ T → 1 ∈ T → T ∈ free) → Right X C (im P T) B

/-- literals "face `i` does not have the sign `l i`" -/
def tail (S : List ℕ) (g : Bool) (l : List Bool) : List Lit :=
  [0, 1, 2, 3, 4].map fun i => (msk (dropAt S i), (g == ev i) == nb l i)

lemma tail_false (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P N) (hE : Geo ω C P N E) {S : List ℕ} (h : Five N S) {g : Bool} {l : List Bool}
    (hg : Sgn (vl ω C P S) g) (hc : ¬ CHolds E (tail S g l)) : ∀ i < 5, Pos C (im P (dropAt S i)) (P (nt S i)) ↔ nb l i = true := by
  intro i hi
  obtain ⟨t, ts⟩ := h.tet hi
  have h1 : ¬ Holds E (msk (dropAt S i), (g == ev i) == nb l i) := fun k => hc ⟨_, List.mem_map.mpr ⟨i, by
    interval_cases i <;> simp, rfl⟩, k⟩
  have ne := vl_ne (C := C) (ne0 hw) hX gn F t.nd t.lt (Or.inl t.len)
  rw [holds_or (hE _ ts t.lt (Or.inl t.len)) ne] at h1
  rw [pos_val hw F h hi hg ((sgn_or ne _).resolve_left h1)]
  cases g <;> cases nb l i <;> cases ev i <;> simp

/-- "`w` is beyond too", for all named corners outside `S` -/
def oth (n : ℕ) (S T : List ℕ) (s : Bool) : List Lit :=
  ((List.range (n + 2)).filter fun w => !isIn S w).map fun w => litS (T ++ [w]) s

lemma cholds_app {a b : List Lit} : CHolds E (a ++ b) ↔ CHolds E a ∨ CHolds E b := by
  unfold CHolds; simp only [List.mem_append, or_and_right, exists_or]
lemma cholds_cons {a : Lit} {b : List Lit} : CHolds E (a :: b) ↔ Holds E a ∨ CHolds E b := by
  unfold CHolds; simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- parity clause: `S` five names, `k` = position of the corner beyond, `g` = sign of `S`, `l` = signs of the faces with
an even number of plus, `c` = reason why an end belongs to the fact -/
def clOd (S : List ℕ) (k : ℕ) (g : Bool) (l : List Bool) (c : ℕ) : List Lit :=
  (ncd (dropAt S k) (g == ev k), false) :: (msk S, !g) ::
    (Nat.rec [] (fun j _ => [litS (dropAt S k ++ [j]) (!(g == ev k))]) c ++ tail S g l)

def okOd (n : ℕ) (S : List ℕ) (k : ℕ) (l : List Bool) (c : ℕ) : Bool :=
  inc (n + 2) S && Nat.beq S.length 5 && Nat.blt k 5 && Nat.beq (Nat.mod (cnt l) 2) 0 &&
    Nat.rec (isIn S 0 || isIn S 1) (fun j _ => Nat.blt j 2 && !isIn (dropAt S k) j) c

lemma five_of {S : List ℕ} (h : inc N S = true) (h5 : S.length = 5) : Five N S := ⟨(inc_spec h).1, (inc_spec h).2, h5⟩

/-- the common start of the two rules -/
lemma rule_start (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P (n + 2)) (h13 : n + 2 ≤ 13) {S : List ℕ} (h : Five (n + 2) S) {k : ℕ} (hk : k < 5)
    {g : Bool} (h1 : ¬ Holds (asg ω X C P n) (ncd (dropAt S k) (g == ev k), false)) (h2 : ¬ Holds (asg ω X C P n) (msk S, !g)) :
    Sgn (vl ω C P S) g ∧ ∃ B ⊆ im P (List.range (n + 2)), Beyond X (im P (dropAt S k)) B ∧ P (nt S k) ∈ B ∧
      ∀ i < n + 2, P i ∈ B ↔ i ∉ dropAt S k ∧ Sgn (sd ω P (dropAt S k) (P i)) (g == ev k) := by
  obtain ⟨t, ts⟩ := h.tet hk
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := P) (n := n) h13
  have ne := vl_ne (C := C) (ne0 hw) hX gn F h.nd h.lt (Or.inr h.len)
  rw [holds_or (hE _ h.srt h.lt (Or.inr h.len)) ne] at h2
  have hg := (sgn_or ne _).resolve_left h2
  rw [Bool.not_not] at hg
  unfold Holds at h1
  simp only [Bool.false_eq_true, iff_false, not_not] at h1
  rw [asg_ncd ts fun x hx => (t.lt x hx).trans_le h13] at h1
  obtain ⟨B, b1, b2, b3⟩ := beyond_of (ne0 hw) hX F t h1
  refine ⟨hg, B, b1, b2, ?_, b3⟩
  rw [b3 _ (h.lt _ (nt_mem (by rw [h.len]; exact hk)))]
  refine ⟨nt_notMem h hk, ?_⟩
  rw [sd_drop (ω := ω) (C := C) h.len hk, sgn_mul]
  rwa [show (ev k == (g == ev k)) = g by cases g <;> cases ev k <;> rfl]

theorem od_sound (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P (n + 2)) (h13 : n + 2 ≤ 13) {free : List (List ℕ)} (hR : RightAll X C P n free)
    {S : List ℕ} {k : ℕ} {l : List Bool} {c : ℕ} (hok : okOd n S k l c = true) (g : Bool) : CHolds (asg ω X C P n) (clOd S k g l c) := by
  classical
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := P) (n := n) h13
  unfold okOd at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := hok
  have h := five_of o1 (Nat.eq_of_beq_eq_true o2)
  have hk : k < 5 := Nat.blt_eq.mp o3
  have o4 : cnt l % 2 = 0 := Nat.eq_of_beq_eq_true o4
  obtain ⟨t, ts⟩ := h.tet hk
  by_contra hc
  unfold clOd at hc
  rw [cholds_cons, cholds_cons, cholds_app] at hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨hg, B, b1, b2, b3, b4⟩ := rule_start hw hX gn F h13 h hk h1 h2
  have hl := tail_false hw hX gn F hE h hg h4
  have ends : 0 ∈ dropAt S k ∨ 1 ∈ dropAt S k ∨ P 0 ∈ B ∨ P 1 ∈ B := by
    cases c with
    | zero =>
      have o5 : (isIn S 0 || isIn S 1) = true := o5
      rw [Bool.or_eq_true, isIn_iff, isIn_iff, mem_split h hk, mem_split h hk] at o5
      rcases o5 with (e | e) | (e | e)
      · rw [← e] at b3; tauto
      · tauto
      · rw [← e] at b3; tauto
      · tauto
    | succ j =>
      have o5 : (Nat.blt j 2 && !isIn (dropAt S k) j) = true := o5
      rw [Bool.and_eq_true, Bool.not_eq_true', isIn_false] at o5
      have j2 : j < 2 := Nat.blt_eq.mp o5.1
      have h3 : ¬ CHolds (asg ω X C P n) [litS (dropAt S k ++ [j]) (!(g == ev k))] := h3
      have h3 : ¬ Holds (asg ω X C P n) (litS (dropAt S k ++ [j]) (!(g == ev k))) := fun q => h3 ⟨_, by simp, q⟩
      rw [side_iff (ne0 hw) hX gn F hE t (by omega) o5.2] at h3
      have jT : P j ∉ im P (dropAt S k) := by rw [im_mem F t.lt (by omega)]; exact o5.2
      have := (sgn_or (sd_ne (ne0 hw) hX F t (F.mem j (by omega)) jT) _).resolve_left h3
      rw [Bool.not_not] at this
      have := (b4 j (by omega)).mpr ⟨o5.2, this⟩
      interval_cases j <;> tauto
  obtain ⟨_, r2, r3⟩ := hR _ ts t B b1 b2 ends (fun e => by rw [e] at b3; simp at b3)
  have e := im_insert (P := P) h hk
  have c5 : (im P S).card = 5 := by rw [im_card F h.lt h.nd, h.len]
  have key : Odd (posSet C (im P S)).card := by
    by_cases hB : 2 ≤ B.card
    · have := r3 hB _ b3; rwa [e] at this
    · have : B = {P (nt S k)} := by
        have c1 : B.card = 1 := by have := card_pos.mpr ⟨_, b3⟩; omega
        obtain ⟨w, rfl⟩ := card_eq_one.mp c1
        rw [mem_singleton.mp b3]
      rcases r2 _ this with r | ⟨x, _, r⟩
      · rw [e] at r; unfold Pat5 at r; rw [r, c5]; decide
      · rw [e] at r; unfold Pat1 at r; rw [r, card_singleton]; decide
  rw [card_posSet F h hl] at key
  exact (Nat.not_even_iff_odd.mpr key) (Nat.even_iff.mpr o4)

/-- clause of rule (ii): exactly one corner beyond, and the signs `l` are neither pattern (5) nor pattern (1) at `T` -/
def clLe (n : ℕ) (S : List ℕ) (k : ℕ) (g : Bool) (l : List Bool) : List Lit :=
  (ncd (dropAt S k) (g == ev k), false) :: (msk S, !g) :: (oth n S (dropAt S k) (g == ev k) ++ tail S g l)

def okLe (n : ℕ) (S : List ℕ) (k : ℕ) (l : List Bool) : Bool :=
  inc (n + 2) S && Nat.beq S.length 5 && Nat.blt k 5 && (Nat.beq (cnt l) 3 || (Nat.beq (cnt l) 1 && nb l k)) && (isIn S 0 || isIn S 1)

lemma oth_false (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P (n + 2)) (h13 : n + 2 ≤ 13) {S T : List ℕ} (t : Tet (n + 2) T) (hTS : ∀ x ∈ T, x ∈ S)
    {s : Bool} (hc : ¬ CHolds (asg ω X C P n) (oth n S T s)) : ∀ i < n + 2, i ∉ S → ¬ Sgn (sd ω P T (P i)) s := by
  intro i hi hS hs
  refine hc ⟨litS (T ++ [i]) s, List.mem_map.mpr ⟨i, ?_, rfl⟩, ?_⟩
  · rw [List.mem_filter]; exact ⟨List.mem_range.mpr hi, by simp [isIn_false.mpr hS]⟩
  · rwa [side_iff (ne0 hw) hX gn F (asg_geo h13) t hi fun h => hS (hTS i h)]

theorem le_sound (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P (n + 2)) (h13 : n + 2 ≤ 13) {free : List (List ℕ)} (hR : RightAll X C P n free)
    {S : List ℕ} {k : ℕ} {l : List Bool} (hok : okLe n S k l = true) (g : Bool) : CHolds (asg ω X C P n) (clLe n S k g l) := by
  classical
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := P) (n := n) h13
  unfold okLe at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := hok
  have h := five_of o1 (Nat.eq_of_beq_eq_true o2)
  have hk : k < 5 := Nat.blt_eq.mp o3
  obtain ⟨t, ts⟩ := h.tet hk
  by_contra hc
  unfold clLe at hc
  rw [cholds_cons, cholds_cons, cholds_app] at hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨hg, B, b1, b2, b3, b4⟩ := rule_start hw hX gn F h13 h hk h1 h2
  have hl := tail_false hw hX gn F hE h hg h4
  have ot := oth_false hw hX gn F h13 t (fun x hx => (mem_split h hk x).mpr (Or.inr hx)) h3
  have hB : B = {P (nt S k)} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨b3, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_im.mp (b1 hx)
    have hi := List.mem_range.mp hi
    obtain ⟨q1, q2⟩ := (b4 i hi).mp hx
    by_contra ne
    exact ot i hi (fun q => by rcases (mem_split h hk i).mp q with e | e; exacts [ne (by rw [e]), q1 e]) q2
  have ends : 0 ∈ dropAt S k ∨ 1 ∈ dropAt S k ∨ P 0 ∈ B ∨ P 1 ∈ B := by
    rw [Bool.or_eq_true, isIn_iff, isIn_iff, mem_split h hk, mem_split h hk] at o5
    rcases o5 with (e | e) | (e | e)
    · rw [← e] at b3; tauto
    · tauto
    · rw [← e] at b3; tauto
    · tauto
  obtain ⟨_, r2, _⟩ := hR _ ts t B b1 b2 ends (fun e => by rw [e] at b3; simp at b3)
  have e := im_insert (P := P) h hk
  have c5 : (im P S).card = 5 := by rw [im_card F h.lt h.nd, h.len]
  have cp := card_posSet F h hl
  rw [Bool.or_eq_true, Bool.and_eq_true] at o4
  rcases r2 _ hB with r | ⟨x, hx, r⟩
  · rw [e] at r; unfold Pat5 at r; rw [r, c5] at cp
    rcases o4 with o | o
    · have := Nat.eq_of_beq_eq_true o; omega
    · have := Nat.eq_of_beq_eq_true o.1; omega
  · rw [e] at r; unfold Pat1 at r
    rcases o4 with o | o
    · rw [r, card_singleton] at cp; have := Nat.eq_of_beq_eq_true o; omega
    · have := (mem_posSet F h hk).mpr ((hl k hk).mpr o.2)
      rw [r, mem_singleton] at this
      rw [← this, im_mem F t.lt (h.lt _ (nt_mem (by rw [h.len]; exact hk)))] at hx
      exact nt_notMem h hk hx

/-- clause of rule (i): nobody beyond, so the tetrahedron is positive -/
def clSu (n : ℕ) (T : List ℕ) (s : Bool) : List Lit := (ncd T s, false) :: (msk T, s) :: oth n T T s

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && eqL l m
  | _, _ => false
lemma eqL_iff {a b : List ℕ} (h : eqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons x a ih => cases b with
    | nil => cases h
    | cons y b => simp only [eqL, Bool.and_eq_true] at h; rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

def okSu (n : ℕ) (free : List (List ℕ)) (T : List ℕ) : Bool :=
  inc (n + 2) T && Nat.beq T.length 4 && (isIn T 0 || isIn T 1) && (!(isIn T 0 && isIn T 1) || free.any (eqL T))

theorem su_sound (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P (n + 2)) (h13 : n + 2 ≤ 13) (h5 : 5 ≤ X.card) {free : List (List ℕ)} (hR : RightAll X C P n free)
    {T : List ℕ} (hok : okSu n free T = true) (s : Bool) : CHolds (asg ω X C P n) (clSu n T s) := by
  classical
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := P) (n := n) h13
  unfold okSu at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
  obtain ⟨ts, tl⟩ := inc_spec o1
  have t : Tet (n + 2) T := ⟨ts.imp fun h => ne_of_lt h, tl, Nat.eq_of_beq_eq_true o2⟩
  by_contra hc
  unfold clSu at hc
  rw [cholds_cons, cholds_cons] at hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  unfold Holds at h1
  simp only [Bool.false_eq_true, iff_false, not_not] at h1
  rw [asg_ncd ts fun x hx => (tl x hx).trans_le h13] at h1
  obtain ⟨B, b1, b2, b3⟩ := beyond_of (ne0 hw) hX F t h1
  have ot := oth_false hw hX gn F h13 t (fun x hx => hx) h3
  have hB : B = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := mem_im.mp (b1 hx)
    have hi := List.mem_range.mp hi
    exact ot i hi ((b3 i hi).mp hx).1 ((b3 i hi).mp hx).2
  rw [Bool.or_eq_true, isIn_iff, isIn_iff] at o3
  obtain ⟨r1, _, _⟩ := hR _ ts t B b1 b2 (by tauto) (fun _ h0 h1 => by
    rw [isIn_iff.mpr h0, isIn_iff.mpr h1] at o4
    obtain ⟨f, hf, e⟩ := List.any_eq_true.mp (by simpa using o4)
    rwa [eqL_iff e])
  obtain ⟨x, hx, hxT⟩ : ∃ x ∈ X, x ∉ im P T := by
    by_contra k; push Not at k
    have := card_le_card (show X ⊆ im P T from k)
    rw [im_card F t.lt t.nd, t.len] at this; omega
  have p := r1 hB x (mem_sdiff.mpr ⟨hx, hxT⟩)
  rw [pos_iff (by rw [im_card F t.lt t.nd, t.len]), lam_im hw F t] at p
  -- `x` is not on the side `s`
  have hs : ¬ Sgn (sd ω P T x) s := by
    by_cases hn : ∀ i < n + 2, x ≠ P i
    · exact h1 x hx hn
    · push Not at hn
      obtain ⟨i, hi, rfl⟩ := hn
      exact ot i hi fun q => hxT ((im_mem F t.lt hi).mpr q)
  have hs := (sgn_or (sd_ne (ne0 hw) hX F t hx hxT) s).resolve_left hs
  have ne := vl_ne (C := C) (ne0 hw) hX gn F t.nd t.lt (Or.inl t.len)
  rw [holds_or (hE _ ts t.lt (Or.inl t.len)) ne] at h2
  have := sgn_prod hs ((sgn_or ne s).resolve_left h2)
  unfold Sgn at this
  simp [sg] at this; linarith

/-- clause for a known sign of a face -/
def clKi (S : List ℕ) (i : ℕ) (g m : Bool) : List Lit := [(msk S, !g), (msk (dropAt S i), (g == ev i) != m)]

theorem ki_sound (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P N) (hE : Geo ω C P N E) {S : List ℕ} (h : Five N S) {i : ℕ} (hi : i < 5) {m : Bool}
    (hm : Pos C (im P (dropAt S i)) (P (nt S i)) ↔ m = true) (g : Bool) : CHolds E (clKi S i g m) := by
  obtain ⟨t, ts⟩ := h.tet hi
  by_contra hc
  unfold clKi at hc
  rw [cholds_cons, cholds_cons] at hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, _⟩ := hc
  have ne := vl_ne (C := C) (ne0 hw) hX gn F h.nd h.lt (Or.inr h.len)
  rw [holds_or (hE _ h.srt h.lt (Or.inr h.len)) ne] at h1
  have hg := (sgn_or ne _).resolve_left h1
  rw [Bool.not_not] at hg
  have ne' := vl_ne (C := C) (ne0 hw) hX gn F t.nd t.lt (Or.inl t.len)
  rw [holds_or (hE _ ts t.lt (Or.inl t.len)) ne'] at h2
  rw [pos_val hw F h hi hg ((sgn_or ne' _).resolve_left h2)] at hm
  revert hm; cases g <;> cases ev i <;> cases m <;> simp

end Shapes.P707
#print axioms Shapes.P707.le_sound
#print axioms Shapes.P707.su_sound
#print axioms Shapes.P707.od_sound
