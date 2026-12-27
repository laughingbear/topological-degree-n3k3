import BelowSixth.Sign2

/-!
# P707, section 6: the sign model, part 3: which sides, which facts, and rules (i) to (iii)
`Ctx`: the listed facts of a pattern.  `Real`: they hold in a real shape, and all facts that may be used are right.
`gen`: the clauses.  `gen_sound`: they hold for the real signs.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {C : V5 → V4} {P : ℕ → V5} {N n : ℕ} {E : ℕ → Prop} {ω : ℝ}

/-! ## Sorting -/
lemma insS_mem (a : ℕ) (l : List ℕ) (x : ℕ) : x ∈ (insS a l).1 ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insS]
  | cons b l ih =>
    unfold insS
    cases Nat.blt b a with
    | false => simp
    | true => show x ∈ b :: (insS a l).1 ↔ _; simp only [List.mem_cons, ih]; tauto
lemma insS_len (a : ℕ) (l : List ℕ) : (insS a l).1.length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold insS
    cases Nat.blt b a with
    | false => rfl
    | true => show (b :: (insS a l).1).length = _; simp [ih]
lemma insS_sorted {a : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) (ha : a ∉ l) : (insS a l).1.Pairwise (· < ·) := by
  induction l with
  | nil => simp [insS]
  | cons b l ih =>
    unfold insS
    cases hb : Nat.blt b a with
    | false =>
      have : ¬ b < a := fun k => by rw [Nat.blt_eq.mpr k] at hb; cases hb
      have ne : a ≠ b := fun e => ha (by simp [e])
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := List.rel_of_pairwise_cons h hx; omega
    | true =>
      show (b :: (insS a l).1).Pairwise _
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih h.of_cons fun k => ha (List.mem_cons_of_mem _ k)⟩
      rcases (insS_mem a l x).mp hx with rfl | hx
      · exact Nat.blt_eq.mp hb
      · exact List.rel_of_pairwise_cons h hx
lemma srtS_all {l : List ℕ} (h : l.Nodup) : (srtS l).1.Pairwise (· < ·) ∧ (∀ x, x ∈ (srtS l).1 ↔ x ∈ l) ∧ (srtS l).1.length = l.length := by
  induction l with
  | nil => simp [srtS]
  | cons a l ih =>
    obtain ⟨i1, i2, i3⟩ := ih h.of_cons
    refine ⟨insS_sorted i1 fun k => (List.nodup_cons.mp h).1 ((i2 a).mp k), fun x => ?_, ?_⟩
    · show x ∈ (insS a (srtS l).1).1 ↔ _; rw [insS_mem, i2, List.mem_cons]
    · show (insS a (srtS l).1).1.length = _; rw [insS_len, i3]; rfl

lemma litS_iff (hω : ω ≠ 0) (hX : Config X) (g : Gen4 X C) (F : Fr X P N) (hE : Geo ω C P N E) {l : List ℕ} (h : l.Nodup) (hN : ∀ x ∈ l, x < N)
    (hl : l.length = 4 ∨ l.length = 5) (b : Bool) : Holds E (litS l b) ↔ Sgn (vl ω C P l) b := by
  obtain ⟨s1, s2, s3⟩ := srtS_all h
  have b' : ∀ x ∈ (srtS l).1, x < N := fun x hx => hN x ((s2 x).mp hx)
  unfold litS
  rw [holds_or (hE _ s1 b' (by rw [s3]; exact hl)) (vl_ne hω hX g F (s1.imp fun h => ne_of_lt h) b' (by rw [s3]; exact hl))]
  have := srt_spec (ω := ω) (C := C) (P := P) l []
  simp only [List.nil_append] at this
  rw [this, sgn_mul]

/-! ## Sides of a tetrahedron -/

/-- points of a list of names -/
noncomputable def im (P : ℕ → V5) (l : List ℕ) : Finset V5 := (l.map P).toFinset

lemma mem_im {l : List ℕ} {x : V5} : x ∈ im P l ↔ ∃ i ∈ l, P i = x := by unfold im; rw [List.mem_toFinset, List.mem_map]
lemma im_mem (F : Fr X P N) {l : List ℕ} (h : ∀ i ∈ l, i < N) {j : ℕ} (hj : j < N) : P j ∈ im P l ↔ j ∈ l := by
  rw [mem_im]
  exact ⟨fun ⟨i, hi, e⟩ => F.inj i (h i hi) j hj e ▸ hi, fun h => ⟨j, h, rfl⟩⟩
lemma im_card (F : Fr X P N) {l : List ℕ} (h : ∀ i ∈ l, i < N) (nd : l.Nodup) : (im P l).card = l.length := by
  unfold im; rw [List.toFinset_card_of_nodup (nd_of F nd h), List.length_map]
lemma im_sub (F : Fr X P N) {l : List ℕ} (h : ∀ i ∈ l, i < N) : im P l ⊆ X := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := mem_im.mp hx; exact F.mem i (h i hi)

/-- value of a point against a tetrahedron -/
noncomputable def sd (ω : ℝ) (P : ℕ → V5) : List ℕ → V5 → ℝ
  | [a, b, c, d], x => ω * d5 (P a) (P b) (P c) (P d) x
  | _, _ => 0

lemma sd_vl {T : List ℕ} (h : T.length = 4) (v : ℕ) : sd ω P T (P v) = vl ω C P (T ++ [v]) := by
  match T, h with
  | [a, b, c, d], _ => rfl

lemma sd_lin {T : List ℕ} (h : T.length = 4) : ∃ l : V5 →ₗ[ℝ] ℝ, (∀ x, l x = sd ω P T x) ∧ ∀ t ∈ im P T, l t = 0 := by
  match T, h with
  | [a, b, c, d], _ =>
    obtain ⟨l, e⟩ := d5_lin (P a) (P b) (P c) (P d)
    refine ⟨ω • l, fun x => by rw [LinearMap.smul_apply, e]; rfl, fun t ht => ?_⟩
    rw [LinearMap.smul_apply, e, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    simp only [mem_im, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨i, rfl | rfl | rfl | rfl, rfl⟩ := ht
    · exact d5_zero (v := ![P i, P b, P c, P d, P i]) (i := 0) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![P a, P i, P c, P d, P i]) (i := 1) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![P a, P b, P i, P d, P i]) (i := 2) (j := 4) rfl (by decide)
    · exact d5_zero (v := ![P a, P b, P c, P i, P i]) (i := 3) (j := 4) rfl (by decide)

/-- a tetrahedron given by four increasing names -/
structure Tet (N : ℕ) (T : List ℕ) : Prop where
  nd : T.Nodup
  lt : ∀ i ∈ T, i < N
  len : T.length = 4

/-- two linear functions that vanish on `T` are proportional -/
lemma ratio (hX : Config X) (F : Fr X P N) {T : List ℕ} (h : Tet N T) {y : V5 →ₗ[ℝ] ℝ} (hy : ∀ t ∈ im P T, y t = 0) {u v : V5}
    (hu : u ∈ X) (huT : u ∉ im P T) : sd ω P T v * y u = sd ω P T u * y v := by
  obtain ⟨l, e, hl⟩ := sd_lin (ω := ω) (P := P) h.len
  have c := im_card F h.lt h.nd
  rw [h.len] at c
  have a := dL_prop hX (im_sub F h.lt) c hu huT hl v
  have b := dL_prop hX (im_sub F h.lt) c hu huT hy v
  have n0 := dL_ne hX (im_sub F h.lt) c hu huT
  rw [e, e] at a
  apply mul_right_cancel₀ n0
  linear_combination y u * a - sd ω P T u * b

lemma sd_ne (hω : ω ≠ 0) (hX : Config X) (F : Fr X P N) {T : List ℕ} (h : Tet N T) {x : V5} (hx : x ∈ X) (hxT : x ∉ im P T) : sd ω P T x ≠ 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, T = [a, b, c, d] := by
    match T, h.len with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  refine mul_ne_zero hω <| d5_ne hX (F.mem _ (h.lt _ (by simp))) (F.mem _ (h.lt _ (by simp))) (F.mem _ (h.lt _ (by simp))) (F.mem _ (h.lt _ (by simp))) hx ?_
  have := nd_of F h.nd h.lt
  have k : ([P a, P b, P c, P d] ++ [x]).Nodup := List.nodup_append.mpr ⟨this, by simp, by
    intro y hy z hz e
    rw [List.mem_singleton] at hz; subst hz; subst e
    exact hxT (List.mem_toFinset.mpr hy)⟩
  exact k

/-- same side / different sides, from a fact -/
lemma bey_side (hX : Config X) (F : Fr X P N) {T : List ℕ} (h : Tet N T) {B : Finset V5} (hB : Beyond X (im P T) B) {u v : V5} (hu : u ∈ X)
    (huT : u ∉ im P T) (hv : v ∈ X) (hvT : v ∉ im P T) {b : Bool} (hs : Sgn (sd ω P T u) b) :
    ((u ∈ B ↔ v ∈ B) → Sgn (sd ω P T v) b) ∧ (¬ (u ∈ B ↔ v ∈ B) → Sgn (sd ω P T v) (!b)) := by
  obtain ⟨_, _, _, y, y0, y1, y2⟩ := hB
  have r := ratio (ω := ω) hX F h y0 hu huT (v := v)
  unfold Sgn at *
  have hh : sg b * sd ω P T v * y u = sg b * sd ω P T u * y v := by rw [mul_assoc, r, mul_assoc]
  rw [sg_not]
  by_cases h1 : u ∈ B <;> by_cases h2 : v ∈ B <;> simp only [h1, h2, iff_true, iff_false, not_true_eq_false, not_false_eq_true,
    IsEmpty.forall_iff, forall_true_left, true_and, and_true]
  · have a := y1 u h1; have c := y1 v h2; nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hs) c]
  · have a := y1 u h1; have c := y2 v hv hvT h2
    by_contra k; nlinarith [mul_pos hs c]
  · have a := y2 u hu huT h1; have c := y1 v h2
    by_contra k; nlinarith [mul_neg_of_pos_of_neg hs c]
  · have a := y2 u hu huT h1; have c := y2 v hv hvT h2
    by_contra k; nlinarith [mul_pos hs c]

/-! ## The assignment -/

/-- "no corner without a name lies on the side `s` of `T`" -/
def NS (ω : ℝ) (X : Finset V5) (P : ℕ → V5) (n : ℕ) (T : List ℕ) (s : Bool) : Prop :=
  ∀ x ∈ X, (∀ i < n + 2, x ≠ P i) → ¬ Sgn (sd ω P T x) s

/-- number of the variable for `NS` -/
def ncd (T : List ℕ) (s : Bool) : ℕ := Nat.add (msk T) (Bool.rec 8192 16384 s)

/-- the real signs -/
def asg (ω : ℝ) (X : Finset V5) (C : V5 → V4) (P : ℕ → V5) (n : ℕ) (k : ℕ) : Prop :=
  if k < 8192 then 0 < vl ω C P (Nat.bitIndices k) else NS ω X P n (Nat.bitIndices (k % 8192)) (decide (16384 ≤ k))

lemma msk_lt {l : List ℕ} (h : l.Pairwise (· < ·)) (hN : ∀ x ∈ l, x < 13) : msk l < 8192 := by
  apply Nat.lt_pow_two_of_testBit (n := 13)
  intro i hi
  by_contra k
  have : i ∈ Nat.bitIndices (msk l) := Nat.mem_bitIndices.mpr (by simpa using k)
  rw [msk_bits h] at this
  have := hN i this; omega

lemma asg_geo (hN : N ≤ 13) : Geo ω C P N (asg ω X C P n) := by
  intro l h1 h2 _
  unfold asg
  rw [ite_eq_left (msk_lt h1 fun x hx => (h2 x hx).trans_le hN), msk_bits h1]

lemma asg_ncd {T : List ℕ} (h : T.Pairwise (· < ·)) (hN : ∀ x ∈ T, x < 13) (s : Bool) : asg ω X C P n (ncd T s) ↔ NS ω X P n T s := by
  have k := msk_lt h hN
  unfold asg
  cases s with
  | false =>
    have e : ncd T false = msk T + 8192 := rfl
    rw [e, ite_eq_right (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt k, msk_bits h, decide_eq_false (by omega)]
  | true =>
    have e : ncd T true = msk T + 16384 := rfl
    rw [e, ite_eq_right (by omega), show (msk T + 16384) % 8192 = msk T by omega, msk_bits h, decide_eq_true (by omega)]

/-! ## Facts -/

/-- a listed fact: tetrahedron, corners beyond it -/
abbrev Fact := List ℕ × List ℕ

def isIn (l : List ℕ) (x : ℕ) : Bool := l.any fun y => Nat.beq x y
lemma isIn_iff {l : List ℕ} {x : ℕ} : isIn l x = true ↔ x ∈ l := by
  unfold isIn; rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, e⟩ => (Nat.eq_of_beq_eq_true e) ▸ hy, fun h => ⟨x, h, Nat.beq_refl x⟩⟩
lemma isIn_false {l : List ℕ} {x : ℕ} : isIn l x = false ↔ x ∉ l := by rw [← isIn_iff]; simp

/-- the fact holds -/
structure FactOk (X : Finset V5) (P : ℕ → V5) (M : ℕ) (f : Fact) : Prop where
  srt : f.1.Pairwise (· < ·)
  tet : Tet M f.1
  lt : ∀ i ∈ f.2, i < M
  bey : Beyond X (im P f.1) (im P f.2)

/-- clause "`u` and `v` lie on the same side / on different sides" -/
def clFa (f : Fact) (u v : ℕ) (z : Bool) : List Lit :=
  [litS (f.1 ++ [u]) (!z), litS (f.1 ++ [v]) ((isIn f.2 u == isIn f.2 v) == z)]

lemma nd_app {T : List ℕ} (h : Tet N T) {v : ℕ} (hv : v ∉ T) : (T ++ [v]).Nodup :=
  List.nodup_append.mpr ⟨h.nd, by simp, by intro y hy z hz e; rw [List.mem_singleton] at hz; subst hz; subst e; exact hv hy⟩

lemma side_iff (hω : ω ≠ 0) (hX : Config X) (g : Gen4 X C) (F : Fr X P N) (hE : Geo ω C P N E) {T : List ℕ} (h : Tet N T) {v : ℕ} (hv : v < N) (hvT : v ∉ T)
    (b : Bool) : Holds E (litS (T ++ [v]) b) ↔ Sgn (sd ω P T (P v)) b := by
  rw [sd_vl (ω := ω) (C := C) h.len]
  refine litS_iff hω hX g F hE (nd_app h hvT) (fun x hx => ?_) (by simp [h.len]) b
  rcases List.mem_append.mp hx with hx | hx
  · exact h.lt x hx
  · rw [List.mem_singleton] at hx; omega

lemma FactOk.mono {M : ℕ} {f : Fact} (h : FactOk X P M f) (hM : M ≤ N) : FactOk X P N f :=
  ⟨h.srt, ⟨h.tet.nd, fun i hi => (h.tet.lt i hi).trans_le hM, h.tet.len⟩, fun i hi => (h.lt i hi).trans_le hM, h.bey⟩

theorem fa_sound (hω : ω ≠ 0) (hX : Config X) (g : Gen4 X C) (F : Fr X P N) (hE : Geo ω C P N E) {f : Fact} (hf : FactOk X P N f) {u v : ℕ}
    (hu : u < N) (hv : v < N) (huT : u ∉ f.1) (hvT : v ∉ f.1) (z : Bool) : CHolds E (clFa f u v z) := by
  by_contra hc
  have h1 : ¬ Holds E (litS (f.1 ++ [u]) (!z)) := fun h => hc ⟨_, by simp [clFa], h⟩
  have h2 : ¬ Holds E (litS (f.1 ++ [v]) ((isIn f.2 u == isIn f.2 v) == z)) := fun h => hc ⟨_, by simp [clFa], h⟩
  have uT : P u ∉ im P f.1 := by rwa [im_mem F hf.tet.lt hu]
  have vT : P v ∉ im P f.1 := by rwa [im_mem F hf.tet.lt hv]
  rw [side_iff hω hX g F hE hf.tet hu huT] at h1
  rw [side_iff hω hX g F hE hf.tet hv hvT] at h2
  have k := (sgn_or (sd_ne hω hX F hf.tet (F.mem u hu) uT) (!z)).resolve_left h1
  rw [Bool.not_not] at k
  obtain ⟨a, b⟩ := bey_side hX F hf.tet hf.bey (F.mem u hu) uT (F.mem v hv) vT k
  rw [im_mem F hf.lt hu, im_mem F hf.lt hv] at a b
  apply h2
  cases e1 : isIn f.2 u <;> cases e2 : isIn f.2 v <;> simp only [isIn_iff, isIn_false] at e1 e2 <;>
    simp only [e1, e2, iff_self, iff_true, iff_false, not_true_eq_false, not_false_eq_true, IsEmpty.forall_iff, forall_true_left] at a b
  · simpa using a
  · simpa using b
  · simpa using b
  · simpa using a

/-- clause "nobody else beyond" from a fact -/
def clEm (f : Fact) (v : ℕ) (s : Bool) : List Lit := [litS (f.1 ++ [v]) (isIn f.2 v != s), (ncd f.1 s, true)]

theorem em_sound (hω : ω ≠ 0) (hX : Config X) (g : Gen4 X C) (F : Fr X P (n + 2)) (h13 : n + 2 ≤ 13) {f : Fact} (hf : FactOk X P (n + 2) f) {v : ℕ}
    (hv : v < n + 2) (hvT : v ∉ f.1) (s : Bool) : CHolds (asg ω X C P n) (clEm f v s) := by
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := P) (n := n) h13
  by_contra hc
  have h1 : ¬ Holds (asg ω X C P n) (litS (f.1 ++ [v]) (isIn f.2 v != s)) := fun h => hc ⟨_, by simp [clEm], h⟩
  have h2 : ¬ Holds (asg ω X C P n) (ncd f.1 s, true) := fun h => hc ⟨_, by simp [clEm], h⟩
  unfold Holds at h2
  simp only [iff_true] at h2
  rw [asg_ncd hf.srt fun x hx => (hf.tet.lt x hx).trans_le h13] at h2
  apply h2
  intro x hx hn hs
  have vT : P v ∉ im P f.1 := by rwa [im_mem F hf.tet.lt hv]
  have xT : x ∉ im P f.1 := fun k => by obtain ⟨i, hi, e⟩ := mem_im.mp k; exact hn i (hf.tet.lt i hi) e.symm
  have xB : x ∉ im P f.2 := fun k => by obtain ⟨i, hi, e⟩ := mem_im.mp k; exact hn i (hf.lt i hi) e.symm
  obtain ⟨a, b⟩ := bey_side hX F hf.tet hf.bey hx xT (F.mem v hv) vT hs
  rw [im_mem F hf.lt hv] at a b
  apply h1
  rw [side_iff hω hX g F hE hf.tet hv hvT]
  cases e : isIn f.2 v <;> simp only [isIn_iff, isIn_false] at e
  · simpa using a (by simp [e, xB])
  · simpa using b (by simp [e, xB])

/-- all corners beyond `T` are named, so they are the listed ones -/
lemma beyond_of (hω : ω ≠ 0) (hX : Config X) (F : Fr X P (n + 2)) {T : List ℕ} (h : Tet (n + 2) T) {s : Bool} (hN : NS ω X P n T s) :
    ∃ B ⊆ im P (List.range (n + 2)), Beyond X (im P T) B ∧ ∀ i < n + 2, P i ∈ B ↔ i ∉ T ∧ Sgn (sd ω P T (P i)) s := by
  classical
  obtain ⟨l, e, hl⟩ := sd_lin (ω := ω) (P := P) h.len
  refine ⟨(X \ im P T).filter fun x => Sgn (sd ω P T x) s, fun x hx => ?_, ⟨im_sub F h.lt, ?_, filter_subset _ _, - (sg s) • l, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hx
    by_contra k
    exact hN x (mem_sdiff.mp h1).1 (fun i hi e => k (mem_im.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩)) h2
  · rw [im_card F h.lt h.nd, h.len]
  · intro x hx; simp [hl x hx]
  · intro x hx
    have := (mem_filter.mp hx).2
    unfold Sgn at this
    simp only [LinearMap.smul_apply, smul_eq_mul, e]; linarith
  · intro x hx hxT hxB
    have k : ¬ Sgn (sd ω P T x) s := fun k => hxB (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, hxT⟩, k⟩)
    have := (sgn_or (sd_ne hω hX F h hx hxT) s).resolve_left k
    unfold Sgn at this; rw [sg_not] at this
    simp only [LinearMap.smul_apply, smul_eq_mul, e]; linarith
  · intro i hi
    rw [mem_filter, mem_sdiff, im_mem F h.lt hi]
    simp [F.mem i hi]

end Shapes.P707
