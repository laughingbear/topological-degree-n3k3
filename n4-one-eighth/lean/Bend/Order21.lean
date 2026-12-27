import Mathlib

/-!
# P1082, section 9 (the order of the real numbers), in finite form
-/
open Finset
namespace Shapes.Loeb

section
variable {ι : Type} [DecidableEq ι] {J : Finset ι} {w : ι → ℝ}

open Classical in
/-- weight of a condition -/
noncomputable def wt (J : Finset ι) (w : ι → ℝ) (P : ι → Prop) : ℝ := ∑ r ∈ J, if P r then w r else 0

omit [DecidableEq ι] in
lemma wt_mono (w0 : ∀ r ∈ J, 0 ≤ w r) {P Q : ι → Prop} (h : ∀ r ∈ J, P r → Q r) : wt J w P ≤ wt J w Q := by
  classical
  refine sum_le_sum fun r hr => ?_
  by_cases p : P r
  · simp [p, h r hr p]
  · rw [if_neg p]; split_ifs; exacts [w0 r hr, le_rfl]
omit [DecidableEq ι] in
lemma wt_nn (w0 : ∀ r ∈ J, 0 ≤ w r) (P : ι → Prop) : 0 ≤ wt J w P := by
  classical
  exact sum_nonneg fun r hr => by split_ifs; exacts [w0 r hr, le_rfl]
omit [DecidableEq ι] in
lemma wt_not (P : ι → Prop) : wt J w P + wt J w (fun r => ¬ P r) = wt J w fun _ => True := by
  classical
  unfold wt; rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
  by_cases p : P r <;> simp [p]
omit [DecidableEq ι] in
lemma wt_and (P Q : ι → Prop) : wt J w P = wt J w (fun r => P r ∧ Q r) + wt J w fun r => P r ∧ ¬ Q r := by
  classical
  unfold wt; rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
  by_cases p : P r <;> by_cases q : Q r <;> simp [p, q]
omit [DecidableEq ι] in
lemma wt_or (w0 : ∀ r ∈ J, 0 ≤ w r) (P Q : ι → Prop) : wt J w (fun r => P r ∨ Q r) ≤ wt J w P + wt J w Q := by
  classical
  unfold wt; rw [← sum_add_distrib]; refine sum_le_sum fun r hr => ?_
  have := w0 r hr
  by_cases p : P r <;> by_cases q : Q r <;> simp [p, q, this]

/-- the numbers of the next lemma -/
lemma mid_num {p q r η c : ℝ} (c0 : 0 < c) (c1 : c ≤ 1 / 4) (hη : η ≤ c ^ 2 / 1000) (hp1 : c ≤ p) (hp2 : p ≤ 1 - c) (hq1 : c ≤ q) (hq2 : q ≤ 1 - c)
    (h1 : p * q ≤ p * r + 2 * η) (h2 : p * q ≤ q * r + 2 * η) (h3 : r - q + p * q - p * r ≤ 4 * η) (h4 : r - p + p * q - q * r ≤ 4 * η) (o : r ≤ p * r + q * r - p * q + 4 * η) : False := by
  set δ := c / 1000 with hδ
  have ηδ : η ≤ c * δ := by rw [hδ]; nlinarith
  have δ0 : 0 < δ := by positivity
  have low : ∀ {y z : ℝ}, c ≤ y → y * z ≤ 4 * (c * δ) → z ≤ 4 * δ := fun {y z} hy h => by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc c0
    have := mul_le_mul_of_nonneg_right hy (by linarith : 0 ≤ z)
    linarith
  have b1 := low hp1 (z := q - r) (by linarith [mul_pos c0 δ0])
  have b2 := low hq1 (z := p - r) (by linarith [mul_pos c0 δ0])
  have b3 := low (by linarith : c ≤ 1 - p) (z := r - q) (by linarith)
  have b4 := low (by linarith : c ≤ 1 - q) (z := r - p) (by linarith)
  have p0 : 0 ≤ p := by linarith
  have e : p * r + q * r - p * q = p * p + 2 * (p * (r - p)) + (q - p) * (r - p) := by ring
  have e1 : p * (r - p) ≤ 4 * δ := by nlinarith
  have e2 : (q - p) * (r - p) ≤ 8 * δ := by
    have x1 : |q - p| ≤ 8 * δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have x2 : |r - p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ |(q - p) * (r - p)| := le_abs_self _
      _ = |q - p| * |r - p| := abs_mul _ _
      _ ≤ 8 * δ * 1 := mul_le_mul x1 x2 (abs_nonneg _) (by linarith)
      _ = _ := mul_one _
  have e3 : c * (1 - c) ≤ p * (1 - p) := by nlinarith
  have e4 : η ≤ δ := ηδ.trans (by nlinarith)
  have e5 : c * (3 / 4) ≤ c * (1 - c) := mul_le_mul_of_nonneg_left (by linarith) c0.le
  have : p * (1 - p) ≤ 24 * δ := by linarith
  linarith

omit [DecidableEq ι] in
/-- **three conditions that are nearly independent in pairs**, `P ∧ Q → R`, `¬P ∧ ¬Q → ¬R`: one of the first two is nearly certain or nearly impossible -/
lemma mid {P Q R : ι → Prop} {p q r η c : ℝ} (w0 : ∀ r ∈ J, 0 ≤ w r) (tot : |wt J w (fun _ => True) - 1| ≤ η) (hp : |wt J w P - p| ≤ η) (hq : |wt J w Q - q| ≤ η) (hr : |wt J w R - r| ≤ η)
    (pq : |wt J w (fun i => P i ∧ Q i) - p * q| ≤ η) (pr : |wt J w (fun i => P i ∧ R i) - p * r| ≤ η) (qr : |wt J w (fun i => Q i ∧ R i) - q * r| ≤ η)
    (h1 : ∀ i ∈ J, P i → Q i → R i) (h2 : ∀ i ∈ J, ¬ P i → ¬ Q i → ¬ R i) (c0 : 0 < c) (c1 : c ≤ 1 / 4) (hη : η ≤ c ^ 2 / 1000) (hp1 : c ≤ p) (hp2 : p ≤ 1 - c) (hq1 : c ≤ q) (hq2 : q ≤ 1 - c) :
    False := by
  have e0 : 0 ≤ η := (abs_nonneg _).trans hp
  rw [abs_le] at tot hp hq hr pq pr qr
  obtain ⟨_, _⟩ := tot; obtain ⟨_, _⟩ := hp; obtain ⟨_, _⟩ := hq; obtain ⟨_, _⟩ := hr; obtain ⟨_, _⟩ := pq; obtain ⟨_, _⟩ := pr; obtain ⟨_, _⟩ := qr
  -- P and Q imply R
  have a1 : wt J w (fun i => P i ∧ Q i) ≤ wt J w fun i => P i ∧ R i := wt_mono w0 fun i hi h => ⟨h.1, h1 i hi h.1 h.2⟩
  have a2 : wt J w (fun i => P i ∧ Q i) ≤ wt J w fun i => Q i ∧ R i := wt_mono w0 fun i hi h => ⟨h.2, h1 i hi h.1 h.2⟩
  -- the complements
  have n1 : wt J w (fun i => ¬ P i ∧ ¬ Q i) ≤ wt J w fun i => ¬ P i ∧ ¬ R i := wt_mono w0 fun i hi h => ⟨h.1, h2 i hi h.1 h.2⟩
  have n2 : wt J w (fun i => ¬ P i ∧ ¬ Q i) ≤ wt J w fun i => ¬ Q i ∧ ¬ R i := wt_mono w0 fun i hi h => ⟨h.2, h2 i hi h.1 h.2⟩
  have f : ∀ S T : ι → Prop, wt J w (fun i => ¬ S i ∧ ¬ T i) = wt J w (fun _ => True) - wt J w S - wt J w T + wt J w fun i => S i ∧ T i := fun S T => by
    have h1 := wt_not (J := J) (w := w) S
    have h2 := wt_and (J := J) (w := w) (fun i => ¬ S i) T
    have h3 := wt_and (J := J) (w := w) T S
    have h4 : wt J w (fun i => T i ∧ S i) = wt J w fun i => S i ∧ T i := by simp only [and_comm]
    have h5 : wt J w (fun i => T i ∧ ¬ S i) = wt J w fun i => ¬ S i ∧ T i := by simp only [and_comm]
    linarith
  rw [f, f] at n1 n2
  -- R implies P or Q
  have o : wt J w R ≤ wt J w (fun i => P i ∧ R i) + wt J w (fun i => Q i ∧ R i) - wt J w fun i => P i ∧ Q i := by
    classical
    have : wt J w R + wt J w (fun i => P i ∧ Q i) ≤ wt J w (fun i => P i ∧ R i) + wt J w fun i => Q i ∧ R i := by
      unfold wt; rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have := w0 i hi
      by_cases x : P i <;> by_cases y : Q i
      · simp [x, y, h1 i hi x y]
      · by_cases z : R i <;> simp [x, y, z]
      · by_cases z : R i <;> simp [x, y, z]
      · simp [x, y, h2 i hi x y]
    linarith
  exact mid_num (r := r) c0 c1 hη hp1 hp2 hq1 hq2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

omit [DecidableEq ι] in
/-- a function without a middle threshold is nearly constant -/
lemma conc1 {T : Finset ι} (ne : T.Nonempty) {a : ι → ℝ} (a0 : ∀ r ∈ T, 0 ≤ a r) (tot : wt T a (fun _ => True) ≤ 1) {f : ι → ℝ} {c : ℝ} (c0 : 0 < c)
    (h : ∀ t : ℝ, wt T a (fun r => t < f r) < c ∨ 1 - c < wt T a fun r => t < f r) : ∃ i0, wt T a (fun r => f r ≠ i0) ≤ 2 * c := by
  classical
  let V := (T.image f).filter fun v => wt T a (fun r => v < f r) < c
  have Vne : V.Nonempty := by
    obtain ⟨r, hr, hm⟩ := exists_max_image T f ne
    refine ⟨f r, mem_filter.mpr ⟨mem_image_of_mem _ hr, ?_⟩⟩
    refine lt_of_le_of_lt (le_of_eq (sum_eq_zero fun i hi => if_neg (not_lt.mpr (hm i hi)))) c0
  obtain ⟨v0, h0, hmin⟩ := exists_min_image V id Vne
  obtain ⟨h1, h2⟩ := mem_filter.mp h0
  refine ⟨v0, ?_⟩
  have s : wt T a (fun r => f r ≠ v0) ≤ wt T a (fun r => f r < v0) + wt T a fun r => v0 < f r :=
    (wt_mono a0 fun r _ hr => lt_or_gt_of_ne hr).trans (wt_or a0 _ _)
  suffices wt T a (fun r => f r < v0) ≤ c by linarith
  by_cases e : (T.filter fun r => f r < v0).Nonempty
  · obtain ⟨r, hr, hm⟩ := exists_max_image _ f e
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    have : ¬ wt T a (fun i => f r < f i) < c := fun hc => absurd (hmin (f r) (mem_filter.mpr ⟨mem_image_of_mem _ hr1, hc⟩)) (not_le.mpr hr2)
    have h3 := (h (f r)).resolve_left this
    have h4 := wt_not (J := T) (w := a) fun i => f r < f i
    have h5 : wt T a (fun i => f i < v0) ≤ wt T a fun i => ¬ f r < f i := wt_mono a0 fun i hi h => not_lt.mpr (hm i (mem_filter.mpr ⟨hi, h⟩))
    linarith
  · rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at e
    refine le_trans (le_of_eq (sum_eq_zero fun i hi => if_neg (e hi))) c0.le

/-- a group: a label for every index, a weight that depends on the label only, total weight of the labels at most `1` -/
structure Grp (J : Finset ι) {L : Type} (F : ι → L) (a : ι → ℝ) : Prop where
  nn : ∀ r ∈ J, 0 ≤ a r
  eq : ∀ r ∈ J, ∀ r' ∈ J, F r = F r' → a r = a r'
  le : ∀ T ⊆ J, Set.InjOn F T → ∑ r ∈ T, a r ≤ 1

omit [DecidableEq ι] in
/-- **two groups**: with representatives `T`, `T'` of the labels, `a r · a' r` is nearly the product weight -/
lemma Grp.pair {L L' : Type} {F : ι → L} {F' : ι → L'} {a a' : ι → ℝ} (h : Grp J F a) (h' : Grp J F' a') (inj : ∀ r ∈ J, ∀ r' ∈ J, F r = F r' → F' r = F' r' → r = r')
    {T T' : Finset ι} (hT : T ⊆ J) (iT : Set.InjOn F T) (cT : ∀ r ∈ J, ∃ t ∈ T, F t = F r) (hT' : T' ⊆ J) (iT' : Set.InjOn F' T') (cT' : ∀ r ∈ J, ∃ t ∈ T', F' t = F' r)
    {η : ℝ} (tot : 1 - η ≤ ∑ r ∈ J, a r * a' r) {P P' : ι → Prop} (hP : ∀ r ∈ J, ∀ r' ∈ J, F r = F r' → (P r ↔ P r')) (hP' : ∀ r ∈ J, ∀ r' ∈ J, F' r = F' r' → (P' r ↔ P' r')) :
    |wt J (fun r => a r * a' r) (fun r => P r ∧ P' r) - wt T a P * wt T' a' P'| ≤ η := by
  classical
  choose! g g1 g2 using cT
  choose! g' g1' g2' using cT'
  let φ : ι → ι × ι := fun r => (g r, g' r)
  have φi : ∀ r ∈ J, ∀ r' ∈ J, φ r = φ r' → r = r' := fun r hr r' hr' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
    exact inj r hr r' hr' (by rw [← g2 r hr, ← g2 r' hr']; exact congrArg F e1) (by rw [← g2' r hr, ← g2' r' hr']; exact congrArg F' e2)
  have φm : ∀ r ∈ J, φ r ∈ T ×ˢ T' := fun r hr => mem_product.mpr ⟨g1 r hr, g1' r hr⟩
  have va : ∀ r ∈ J, a (g r) * a' (g' r) = a r * a' r := fun r hr => by rw [h.eq _ (hT (g1 r hr)) r hr (g2 r hr), h'.eq _ (hT' (g1' r hr)) r hr (g2' r hr)]
  -- the weight of any condition on the pairs
  let w2 : ι × ι → ℝ := fun z => a z.1 * a' z.2
  have w20 : ∀ z ∈ T ×ˢ T', 0 ≤ w2 z := fun z hz => mul_nonneg (h.nn _ (hT (mem_product.mp hz).1)) (h'.nn _ (hT' (mem_product.mp hz).2))
  have im : ∀ R : ι × ι → Prop, wt (J.image φ) w2 R = wt J (fun r => a r * a' r) fun r => R (φ r) := fun R => by
    unfold wt; rw [sum_image fun r hr r' hr' e => φi r hr r' hr' e]
    refine sum_congr rfl fun r hr => ?_
    split_ifs; exacts [va r hr, rfl]
  have sub : J.image φ ⊆ T ×ˢ T' := image_subset_iff.mpr φm
  have pr : ∀ (R R' : ι → Prop), wt (T ×ˢ T') w2 (fun z => R z.1 ∧ R' z.2) = wt T a R * wt T' a' R' := fun R R' => by
    unfold wt; rw [sum_product, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases x : R i <;> by_cases y : R' j <;> simp [x, y, w2]
  have le1 : wt T a (fun _ => True) ≤ 1 := by simpa [wt] using h.le T hT iT
  have le1' : wt T' a' (fun _ => True) ≤ 1 := by simpa [wt] using h'.le T' hT' iT'
  have all : wt (T ×ˢ T') w2 (fun _ => True) ≤ 1 := by
    have := pr (fun _ => True) fun _ => True
    simp only [and_self] at this; rw [this]
    exact mul_le_one₀ le1 (wt_nn (fun r hr => h'.nn r (hT' hr)) _) le1'
  have out : ∀ R : ι × ι → Prop, wt (T ×ˢ T') w2 R - wt (J.image φ) w2 R ≤ η ∧ 0 ≤ wt (T ×ˢ T') w2 R - wt (J.image φ) w2 R := fun R => by
    have split : ∀ R, wt (T ×ˢ T') w2 R - wt (J.image φ) w2 R = wt ((T ×ˢ T') \ J.image φ) w2 R := fun R => by
      unfold wt; rw [← sum_sdiff sub]; ring
    have nn := wt_nn (J := (T ×ˢ T') \ J.image φ) (w := w2) fun z hz => w20 z (mem_sdiff.mp hz).1
    rw [split]
    refine ⟨?_, nn _⟩
    have h1 := wt_mono (J := (T ×ˢ T') \ J.image φ) (w := w2) (fun z hz => w20 z (mem_sdiff.mp hz).1) (P := R) (Q := fun _ => True) fun _ _ _ => trivial
    have h2 := split fun _ => True
    have h3 := im fun _ => True
    have h4 : wt J (fun r => a r * a' r) (fun _ => True) = ∑ r ∈ J, a r * a' r := by simp [wt]
    linarith
  have key := out fun z => P z.1 ∧ P' z.2
  rw [pr, im] at key
  have e : wt J (fun r => a r * a' r) (fun r => P (φ r).1 ∧ P' (φ r).2) = wt J (fun r => a r * a' r) fun r => P r ∧ P' r := by
    unfold wt; refine sum_congr rfl fun r hr => ?_
    have e1 := hP _ (hT (g1 r hr)) r hr (g2 r hr); have e2 := hP' _ (hT' (g1' r hr)) r hr (g2' r hr)
    simp only [φ, e1, e2]
  rw [e] at key
  rw [abs_le]; constructor <;> linarith

omit [DecidableEq ι] in
lemma wt_close {w w' : ι → ℝ} {δ : ℝ} (h : ∑ r ∈ J, |w r - w' r| ≤ δ) (P : ι → Prop) : |wt J w P - wt J w' P| ≤ δ := by
  classical
  unfold wt; rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => ?_).trans h)
  split_ifs; exacts [le_rfl, by simp]

omit [DecidableEq ι] in
/-- **the values of `i` are nearly constant** when `k = i + j` and the three groups are nearly independent in pairs -/
theorem conc {L0 L1 L2 : Type} {F0 : ι → L0} {F1 : ι → L1} {F2 : ι → L2} {a b x : ι → ℝ} (ga : Grp J F0 a) (gb : Grp J F1 b) (gx : Grp J F2 x)
    (i01 : ∀ r ∈ J, ∀ r' ∈ J, F0 r = F0 r' → F1 r = F1 r' → r = r') (i02 : ∀ r ∈ J, ∀ r' ∈ J, F0 r = F0 r' → F2 r = F2 r' → r = r')
    (i12 : ∀ r ∈ J, ∀ r' ∈ J, F1 r = F1 r' → F2 r = F2 r' → r = r') {c δ : ℝ} (c0 : 0 < c) (c1 : c ≤ 1 / 4) (hδ : δ ≤ c ^ 2 / 8000)
    (t : 1 - δ ≤ ∑ r ∈ J, a r * b r) (d1 : ∑ r ∈ J, |a r * b r - a r * x r| ≤ δ) (d2 : ∑ r ∈ J, |a r * b r - b r * x r| ≤ δ)
    {i j k : ι → ℝ} (hi : ∀ r ∈ J, ∀ r' ∈ J, F0 r = F0 r' → i r = i r') (hj : ∀ r ∈ J, ∀ r' ∈ J, F1 r = F1 r' → j r = j r') (hk : ∀ r ∈ J, ∀ r' ∈ J, F2 r = F2 r' → k r = k r')
    (rel : ∀ r ∈ J, k r = i r + j r) : ∃ i0, wt J (fun r => a r * b r) (fun r => i r ≠ i0) ≤ 5 * c := by
  classical
  have δ0 : 0 ≤ δ := (sum_nonneg fun _ _ => abs_nonneg _).trans d1
  rcases J.eq_empty_or_nonempty with rfl | Jne
  · exact ⟨0, by simp [wt]; linarith⟩
  -- representatives
  have rep : ∀ {L : Type} (F : ι → L), ∃ T ⊆ J, Set.InjOn F T ∧ ∀ r ∈ J, ∃ t ∈ T, F t = F r := fun {L} F => by
    have s : Set.SurjOn F (J : Set ι) ((J.image F : Finset L) : Set L) := by rw [coe_image]; exact Set.surjOn_image F J
    obtain ⟨T, h1, h2, h3⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (J : Set ι) (J.image F) s
    exact ⟨T, by exact_mod_cast h1, h2, fun r hr => by have := mem_image_of_mem F hr; rw [← h3] at this; exact mem_image.mp this⟩
  obtain ⟨T0, s0, n0, r0⟩ := rep F0
  obtain ⟨T1, s1, n1, r1⟩ := rep F1
  obtain ⟨T2, s2, n2, r2⟩ := rep F2
  set w : ι → ℝ := fun r => a r * b r with hw
  have w0 : ∀ r ∈ J, 0 ≤ w r := fun r hr => mul_nonneg (ga.nn r hr) (gb.nn r hr)
  have tt : ∀ {L : Type} {F : ι → L} {a : ι → ℝ} {T : Finset ι}, Grp J F a → T ⊆ J → Set.InjOn F T → wt T a (fun _ => True) ≤ 1 := fun h h1 h2 => by simpa [wt] using h.le _ h1 h2
  have dw : ∀ (w' : ι → ℝ), ∑ r ∈ J, |w r - w' r| ≤ δ → 1 - 2 * δ ≤ ∑ r ∈ J, w' r := fun w' h => by
    have := wt_close h fun _ => True
    simp only [wt, if_true] at this
    have := (abs_le.mp this).2; linarith
  have p01 := fun {P P'} => ga.pair gb i01 s0 n0 r0 s1 n1 r1 t (P := P) (P' := P')
  have p02 := fun {P P'} (h : ∀ r ∈ J, ∀ r' ∈ J, F0 r = F0 r' → (P r ↔ P r')) (h' : ∀ r ∈ J, ∀ r' ∈ J, F2 r = F2 r' → (P' r ↔ P' r')) =>
    show |wt J w (fun r => P r ∧ P' r) - wt T0 a P * wt T2 x P'| ≤ 3 * δ from by
      have h1 := ga.pair gx i02 s0 n0 r0 s2 n2 r2 (dw _ d1) h h'
      have h2 := wt_close d1 fun r => P r ∧ P' r
      rw [abs_le] at *; constructor <;> linarith
  have p12 := fun {P P'} (h : ∀ r ∈ J, ∀ r' ∈ J, F1 r = F1 r' → (P r ↔ P r')) (h' : ∀ r ∈ J, ∀ r' ∈ J, F2 r = F2 r' → (P' r ↔ P' r')) =>
    show |wt J w (fun r => P r ∧ P' r) - wt T1 b P * wt T2 x P'| ≤ 3 * δ from by
      have h1 := gb.pair gx i12 s1 n1 r1 s2 n2 r2 (dw _ d2) h h'
      have h2 := wt_close d2 fun r => P r ∧ P' r
      rw [abs_le] at *; constructor <;> linarith
  -- one group
  have tr : ∀ {L : Type} (F : ι → L), ∀ r ∈ J, ∀ r' ∈ J, F r = F r' → ((fun _ : ι => True) r ↔ (fun _ : ι => True) r') := fun _ _ _ _ _ _ => Iff.rfl
  have z0 := wt_nn (J := T0) (w := a) (fun r hr => ga.nn r (s0 hr))
  have z1 := wt_nn (J := T1) (w := b) (fun r hr => gb.nn r (s1 hr))
  have z2 := wt_nn (J := T2) (w := x) (fun r hr => gx.nn r (s2 hr))
  have o0 := tt ga s0 n0; have o1 := tt gb s1 n1; have o2 := tt gx s2 n2
  have u01 := p01 (tr F0) (tr F1); have u02 := p02 (tr F0) (tr F2)
  simp only [and_self] at u01 u02
  have tot : 1 - δ ≤ wt J w fun _ => True := by simpa [wt] using t
  have g0 : 1 - 2 * δ ≤ wt T0 a fun _ => True := by have := (abs_le.mp u01).2; have := mul_le_of_le_one_right (z0 fun _ => True) o1; linarith
  have g1 : 1 - 2 * δ ≤ wt T1 b fun _ => True := by have := (abs_le.mp u01).2; have := mul_le_of_le_one_left (z1 fun _ => True) o0; linarith
  have g2 : 1 - 4 * δ ≤ wt T2 x fun _ => True := by have := (abs_le.mp u02).2; have := mul_le_of_le_one_left (z2 fun _ => True) o0; linarith
  have b0 : ∀ P, wt T0 a P ≤ 1 := fun P => (wt_mono (fun r hr => ga.nn r (s0 hr)) fun _ _ _ => trivial).trans o0
  have b1 : ∀ P, wt T1 b P ≤ 1 := fun P => (wt_mono (fun r hr => gb.nn r (s1 hr)) fun _ _ _ => trivial).trans o1
  have b2 : ∀ P, wt T2 x P ≤ 1 := fun P => (wt_mono (fun r hr => gx.nn r (s2 hr)) fun _ _ _ => trivial).trans o2
  have m0 : ∀ P : ι → Prop, (∀ r ∈ J, ∀ r' ∈ J, F0 r = F0 r' → (P r ↔ P r')) → |wt J w P - wt T0 a P| ≤ 8 * δ := fun P h => by
    have := p01 h (tr F1); simp only [and_true] at this
    rw [abs_le] at *; constructor <;> nlinarith [z0 P, b0 P]
  have m1 : ∀ P : ι → Prop, (∀ r ∈ J, ∀ r' ∈ J, F1 r = F1 r' → (P r ↔ P r')) → |wt J w P - wt T1 b P| ≤ 8 * δ := fun P h => by
    have := p01 (tr F0) h; simp only [true_and] at this
    rw [abs_le] at *; constructor <;> nlinarith [z1 P, b1 P]
  have m2 : ∀ P : ι → Prop, (∀ r ∈ J, ∀ r' ∈ J, F2 r = F2 r' → (P r ↔ P r')) → |wt J w P - wt T2 x P| ≤ 8 * δ := fun P h => by
    have := p02 (tr F0) h; simp only [true_and] at this
    rw [abs_le] at *; constructor <;> nlinarith [z2 P, b2 P]
  have hη : 8 * δ ≤ c ^ 2 / 1000 := by linarith
  have T' : |wt J w (fun _ => True) - 1| ≤ 8 * δ := by
    have := (abs_le.mp u01).2; have := mul_le_one₀ o0 (z1 _) o1
    rw [abs_le]; constructor <;> linarith
  -- the thresholds
  have li : ∀ t, ∀ r ∈ J, ∀ r' ∈ J, F0 r = F0 r' → (t < i r ↔ t < i r') := fun t r hr r' hr' e => by rw [hi r hr r' hr' e]
  have lj : ∀ t, ∀ r ∈ J, ∀ r' ∈ J, F1 r = F1 r' → (t < j r ↔ t < j r') := fun t r hr r' hr' e => by rw [hj r hr r' hr' e]
  have lk : ∀ t, ∀ r ∈ J, ∀ r' ∈ J, F2 r = F2 r' → (t < k r ↔ t < k r') := fun t r hr r' hr' e => by rw [hk r hr r' hr' e]
  have w3 : ∀ {y : ℝ}, |y| ≤ 3 * δ → |y| ≤ 8 * δ := fun h => h.trans (by linarith)
  have sw : ∀ P P' : ι → Prop, wt J w (fun r => P r ∧ P' r) = wt J w fun r => P' r ∧ P r := fun P P' => by simp only [and_comm]
  have k01 : ∀ t1 t2 : ℝ, ¬ ((c ≤ wt T0 a (fun r => t1 < i r) ∧ wt T0 a (fun r => t1 < i r) ≤ 1 - c) ∧ c ≤ wt T1 b (fun r => t2 < j r) ∧ wt T1 b (fun r => t2 < j r) ≤ 1 - c) := fun t1 t2 ⟨⟨h1, h2⟩, h3, h4⟩ =>
    mid (P := fun r => t1 < i r) (Q := fun r => t2 < j r) (R := fun r => t1 + t2 < k r) w0 T' (m0 _ (li t1)) (m1 _ (lj t2)) (m2 _ (lk _)) ((p01 (li t1) (lj t2)).trans (by linarith)) (w3 (p02 (li t1) (lk _))) (w3 (p12 (lj t2) (lk _)))
      (fun r hr a b => by rw [rel r hr]; linarith) (fun r hr a b => by rw [rel r hr]; linarith) c0 c1 hη h1 h2 h3 h4
  -- `j = k - i`
  have nti : ∀ t, ∀ r ∈ J, ∀ r' ∈ J, F0 r = F0 r' → (¬ t < i r ↔ ¬ t < i r') := fun t r hr r' hr' e => not_congr (li t r hr r' hr' e)
  have ntj : ∀ t, ∀ r ∈ J, ∀ r' ∈ J, F1 r = F1 r' → (¬ t < j r ↔ ¬ t < j r') := fun t r hr r' hr' e => not_congr (lj t r hr r' hr' e)
  have k02 : ∀ t1 t2 : ℝ, ¬ ((c ≤ wt T0 a (fun r => t1 < i r) ∧ wt T0 a (fun r => t1 < i r) ≤ 1 - 2 * c) ∧ c ≤ wt T2 x (fun r => t2 < k r) ∧ wt T2 x (fun r => t2 < k r) ≤ 1 - c) := fun t1 t2 ⟨⟨h1, h2⟩, h3, h4⟩ => by
    have e := wt_not (J := T0) (w := a) fun r => t1 < i r
    refine mid (P := fun r => ¬ t1 < i r) (Q := fun r => t2 < k r) (R := fun r => t2 - t1 < j r) w0 T' (m0 _ (nti t1)) (m2 _ (lk _)) (m1 _ (lj _)) (w3 (p02 (nti t1) (lk _))) ((p01 (nti t1) (lj _)).trans (by linarith))
      (by rw [sw, mul_comm]; exact w3 (p12 (lj _) (lk _))) (fun r hr a b => by have := rel r hr; push Not at a; linarith) (fun r hr a b => by have := rel r hr; push Not at a b; linarith) c0 c1 hη ?_ ?_ h3 h4
    · nlinarith
    · linarith
  have Tn : ∀ {L : Type} {F : ι → L} {T : Finset ι}, (∀ r ∈ J, ∃ t ∈ T, F t = F r) → T.Nonempty := fun h => by
    obtain ⟨r, hr⟩ := Jne; obtain ⟨t, ht, _⟩ := h r hr; exact ⟨t, ht⟩
  have ne : ∀ {L : Type} {F : ι → L} {f : ι → ℝ} (v : ℝ), (∀ r ∈ J, ∀ r' ∈ J, F r = F r' → f r = f r') → ∀ r ∈ J, ∀ r' ∈ J, F r = F r' → (f r ≠ v ↔ f r' ≠ v) := fun v h r hr r' hr' e => by rw [h r hr r' hr' e]
  have δc : 16 * δ ≤ c := by nlinarith
  by_cases H : ∀ t : ℝ, wt T0 a (fun r => t < i r) < 2 * c ∨ 1 - 2 * c < wt T0 a fun r => t < i r
  · obtain ⟨i0, h⟩ := conc1 (Tn r0) (fun r hr => ga.nn r (s0 hr)) o0 (by linarith : 0 < 2 * c) H
    refine ⟨i0, ?_⟩
    have := (abs_le.mp (m0 _ (ne i0 hi))).2; linarith
  · push Not at H
    obtain ⟨t1, h1, h2⟩ := H
    have q1 : ∀ t : ℝ, wt T1 b (fun r => t < j r) < c ∨ 1 - c < wt T1 b fun r => t < j r := fun t => by
      by_contra hc; push Not at hc
      exact k01 t1 t ⟨⟨by linarith, by linarith⟩, hc.1, hc.2⟩
    have q2 : ∀ t : ℝ, wt T2 x (fun r => t < k r) < c ∨ 1 - c < wt T2 x fun r => t < k r := fun t => by
      by_contra hc; push Not at hc
      exact k02 t1 t ⟨⟨by linarith, by linarith⟩, hc.1, hc.2⟩
    obtain ⟨j0, hj0⟩ := conc1 (Tn r1) (fun r hr => gb.nn r (s1 hr)) o1 c0 q1
    obtain ⟨k0, hk0⟩ := conc1 (Tn r2) (fun r hr => gx.nn r (s2 hr)) o2 c0 q2
    refine ⟨k0 - j0, ?_⟩
    have e1 := (abs_le.mp (m1 _ (ne j0 hj))).2
    have e2 := (abs_le.mp (m2 _ (ne k0 hk))).2
    have e3 := wt_or (J := J) w0 (fun r => j r ≠ j0) fun r => k r ≠ k0
    have e4 : wt J w (fun r => i r ≠ k0 - j0) ≤ wt J w fun r => j r ≠ j0 ∨ k r ≠ k0 := wt_mono w0 fun r hr h => by
      by_contra hc; push Not at hc; exact h (by have := rel r hr; linarith [hc.1, hc.2])
    linarith
end
end Shapes.Loeb
