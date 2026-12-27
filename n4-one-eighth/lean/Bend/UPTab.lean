import Grid.Rules

/-!
# P1128, part (3): the sign problem of the Z table with 12 of its 16 members
Points `0-3` = `a_0..a_3`, `4-7` = `b_0..b_3`, `8-19` = the twelve private hubs, `20`, `21` = the two vectors `e`, `e'`.
-/
open Finset
open TwoPolygons hiding sg
open Shapes.Grid
open Shapes.P707 (inc inc_spec sg sg_not Sgn sgn_or sgn_mul Lit Holds CHolds cholds_cons cholds_app srtS srtS_all litS isIn isIn_iff isIn_false)
set_option maxRecDepth 100000
namespace Shapes.UP

/-- the twelve members in the order of time: `01 10 11 03 12 13 20 21 30 22 23 32` -/
def ZL : List (List ℕ) := [[0,5,8],[1,4,9],[1,5,10],[0,7,11],[1,6,12],[1,7,13],[2,4,14],[2,5,15],[3,4,16],[2,6,17],[2,7,18],[3,6,19]]
def mm (i : ℕ) : List ℕ := ZL.getD i []

/-- value of the linear form `y` -/
noncomputable def ph5 (y v : Grid.V5) : ℝ := ∑ i, y i * v i

/-- the real picture -/
structure ZGeo (L : ℕ → Grid.V5) (y : ℕ → Grid.V5) (t : ℕ → ℝ) : Prop where
  chi : Chi (d5 L) 5 22
  zero : ∀ T < 12, ∀ c ∈ mm T, ph5 (y T) (L c) = 0
  pos : ∀ T < 12, ∀ c < 20, c ∉ mm T → 0 < ph5 (y T) (L c)
  one : ∀ T < 12, ph5 (y T) (L 20) = 1
  tim : ∀ T < 12, ph5 (y T) (L 21) = t T
  mono : ∀ i j, i < j → j < 12 → t i < t j
  dir : ∀ a x b, a < 4 → 8 ≤ x → x < 20 → 4 ≤ b → b < 8 → 0 < d5 L [a, x, b, 20, 21]

/-- sign of a form at the point `c`: 0 zero, 1 positive, 2 negative, 3 not known.
`k = 0`: form of member `i`; `k = 1`: form of `j` minus form of `i`; `k = 2`: a mean of the forms of `i` and `l` minus the form of `j` -/
def st (k i j l c : ℕ) : ℕ :=
  cond (Nat.beq k 0) (cond (Nat.beq c 20) 1 (cond (Nat.beq c 21) 3 (cond (isIn (mm i) c) 0 1)))
  (cond (Nat.beq k 1) (cond (Nat.beq c 20) 0 (cond (Nat.beq c 21) 1 (cond (isIn (mm i) c) (cond (isIn (mm j) c) 0 1) (cond (isIn (mm j) c) 2 3))))
  (cond (Nat.beq c 20 || Nat.beq c 21) 0 (cond (isIn (mm j) c) (cond (isIn (mm i) c && isIn (mm l) c) 0 1) (cond (isIn (mm i) c && isIn (mm l) c) 2 3))))

def stR (z : ℕ) (r : ℝ) : Prop := (z = 0 → r = 0) ∧ (z = 1 → 0 < r) ∧ (z = 2 → r < 0)

def stOk (k i j l : ℕ) : Bool := Nat.blt i 12 && (Nat.beq k 0 || (Nat.blt i j && (Nat.blt j 12 && (Nat.beq k 1 || (Nat.blt j l && Nat.blt l 12)))))

variable {L : ℕ → Grid.V5} {y : ℕ → Grid.V5} {t : ℕ → ℝ}

lemma ph5_comb (u v w : Grid.V5) (a b c : ℝ) (x : Grid.V5) :
    ph5 (fun i => a * u i + b * v i + c * w i) x = a * ph5 u x + b * ph5 v x + c * ph5 w x := by
  simp only [ph5, Fin.sum_univ_five]; ring

lemma ZGeo.nn (H : ZGeo L y t) {T c : ℕ} (hT : T < 12) (hc : c < 20) : 0 ≤ ph5 (y T) (L c) := by
  by_cases h : c ∈ mm T
  · exact (H.zero T hT c h).ge
  · exact (H.pos T hT c hc h).le

lemma beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

lemma ZGeo.form0 (H : ZGeo L y t) {i : ℕ} (j l : ℕ) (hi : i < 12) :
    ∃ Y : Grid.V5, ∀ c < 22, stR (st 0 i j l c) (ph5 Y (L c)) := by
  refine ⟨y i, fun c hc => ?_⟩
  by_cases c0 : c = 20
  · subst c0; have := H.one i hi; simp [st, stR, this]
  by_cases c1 : c = 21
  · subst c1; simp [st, stR]
  have hc : c < 20 := by omega
  simp only [st, beq_ne c0, beq_ne c1, Nat.beq_refl, cond_true, cond_false]
  cases e : isIn (mm i) c with
  | true => have := H.zero i hi c (isIn_iff.mp e); simp [stR, this]
  | false => have := H.pos i hi c hc (isIn_false.mp e); simp [stR, this]

lemma ZGeo.form1 (H : ZGeo L y t) {i j : ℕ} (l : ℕ) (hi : i < 12) (hij : i < j) (hj : j < 12) :
    ∃ Y : Grid.V5, ∀ c < 22, stR (st 1 i j l c) (ph5 Y (L c)) := by
  refine ⟨fun r => (-1) * y i r + 1 * y j r + 0 * y j r, fun c hc => ?_⟩
  rw [ph5_comb]
  by_cases c0 : c = 20
  · subst c0; have := H.one i hi; have := H.one j hj; simp [st, stR, *]
  by_cases c1 : c = 21
  · subst c1; have := H.tim i hi; have := H.tim j hj; have := H.mono i j hij hj; simp [st, stR, *]
  have hc : c < 20 := by omega
  simp only [st, beq_ne c0, beq_ne c1, Nat.beq_refl, cond_true, cond_false, beq_ne (show (1:ℕ) ≠ 0 by omega)]
  cases e : isIn (mm i) c with
  | true =>
    have h1 := H.zero i hi c (isIn_iff.mp e)
    cases e' : isIn (mm j) c with
    | true => have h2 := H.zero j hj c (isIn_iff.mp e'); simp [stR, h1, h2]
    | false => have h2 := H.pos j hj c hc (isIn_false.mp e'); simp [stR, h1, h2]
  | false =>
    have h1 := H.pos i hi c hc (isIn_false.mp e)
    cases e' : isIn (mm j) c with
    | true => have h2 := H.zero j hj c (isIn_iff.mp e'); simp [stR, h1, h2]
    | false => simp [stR]

lemma ZGeo.form2 (H : ZGeo L y t) {k i j l : ℕ} (k0 : k ≠ 0) (k1 : k ≠ 1) (hi : i < 12) (hij : i < j) (hj : j < 12) (hjl : j < l) (hl : l < 12) :
    ∃ Y : Grid.V5, ∀ c < 22, stR (st k i j l c) (ph5 Y (L c)) := by
  have a1 := H.mono i j hij hj
  have a2 := H.mono j l hjl hl
  refine ⟨fun r => (t l - t j) * y i r + (t j - t i) * y l r + (-(t l - t i)) * y j r, fun c hc => ?_⟩
  rw [ph5_comb]
  by_cases c0 : c = 20
  · subst c0
    rw [H.one i hi, H.one j hj, H.one l hl]
    simp only [st, beq_ne k0, beq_ne k1, cond_false, Nat.beq_refl, Bool.true_or, cond_true]
    exact ⟨fun _ => by ring, by simp, by simp⟩
  by_cases c1 : c = 21
  · subst c1
    rw [H.tim i hi, H.tim j hj, H.tim l hl]
    simp only [st, beq_ne k0, beq_ne k1, cond_false, Nat.beq_refl, Bool.or_true, cond_true]
    exact ⟨fun _ => by ring, by simp, by simp⟩
  have hc : c < 20 := by omega
  simp only [st, beq_ne c0, beq_ne c1, beq_ne k0, beq_ne k1, cond_false, Bool.or_false]
  have n1 := H.nn hi hc
  have n2 := H.nn hl hc
  have p1 : 0 < t l - t j := by linarith
  have p2 : 0 < t j - t i := by linarith
  have p3 : 0 < t l - t i := by linarith
  cases e : isIn (mm j) c with
  | true =>
    rw [H.zero j hj c (isIn_iff.mp e)]
    cases e1 : isIn (mm i) c with
    | true =>
      rw [H.zero i hi c (isIn_iff.mp e1)]
      cases e2 : isIn (mm l) c with
      | true => rw [H.zero l hl c (isIn_iff.mp e2)]; simp [stR]
      | false => have := mul_pos p2 (H.pos l hl c hc (isIn_false.mp e2)); simp [stR]; linarith
    | false =>
      have := mul_pos p1 (H.pos i hi c hc (isIn_false.mp e1))
      have := mul_nonneg p2.le n2
      simp [stR]; linarith
  | false =>
    cases e1 : (isIn (mm i) c && isIn (mm l) c) with
    | true =>
      rw [Bool.and_eq_true] at e1
      rw [H.zero i hi c (isIn_iff.mp e1.1), H.zero l hl c (isIn_iff.mp e1.2)]
      have := mul_pos p3 (H.pos j hj c hc (isIn_false.mp e)); simp [stR]; linarith
    | false => simp [stR]

lemma ZGeo.form (H : ZGeo L y t) {k i j l : ℕ} (h : stOk k i j l = true) :
    ∃ Y : Grid.V5, ∀ c < 22, stR (st k i j l c) (ph5 Y (L c)) := by
  simp only [stOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨hi, h⟩ := h
  by_cases k0 : k = 0
  · subst k0; exact H.form0 j l hi
  rw [beq_ne k0] at h
  obtain ⟨hij, hj, h⟩ := h.resolve_left (by simp)
  by_cases k1 : k = 1
  · subst k1; exact H.form1 l hi hij hj
  rw [beq_ne k1] at h
  obtain ⟨hjl, hl⟩ := h.resolve_left (by simp)
  exact H.form2 k0 k1 hi hij hj hjl hl

/-- one literal of a form clause -/
def fl (z : ℕ) (l : List ℕ) (s g : Bool) : List Lit := cond (Nat.beq z 0) [] [litS l ((s == Nat.beq z 1) == g)]

inductive ZTag where
  | d : ℕ → ℕ → ℕ → ZTag
  | f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ZTag
  | g : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → ZTag

def zgen : ZTag → List Lit
  | .d a x b => [litS [a, x, b, 20, 21] true]
  | .f k i j l u v w x y z g => fl (st k i j l u) [v, w, x, y, z] true g ++ (fl (st k i j l v) [u, w, x, y, z] false g ++ (fl (st k i j l w) [u, v, x, y, z] true g ++
      (fl (st k i j l x) [u, v, w, y, z] false g ++ (fl (st k i j l y) [u, v, w, x, z] true g ++ fl (st k i j l z) [u, v, w, x, y] false g))))
  | .g A a b c d g x y z => gpC A a b c d g x y z

/-- the status is known -/
def kn (z : ℕ) : Bool := Nat.blt z 3
def nz (z : ℕ) : Bool := Nat.blt 0 z

def zok : ZTag → Bool
  | .d a x b => Nat.blt a 4 && (Nat.ble 8 x && (Nat.blt x 20 && (Nat.ble 4 b && Nat.blt b 8)))
  | .f k i j l u v w x y z _ => stOk k i j l && (inc 22 [u, v, w, x, y, z] && ((kn (st k i j l u) && (kn (st k i j l v) && (kn (st k i j l w) && (kn (st k i j l x) &&
      (kn (st k i j l y) && kn (st k i j l z)))))) && (nz (st k i j l u) || (nz (st k i j l v) || (nz (st k i j l w) || (nz (st k i j l x) ||
      (nz (st k i j l y) || nz (st k i j l z))))))))
  | .g A a b c d _ _ _ _ => gpOk 5 22 A a b c d

lemma sg_sq (z : Bool) : sg z * sg z = 1 := by cases z <;> simp [sg]

/-- a literal that does not hold gives the sign of the term -/
lemma fl_neg (H : Chi (d5 L) 5 22) {z : ℕ} {l : List ℕ} (hl : inc 22 l = true) (h5 : l.length = 5) {s g : Bool} {r : ℝ} (hz : stR z r)
    (kz : kn z = true) (hn : ∀ x ∈ fl z l s g, ¬ Holds (As (d5 L)) x) :
    sg g * (sg s * (r * d5 L l)) ≤ 0 ∧ (nz z = true → sg g * (sg s * (r * d5 L l)) < 0) := by
  have z3 : z < 3 := Nat.blt_eq.mp kz
  have ok : okL 5 22 l = true := by
    have := inc_spec hl
    simp only [okL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq]
    exact ⟨this.1.imp fun h => ne_of_lt h, by rw [h5]; rfl, this.2⟩
  obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  · rw [hz.1 rfl]; simp [nz]
  · have r0 := hz.2.1 rfl
    have := H.neg (b := !((s == true) == g)) ok (by rw [Bool.not_not]; exact hn _ (List.mem_singleton_self _))
    have : sg g * (sg s * (r * d5 L l)) < 0 := by
      unfold Sgn at this
      have := mul_pos r0 this
      cases s <;> cases g <;> simp [sg] at this ⊢ <;> linarith
    exact ⟨this.le, fun _ => this⟩
  · have r0 := hz.2.2 rfl
    have := H.neg (b := !((s == false) == g)) ok (by rw [Bool.not_not]; exact hn _ (List.mem_singleton_self _))
    have : sg g * (sg s * (r * d5 L l)) < 0 := by
      unfold Sgn at this
      have := mul_pos (neg_pos.mpr r0) this
      cases s <;> cases g <;> simp [sg] at this ⊢ <;> linarith
    exact ⟨this.le, fun _ => this⟩

lemma cramY (Y u v w x y z : Grid.V5) :
    ph5 Y u * E5 v w x y z - ph5 Y v * E5 u w x y z + ph5 Y w * E5 u v x y z - ph5 Y x * E5 u v w y z + ph5 Y y * E5 u v w x z
      - ph5 Y z * E5 u v w x y = 0 := by
  have c0 := cram u v w x y z 0
  have c1 := cram u v w x y z 1
  have c2 := cram u v w x y z 2
  have c3 := cram u v w x y z 3
  have c4 := cram u v w x y z 4
  simp only [ph5, Fin.sum_univ_five]
  linear_combination Y 0 * c0 + Y 1 * c1 + Y 2 * c2 + Y 3 * c3 + Y 4 * c4

theorem ZGeo.sound (H : ZGeo L y t) (T : ZTag) (hT : zok T = true) : CHolds (As (d5 L)) (zgen T) := by
  cases T with
  | d a x b =>
    simp only [zok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hT
    obtain ⟨h1, h2, h3, h4, h5⟩ := hT
    refine ⟨_, List.mem_singleton_self _, (H.chi.lit ?_ true).mpr (by simpa [Sgn, sg] using H.dir a x b h1 h2 h3 h4 h5)⟩
    simp only [okL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq]
    refine ⟨?_, rfl, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
  | g A a b c d g x y z => exact H.chi.gpS hT g x y z
  | f k i j l u v w x y z g =>
    simp only [zok, Bool.and_eq_true] at hT
    obtain ⟨h1, h2, ⟨k1, k2, k3, k4, k5, k6⟩, hn⟩ := hT
    obtain ⟨Y, hY⟩ := H.form h1
    simp only [inc, Bool.and_eq_true, Nat.blt_eq] at h2
    by_contra hc
    have hc : ∀ q ∈ zgen (.f k i j l u v w x y z g), ¬ Holds (As (d5 L)) q := fun q hq e => hc ⟨q, hq, e⟩
    have hc1 := fun q hq => hc q (List.mem_append_left _ hq)
    have hc := fun q hq => hc q (List.mem_append_right _ hq)
    have hc2 := fun q hq => hc q (List.mem_append_left _ hq)
    have hc := fun q hq => hc q (List.mem_append_right _ hq)
    have hc3 := fun q hq => hc q (List.mem_append_left _ hq)
    have hc := fun q hq => hc q (List.mem_append_right _ hq)
    have hc4 := fun q hq => hc q (List.mem_append_left _ hq)
    have hc := fun q hq => hc q (List.mem_append_right _ hq)
    have hc5 := fun q hq => hc q (List.mem_append_left _ hq)
    have hc6 := fun q hq => hc q (List.mem_append_right _ hq)
    have q1 := fl_neg H.chi (l := [v, w, x, y, z]) (by simp only [inc, Bool.and_eq_true, Nat.blt_eq]; omega) rfl (hY u (by omega)) k1 hc1
    have q2 := fl_neg H.chi (l := [u, w, x, y, z]) (by simp only [inc, Bool.and_eq_true, Nat.blt_eq]; omega) rfl (hY v (by omega)) k2 hc2
    have q3 := fl_neg H.chi (l := [u, v, x, y, z]) (by simp only [inc, Bool.and_eq_true, Nat.blt_eq]; omega) rfl (hY w (by omega)) k3 hc3
    have q4 := fl_neg H.chi (l := [u, v, w, y, z]) (by simp only [inc, Bool.and_eq_true, Nat.blt_eq]; omega) rfl (hY x (by omega)) k4 hc4
    have q5 := fl_neg H.chi (l := [u, v, w, x, z]) (by simp only [inc, Bool.and_eq_true, Nat.blt_eq]; omega) rfl (hY y (by omega)) k5 hc5
    have q6 := fl_neg H.chi (l := [u, v, w, x, y]) (by simp only [inc, Bool.and_eq_true, Nat.blt_eq]; omega) rfl (hY z (by omega)) k6 hc6
    have c := cramY Y (L u) (L v) (L w) (L x) (L y) (L z)
    have c' : sg g * (sg true * (ph5 Y (L u) * d5 L [v, w, x, y, z])) + sg g * (sg false * (ph5 Y (L v) * d5 L [u, w, x, y, z])) +
      sg g * (sg true * (ph5 Y (L w) * d5 L [u, v, x, y, z])) + sg g * (sg false * (ph5 Y (L x) * d5 L [u, v, w, y, z])) +
      sg g * (sg true * (ph5 Y (L y) * d5 L [u, v, w, x, z])) + sg g * (sg false * (ph5 Y (L z) * d5 L [u, v, w, x, y])) = 0 := by
      simp only [d5, show sg true = 1 by simp [sg], show sg false = -1 by simp [sg]]
      linear_combination sg g * c
    simp only [Bool.or_eq_true] at hn
    rcases hn with h | h | h | h | h | h
    · have := q1.2 h; linarith [q2.1, q3.1, q4.1, q5.1, q6.1]
    · have := q2.2 h; linarith [q1.1, q3.1, q4.1, q5.1, q6.1]
    · have := q3.2 h; linarith [q1.1, q2.1, q4.1, q5.1, q6.1]
    · have := q4.2 h; linarith [q1.1, q2.1, q3.1, q5.1, q6.1]
    · have := q5.2 h; linarith [q1.1, q2.1, q3.1, q4.1, q6.1]
    · have := q6.2 h; linarith [q1.1, q2.1, q3.1, q4.1, q5.1]

theorem ZGeo.false (H : ZGeo L y t) {k : Cert ZTag} (h : k.ok (.d 0 8 4) zgen zok = true) : False := Cert.sound h H.sound
end Shapes.UP
