import BelowSixth.RepD

/-!
# P707, section 6: numbers of events, and trees behind all glued faces (combinatorics only)
-/
set_option maxRecDepth 4000
namespace Shapes.P707
open Auto

lemma tb_lor {a b i : ℕ} : (Nat.lor a b).testBit i = true ↔ a.testBit i = true ∨ b.testBit i = true := by
  show (a ||| b).testBit i = true ↔ _; rw [Nat.testBit_or, Bool.or_eq_true]
lemma tb_pow {e i : ℕ} : (Nat.pow 2 e).testBit i = true ↔ e = i := by
  show (2 ^ e).testBit i = true ↔ _; rw [Nat.testBit_two_pow]; simp
lemma tb_shift {a k i : ℕ} : (Nat.shiftLeft a k).testBit i = true ↔ k ≤ i ∧ a.testBit (i - k) = true := by
  show (a <<< k).testBit i = true ↔ _; rw [Nat.testBit_shiftLeft, Bool.and_eq_true]; simp

lemma mkE_bit {l : List ℕ} {i : ℕ} : (mkE l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mkE]
  | cons e l ih =>
    show (Nat.lor (Nat.pow 2 e) (mkE l)).testBit i = true ↔ _
    rw [tb_lor, tb_pow, ih, List.mem_cons, eq_comm]

lemma mkN_bit {v : Vw} {l : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ l) : (mkN v l).testBit (W * gps v x.1 + x.2) = true := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    show (Nat.lor (Nat.shiftLeft (Nat.pow 2 y.2) (Nat.mul Auto.W (gps v y.1))) (mkN v l)).testBit _ = true
    rw [tb_lor]
    rcases List.mem_cons.mp h with rfl | h
    · left; rw [tb_shift]; show W * gps v x.1 ≤ _ ∧ _
      refine ⟨by omega, ?_⟩
      rw [tb_pow]; show x.2 = W * gps v x.1 + x.2 - W * gps v x.1; omega
    · exact Or.inr (ih h)

/-- where the events of a tetrahedron come from -/
lemma evs_bit {own S i : ℕ} {cond : List (ℕ × ℕ)} (h : (evs own cond S).testBit i = true) :
    own.testBit i = true ∨ ∃ c ∈ cond, sub c.2 S = true ∧ c.1.testBit i = true := by
  induction cond with
  | nil => exact Or.inl h
  | cons c r ih =>
    change (Bool.rec (evs own r S) (Nat.lor c.1 (evs own r S)) (sub c.2 S) : ℕ).testBit i = true at h
    cases hc : sub c.2 S with
    | false => rw [hc] at h; exact (ih h).imp id fun ⟨x, h1, h2⟩ => ⟨x, List.mem_cons_of_mem _ h1, h2⟩
    | true =>
      rw [hc] at h
      rcases tb_lor.mp h with h | h
      · exact Or.inr ⟨c, List.mem_cons_self .., hc, h⟩
      · exact (ih h).imp id fun ⟨x, h1, h2⟩ => ⟨x, List.mem_cons_of_mem _ h1, h2⟩

lemma eqP_iff {l m : List (ℕ × ℕ)} (h : eqP l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons _ _ => cases h
  | cons a l ih => cases m with
    | nil => cases h
    | cons b m =>
      simp only [eqP, Bool.and_eq_true] at h
      rw [ih h.2, Prod.ext (Nat.eq_of_beq_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2)]

/-- events behind the glued faces `gl`, in blocks -/
def Sx (s : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | m, f :: r => Nat.lor (Nat.shiftLeft (s f) (W * m)) (Sx s (m + 1) r)

lemma Sx_low {s : ℕ → ℕ} {gl : List ℕ} {m i : ℕ} (h : (Sx s m gl).testBit i = true) : W * m ≤ i := by
  induction gl generalizing m with
  | nil => simp [Sx] at h
  | cons f r ih =>
    rcases tb_lor.mp h with h | h
    · exact (tb_shift.mp h).1
    · have := ih h; rw [Nat.mul_add] at this; omega

lemma Sx_bit {s : ℕ → ℕ} {gl : List ℕ} (hs : ∀ f ∈ gl, ∀ e, (s f).testBit e = true → e < W) {m i e f : ℕ} (he : e < W) (hi : gl[i]? = some f)
    (h : (Sx s m gl).testBit (W * (m + i) + e) = true) : (s f).testBit e = true := by
  induction gl generalizing m i with
  | nil => simp at hi
  | cons g r ih =>
    rcases tb_lor.mp h with h | h
    · obtain ⟨_, h2⟩ := tb_shift.mp h
      have e2 : W * (m + i) + e - W * m = W * i + e := by rw [Nat.mul_add]; omega
      rw [e2] at h2
      have := hs g (List.mem_cons_self ..) _ h2
      cases i with
      | zero => simp at hi; subst hi; simpa using h2
      | succ i => rw [Nat.mul_add] at this; omega
    · cases i with
      | zero => have := Sx_low h; rw [Nat.mul_add, Nat.add_zero] at this; omega
      | succ i =>
        refine ih (fun f hf => hs f (List.mem_cons_of_mem _ hf)) (m := m + 1) (i := i) (by simpa using hi) ?_
        rwa [show m + 1 + i = m + (i + 1) by omega]

/-- trees behind all glued faces -/
lemma fill_list {P : Form → Prop} {cb s : ℕ → ℕ} {c : ℕ → ℤ} {gl : List ℕ} (h : ∀ f ∈ gl, Der P (cb f) (s f) (c f)) {l : List (ℕ × ℕ)}
    (hl : l.map Prod.fst = gl.map cb) (m : ℕ) : Fill P (List.zipWith (fun k x => (k, x.1)) (List.range' m gl.length) l) (Sx s m gl) ((gl.map c).sum) := by
  induction gl generalizing l m with
  | nil =>
    have : l = [] := by simpa using hl
    subst this; exact Fill.nil
  | cons f r ih =>
    cases l with
    | nil => simp at hl
    | cons x l =>
      simp only [List.map_cons, List.cons.injEq] at hl
      have := Fill.cons m x.1 _ (s f) _ (c f) _ (hl.1 ▸ h f (List.mem_cons_self ..)) (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) hl.2 (m + 1))
      simpa [List.range'_succ, Sx] using this

/-- the glued faces of a view -/
def glu (v : Vw) : List ℕ := [0, 1, 2, 3].filter fun i => Nat.ble 3 (v.f i)

lemma glu_mem {v : Vw} {f : ℕ} : f ∈ glu v ↔ f < 4 ∧ 3 ≤ v.f f := by
  unfold glu; rw [List.mem_filter, Nat.ble_eq]
  refine and_congr_left fun _ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
lemma glu_nodup (v : Vw) : (glu v).Nodup := List.Nodup.filter _ (by decide)

lemma glu_pos {v : Vw} : gps v 4 = (glu v).length ∧ ∀ f < 4, 3 ≤ v.f f → (glu v)[gps v f]? = some f := by
  unfold gps glu
  simp only [← Nat.ble_eq]
  generalize e0 : Nat.ble 3 (v.f 0) = b0
  generalize e1 : Nat.ble 3 (v.f 1) = b1
  generalize e2 : Nat.ble 3 (v.f 2) = b2
  generalize e3 : Nat.ble 3 (v.f 3) = b3
  constructor
  · simp only [List.filter, e0, e1, e2, e3, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldr]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · intro f hf h
    interval_cases f
    · rw [e0] at h; subst h; simp [List.filter, e0]
    · rw [e1] at h; subst h
      simp only [List.filter, e0, e1, e2, e3, show List.range 1 = [0] from rfl, List.foldr]
      cases b0 <;> cases b2 <;> cases b3 <;> rfl
    · rw [e2] at h; subst h
      simp only [List.filter, e0, e1, e2, e3, show List.range 2 = [0, 1] from rfl, List.foldr]
      cases b0 <;> cases b1 <;> cases b3 <;> rfl
    · rw [e3] at h; subst h
      simp only [List.filter, e0, e1, e2, e3, show List.range 3 = [0, 1, 2] from rfl, List.foldr]
      cases b0 <;> cases b1 <;> cases b2 <;> rfl

/-- a needed event behind a face is there -/
lemma need_ok {v : Vw} {s : ℕ → ℕ} (hs : ∀ f ∈ glu v, ∀ e, (s f).testBit e = true → e < W) {l : List (ℕ × ℕ)} (h1 : ndOk W v l = true)
    (h2 : sub (mkN v l) (Sx s 0 (glu v)) = true) : ∀ x ∈ l, x.1 < 4 ∧ 3 ≤ v.f x.1 ∧ (s x.1).testBit x.2 = true := by
  intro x hx
  have := List.all_eq_true.mp h1 x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  obtain ⟨⟨a1, a2⟩, a3⟩ := this
  refine ⟨a2, a1, Sx_bit hs (m := 0) a3 (glu_pos.2 _ a2 a1) ?_⟩
  rw [Nat.zero_add]; exact sub_iff.mp h2 _ (mkN_bit hx)

end Shapes.P707
