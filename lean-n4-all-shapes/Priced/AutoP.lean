import BelowSixth.Auto

/-!
# P881, (H), the finite check: program over all trees (copy of `BelowSixth/Auto.lean` with three changes)
1. no open ends; 2. every state `b` has its own cutoff `nth 0 Z b`, the cost of an entry without events (needed for the
tetrahedra that carry no event: unclean triangle or damage); 3. `node_sound`, `root_sound` speak about one tetrahedron
over claims, so that the induction over the real tree can use them directly.
All costs are natural numbers: a cost `c` behind a glued triangle is written as `c + K` with a fixed shift `K`.
-/
namespace AutoP
open Auto (sub sub_iff sub_refl sub_zero sub_trans sub_lor sub_shift)

/-- one tetrahedron with its labels: entry state, weight `wp - wm`, events that hold at once, events that hold if others
hold behind the glued triangles, forbidden combinations (a listed pattern would be complete), glued triangles
(position, entry state of what hangs there) -/
structure Form where
  b : ℕ
  wp : ℕ
  wm : ℕ
  own : ℕ
  cond : List (ℕ × ℕ)
  forb : List ℕ
  faces : List (ℕ × ℕ)

/-- events that hold for the tree with top `own, cond` when `S` holds behind the glued triangles -/
def evs (own : ℕ) (cond : List (ℕ × ℕ)) (S : ℕ) : ℕ :=
  cond.foldr (fun c a => Bool.rec a (Nat.lor c.1 a) (sub c.2 S)) own

lemma evs_mono (own : ℕ) (cond : List (ℕ × ℕ)) {S S' : ℕ} (h : sub S S' = true) :
    sub (evs own cond S) (evs own cond S') = true := by
  induction cond with
  | nil => exact sub_refl _
  | cons c r ih =>
    show sub (Bool.rec (evs own r S) (Nat.lor c.1 (evs own r S)) (sub c.2 S))
      (Bool.rec (evs own r S') (Nat.lor c.1 (evs own r S')) (sub c.2 S')) = true
    cases h1 : sub c.2 S with
    | true => rw [sub_trans h1 h]; exact sub_lor (sub_refl _) ih
    | false =>
      cases sub c.2 S' with
      | false => exact ih
      | true =>
        refine sub_iff.mpr fun i hi => ?_
        show (c.1 ||| evs own r S').testBit i = true
        rw [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (sub_iff.mp ih i hi)

/-- width of one block of events -/
abbrev W : ℕ := 640

/-! ## The checks -/

abbrev Row := List (ℕ × ℕ)

/-- some entry of the row has fewer events and is not dearer -/
def dom (A : Row) (s c wm : ℕ) : Bool := A.any fun x => Bool.rec false (sub x.1 s) (Nat.ble (Nat.add x.2 wm) c)

/-- every entry of the state row is undercut by an entry of the short row `red`; `lb` is a lower bound of its costs -/
def cover (A red : Row) (lb : ℕ) : Bool :=
  (A.all fun x => dom red x.1 x.2 0) && red.all fun x => Nat.ble lb x.2

/-- a glued face in a check: position, short row, lower bound -/
abbrev Slot := ℕ × Row × ℕ

/-- all choices for the glued faces pass; a choice whose cost reaches `target` anyway is not looked at -/
def go (target : ℕ) (leaf : ℕ → ℕ → Bool) : List Slot → ℕ → ℕ → Bool
  | [], S, c => Nat.ble target c || leaf S c
  | f :: r, S, c => Nat.ble target ((f :: r).foldr (fun g a => Nat.add g.2.2 a) c) ||
      f.2.1.all fun x => go target leaf r (Nat.lor (Nat.shiftLeft x.1 (Nat.mul W f.1)) S) (Nat.add c x.2)

/-- A slot is right for the state `b` -/
def SlotOk (T : ℕ → Row) (f : Slot) (b : ℕ) : Prop := cover (T b) f.2.1 f.2.2 = true

lemma dom_iff {A : Row} {s c wm : ℕ} : dom A s c wm = true ↔ ∃ x ∈ A, sub x.1 s = true ∧ x.2 + wm ≤ c := by
  unfold dom
  rw [List.any_eq_true]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  cases h : Nat.ble (Nat.add x.2 wm) c with
  | false =>
    have : ¬ x.2 + wm ≤ c := fun k => by rw [show Nat.ble (Nat.add x.2 wm) c = true from Nat.ble_eq.mpr k] at h; cases h
    simp [this]
  | true => simp [show x.2 + wm ≤ c from Nat.ble_eq.mp h]

variable {T : ℕ → Row}

/-- what the table claims about the state `b` -/
def Claim (T : ℕ → Row) (b s : ℕ) (c : ℤ) : Prop := ∃ x ∈ T b, sub x.1 s = true ∧ (x.2 : ℤ) ≤ c

/-- the claims for all glued faces of one tetrahedron -/
inductive FClaim (T : ℕ → Row) : List (ℕ × ℕ) → ℕ → ℤ → Prop
  | nil : FClaim T [] 0 0
  | cons (k b : ℕ) (r : List (ℕ × ℕ)) (s S : ℕ) (c C : ℤ) : Claim T b s c → FClaim T r S C →
      FClaim T ((k, b) :: r) (Nat.lor (Nat.shiftLeft s (W * k)) S) (c + C)

lemma slot_use {f : Slot} {b s : ℕ} {c : ℤ} (h : SlotOk T f b) (k : Claim T b s c) :
    ∃ x ∈ f.2.1, sub x.1 s = true ∧ (x.2 : ℤ) ≤ c ∧ f.2.2 ≤ x.2 := by
  obtain ⟨x, hx, h1, h2⟩ := k
  unfold SlotOk cover at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨y, hy, g1, g2⟩ := dom_iff.mp (h.1 x hx)
  exact ⟨y, hy, sub_trans g1 h1, by push_cast at *; omega, Nat.ble_eq.mp (h.2 y hy)⟩

/-- slots and faces fit together -/
def Fit (T : ℕ → Row) : List Slot → List (ℕ × ℕ) → Prop
  | [], [] => True
  | f :: r, g :: q => f.1 = g.1 ∧ SlotOk T f g.2 ∧ Fit T r q
  | _, _ => False

lemma lb_le {fs : List Slot} {gs : List (ℕ × ℕ)} (hf : Fit T fs gs) {S : ℕ} {C : ℤ} (hc : FClaim T gs S C) (c : ℕ) :
    ((fs.foldr (fun g a => Nat.add g.2.2 a) c : ℕ) : ℤ) ≤ c + C := by
  induction hc generalizing fs with
  | nil => cases fs with
    | nil => simp
    | cons a b => exact hf.elim
  | cons k b r s S c' C h _ ih => cases fs with
    | nil => exact hf.elim
    | cons f fr =>
      obtain ⟨x, _, _, h2, h3⟩ := slot_use hf.2.1 h
      have := ih hf.2.2
      show ((f.2.2 + fr.foldr (fun g a => Nat.add g.2.2 a) c : ℕ) : ℤ) ≤ _
      push_cast; omega

theorem go_sound {target : ℕ} {leaf : ℕ → ℕ → Bool} {fs : List Slot} {gs : List (ℕ × ℕ)} (hf : Fit T fs gs)
    {S : ℕ} {C : ℤ} (hc : FClaim T gs S C) {S0 c0 : ℕ} (hg : go target leaf fs S0 c0 = true) :
    (target : ℤ) ≤ c0 + C ∨ ∃ S' c', leaf S' c' = true ∧ sub S' (Nat.lor S0 S) = true ∧ (c' : ℤ) ≤ c0 + C := by
  induction hc generalizing fs S0 c0 with
  | nil => cases fs with
    | cons a b => exact hf.elim
    | nil =>
      unfold go at hg
      rw [Bool.or_eq_true] at hg
      rcases hg with h | h
      · left; have := Nat.ble_eq.mp h; push_cast; omega
      · exact Or.inr ⟨S0, c0, h, sub_iff.mpr fun i hi => by
          show (S0 ||| 0).testBit i = true
          rw [Nat.or_zero]; exact hi, by simp⟩
  | cons k b r s S c' C h hr ih => cases fs with
    | nil => exact hf.elim
    | cons f fr =>
      have hall := FClaim.cons k b r s S c' C h hr
      unfold go at hg
      rw [Bool.or_eq_true] at hg
      rcases hg with h1 | h1
      · left; have := Nat.ble_eq.mp h1; have := lb_le hf hall c0; push_cast at *; omega
      · obtain ⟨x, hx, h2, h3, _⟩ := slot_use hf.2.1 h
        have := ih hf.2.2 (List.all_eq_true.mp h1 x hx)
        rcases this with h4 | ⟨S', d, h4, h5, h6⟩
        · left; have e : Nat.add c0 x.2 = c0 + x.2 := rfl
          rw [e] at h4; push_cast at h4; omega
        · refine Or.inr ⟨S', d, h4, sub_trans h5 ?_, ?_⟩
          · refine sub_iff.mpr fun i hi => ?_
            have hi : ((x.1 <<< (W * f.1) ||| S0) ||| S).testBit i = true := hi
            show (S0 ||| (s <<< (W * k) ||| S)).testBit i = true
            have e : (x.1 <<< (W * f.1)).testBit i = true → (s <<< (W * k)).testBit i = true := by
              rw [hf.1]; exact sub_iff.mp (sub_shift _ h2) i
            simp only [Nat.testBit_or, Bool.or_eq_true] at hi ⊢
            tauto
          · have e : Nat.add c0 x.2 = c0 + x.2 := rfl
            rw [e] at h6; push_cast at h6; omega

/-- leaf check of a tetrahedron with entry: forbidden, or the new state is dominated by a listed one -/
def leafP (forb : List ℕ) (own : ℕ) (cond : List (ℕ × ℕ)) (wm : ℕ) (A : Row) (S c : ℕ) : Bool :=
  (forb.any fun n => sub n S) || dom A (evs own cond S) c wm

/-- leaf check of a complete tree (the cost is too low): forbidden -/
def leafR (forb : List ℕ) (S _c : ℕ) : Bool := forb.any fun n => sub n S

/-- the table is right for a form with entry -/
def OkP (T : ℕ → Row) (f : Form) : Prop := ∃ (fs : List Slot) (N : ℕ), Fit T fs f.faces ∧ dom (T f.b) 0 N f.wm = true ∧
  go N (leafP f.forb f.own f.cond f.wm (T f.b)) fs 0 f.wp = true
/-- the bound `target` is right for a form without entry -/
def OkR (T : ℕ → Row) (target : ℕ) (f : Form) : Prop := ∃ fs, Fit T fs f.faces ∧
  go (target + f.wm) (leafR f.forb) fs 0 f.wp = true

/-- **one tetrahedron with entry** -/
theorem node_sound {f : Form} (hf : OkP T f) {S : ℕ} {C : ℤ} (hc : FClaim T f.faces S C) (hn : ∀ n ∈ f.forb, sub n S = false) :
    Claim T f.b (evs f.own f.cond S) ((f.wp : ℤ) - f.wm + C) := by
  obtain ⟨fs, N, h1, h2, h3⟩ := hf
  rcases go_sound h1 hc h3 with h4 | ⟨S', d, h4, h5, h6⟩
  · obtain ⟨x, hx, g1, g2⟩ := dom_iff.mp h2
    exact ⟨x, hx, sub_trans g1 (sub_zero _), by push_cast at *; omega⟩
  · have h5 : sub S' S = true := sub_trans h5 (sub_iff.mpr fun i hi => by
      have hi : (0 ||| S).testBit i = true := hi
      rwa [Nat.zero_or] at hi)
    unfold leafP at h4
    rw [Bool.or_eq_true] at h4
    rcases h4 with h4 | h4
    · obtain ⟨n, hn1, hn2⟩ := List.any_eq_true.mp h4
      have := hn n hn1
      rw [sub_trans hn2 h5] at this; cases this
    · obtain ⟨x, hx, g1, g2⟩ := dom_iff.mp h4
      exact ⟨x, hx, sub_trans g1 (evs_mono _ _ h5), by push_cast at *; omega⟩

/-- **the root tetrahedron** -/
theorem root_sound {target : ℕ} {f : Form} (hf : OkR T target f) {S : ℕ} {C : ℤ} (hc : FClaim T f.faces S C) (hn : ∀ n ∈ f.forb, sub n S = false) :
    (target : ℤ) ≤ (f.wp : ℤ) - f.wm + C := by
  obtain ⟨fs, h1, h3⟩ := hf
  rcases go_sound h1 hc h3 with h4 | ⟨S', d, h4, h5, h6⟩
  · push_cast at h4; omega
  · have h5 : sub S' S = true := sub_trans h5 (sub_iff.mpr fun i hi => by
        have hi : (0 ||| S).testBit i = true := hi
        rwa [Nat.zero_or] at hi)
    obtain ⟨n, hn1, hn2⟩ := List.any_eq_true.mp h4
    have := hn n hn1
    rw [sub_trans hn2 h5] at this; cases this

/-! ## Groups: forms that differ only in the states -/

/-- entry `i` of a list, or `d` -/
def nth {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: l, i => Nat.rec a (fun j _ => nth d l j) i

lemma nth_cases {α : Type} (d : α) (l : List α) (i : ℕ) : nth d l i ∈ l ∨ nth d l i = d := by
  induction l generalizing i with
  | nil => exact Or.inr rfl
  | cons a l ih => cases i with
    | zero => exact Or.inl List.mem_cons_self
    | succ j => exact (ih j).imp (List.mem_cons_of_mem a) id

/-- forms with the same weight, events and forbidden combinations; `insts` = (entry state, (state, number of the short
row) for each glued triangle) -/
structure Group where
  wp : ℕ
  wm : ℕ
  own : ℕ
  cond : List (ℕ × ℕ)
  forb : List ℕ
  pos : List ℕ
  insts : List (ℕ × List (ℕ × ℕ))

def Group.form (g : Group) (i : ℕ × List (ℕ × ℕ)) : Form :=
  ⟨i.1, g.wp, g.wm, g.own, g.cond, g.forb, List.zipWith (fun k x => (k, x.1)) g.pos i.2⟩

abbrev Table := List Row
abbrev Views := List (List (Row × ℕ))
def slot0 : Row × ℕ := ([(0, 0)], 0)
def slotsOf (V : Views) (g : Group) (i : ℕ × List (ℕ × ℕ)) : List Slot :=
  List.zipWith (fun k x => (k, nth slot0 (nth [] V x.1) x.2)) g.pos i.2

def okP (T : Table) (Z : List ℕ) (V : Views) (g : Group) : Bool := g.insts.all fun i =>
  dom (nth [] T i.1) 0 (Nat.add (nth 0 Z i.1) g.wm) g.wm &&
  go (Nat.add (nth 0 Z i.1) g.wm) (leafP g.forb g.own g.cond g.wm (nth [] T i.1)) (slotsOf V g i) 0 g.wp
def okR (target : ℕ) (V : Views) (g : Group) : Bool := g.insts.all fun i =>
  go (Nat.add target g.wm) (leafR g.forb) (slotsOf V g i) 0 g.wp

/-- all short rows are right -/
def okViews : Table → Views → Bool
  | A :: T, v :: V => (v.all fun x => cover A x.1 x.2) && okViews T V
  | [], [] => true
  | _, _ => false

lemma cover_slot0 (A : Row) : cover A slot0.1 slot0.2 = true := by
  unfold cover slot0
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun x _ => dom_iff.mpr ⟨_, List.mem_cons_self, sub_zero _, by simp⟩, fun x _ => Nat.ble_eq.mpr (Nat.zero_le _)⟩

lemma okViews_spec {k : ℕ} {T : Table} {V : Views} (h : okViews T V = true) (b : ℕ) :
    ∀ i, SlotOk (nth [] T) (k, nth slot0 (nth [] V b) i) b := by
  induction T generalizing V b with
  | nil => cases V with
    | nil => exact fun i => cover_slot0 _
    | cons _ _ => cases h
  | cons A T ih => cases V with
    | nil => cases h
    | cons v V =>
      unfold okViews at h
      rw [Bool.and_eq_true] at h
      cases b with
      | zero =>
        intro i
        show cover A (nth slot0 v i).1 (nth slot0 v i).2 = true
        rcases nth_cases slot0 v i with h1 | h1
        · exact List.all_eq_true.mp h.1 _ h1
        · rw [h1]; exact cover_slot0 A
      | succ b => exact ih h.2 b

lemma fit_slots {T : Table} {V : Views} (h : okViews T V = true) (pos : List ℕ) (l : List (ℕ × ℕ)) :
    Fit (nth [] T) (List.zipWith (fun k x => (k, nth slot0 (nth [] V x.1) x.2)) pos l)
      (List.zipWith (fun k x => (k, x.1)) pos l) := by
  induction pos generalizing l with
  | nil => exact trivial
  | cons k pos ih => cases l with
    | nil => exact trivial
    | cons x l => exact ⟨rfl, okViews_spec h x.1 x.2, ih l⟩

lemma okP_use {T : Table} {Z : List ℕ} {V : Views} (hV : okViews T V = true) {g : Group} (h : okP T Z V g = true) {i : ℕ × List (ℕ × ℕ)}
    (hi : i ∈ g.insts) : OkP (nth [] T) (g.form i) := by
  have := List.all_eq_true.mp h i hi
  rw [Bool.and_eq_true] at this
  exact ⟨slotsOf V g i, _, fit_slots hV _ _, this.1, this.2⟩

lemma okR_use {T : Table} {V : Views} {target : ℕ} (hV : okViews T V = true) {g : Group} (h : okR target V g = true) {i : ℕ × List (ℕ × ℕ)}
    (hi : i ∈ g.insts) : OkR (nth [] T) target (g.form i) := ⟨slotsOf V g i, fit_slots hV _ _, List.all_eq_true.mp h i hi⟩

/-- a lower bound for all costs in a row -/
def lowOk (A : Row) (m : ℕ) : Bool := A.all fun x => Nat.ble m x.2
lemma low_use {A : ℕ → Row} {b m s : ℕ} {c : ℤ} (h : lowOk (A b) m = true) (k : Claim A b s c) : (m : ℤ) ≤ c := by
  obtain ⟨x, hx, _, h2⟩ := k
  have := Nat.ble_eq.mp (List.all_eq_true.mp h x hx); omega

end AutoP
#print axioms AutoP.node_sound
#print axioms AutoP.root_sound
