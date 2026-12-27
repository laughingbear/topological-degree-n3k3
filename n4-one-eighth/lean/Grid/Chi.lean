import Grid.Alg
import BelowSixth.Sign5

/-!
# Signs of an alternating function on lists of points, clauses, and the certificate checker
-/
open Finset
open Shapes.P707 (sg sg_not Sgn sgn_or sgn_true sgn_false sgn_mul sgn_excl sgn_prod Lit Holds CHolds cholds_cons holds_or insS srtS srtS_all msk msk_bits litS
  Tr cm cm_bits Sat sat3 refOk ref_sound isIn isIn_iff isIn_false)

namespace Shapes.Grid

/-- an alternating function on lists of length `r` of points `< N`, never 0 on different points, with the three-term relations -/
structure Chi (f : List ℕ → ℝ) (r N : ℕ) : Prop where
  swap : ∀ pre post a b, f (pre ++ a :: b :: post) = - f (pre ++ b :: a :: post)
  ne : ∀ l : List ℕ, l.Nodup → l.length = r → (∀ x ∈ l, x < N) → f l ≠ 0
  gp : ∀ (A : List ℕ) a b c d, A.length + 2 = r →
    f (A ++ [a, b]) * f (A ++ [c, d]) - f (A ++ [a, c]) * f (A ++ [b, d]) + f (A ++ [a, d]) * f (A ++ [b, c]) = 0

variable {f : List ℕ → ℝ} {r N : ℕ}

lemma Chi.ins (H : Chi f r N) (a : ℕ) (l pre : List ℕ) : f (pre ++ a :: l) = sg (insS a l).2 * f (pre ++ (insS a l).1) := by
  induction l generalizing pre with
  | nil => simp [insS, sg]
  | cons b l ih =>
    unfold insS
    cases Nat.blt b a with
    | false => simp [sg]
    | true =>
      have := ih (pre ++ [b])
      simp only [List.append_assoc, List.singleton_append] at this
      simp only [sg_not]
      rw [H.swap, this]; ring

lemma Chi.srt (H : Chi f r N) (l pre : List ℕ) : f (pre ++ l) = sg (srtS l).2 * f (pre ++ (srtS l).1) := by
  induction l generalizing pre with
  | nil => simp [srtS, sg]
  | cons a l ih =>
    have h1 := ih (pre ++ [a])
    simp only [List.append_assoc, List.singleton_append] at h1
    unfold srtS
    simp only []
    rw [h1, H.ins, Shapes.P707.sg_beq]; ring

/-- the assignment: the variable `m` is the sign of the increasing list with bit mask `m` -/
def As (f : List ℕ → ℝ) (m : ℕ) : Prop := 0 < f (Nat.bitIndices m)

def okL (r N : ℕ) (l : List ℕ) : Bool := decide l.Nodup && (Nat.beq l.length r && l.all fun x => Nat.blt x N)

lemma okL_spec {l : List ℕ} (h : okL r N l = true) : l.Nodup ∧ l.length = r ∧ ∀ x ∈ l, x < N := by
  simp only [okL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq] at h
  exact ⟨h.1, Nat.eq_of_beq_eq_true h.2.1, h.2.2⟩

lemma Chi.lit (H : Chi f r N) {l : List ℕ} (h : okL r N l = true) (b : Bool) : Holds (As f) (litS l b) ↔ Sgn (f l) b := by
  obtain ⟨h1, h2, h3⟩ := okL_spec h
  obtain ⟨s1, s2, s3⟩ := srtS_all h1
  have e := H.srt l []
  simp only [List.nil_append] at e
  rw [e, sgn_mul]
  refine holds_or ?_ (H.ne _ (s1.imp fun h => ne_of_lt h) (s3.trans h2) fun x hx => h3 x ((s2 x).mp hx)) _
  unfold As; rw [msk_bits s1]

/-! ## The certificate checker -/

lemma sat_zero (A : ℕ → Prop) : ¬ Sat A 0 := fun ⟨_, h, _⟩ => by simp at h

structure Cert (τ : Type) where
  vt : Tr ℕ
  cl : Tr (τ × List ℕ × ℕ)
  st : Tr ℕ
  steps : List (List ℕ)

def clOkG {τ : Type} (gen : τ → List Lit) (ok : τ → Bool) (vt : Tr ℕ) (x : τ × List ℕ × ℕ) : Bool := ok x.1 && cm vt (gen x.1) x.2.1 0 x.2.2
def lookG {τ : Type} (d : τ) (t : Tr (τ × List ℕ × ℕ)) (i : ℕ) : ℕ := (t.get (d, [], 3) i).2.2
def Cert.ok {τ : Type} (d : τ) (gen : τ → List Lit) (ok : τ → Bool) (k : Cert τ) : Bool :=
  k.cl.all (clOkG gen ok k.vt) && refOk (fun h => lookG d k.cl (Nat.div h 4)) k.st k.steps

/-- every entry of the tree has the property, or is the default value -/
lemma get_or {α : Type} {d : α} {p : α → Bool} {t : Tr α} (h : t.all p = true) (i : ℕ) : p (t.get d i) = true ∨ t.get d i = d := by
  induction t generalizing i with
  | nil => exact Or.inr rfl
  | node a l r h1 h2 =>
    simp only [Tr.all, Bool.and_eq_true] at h
    unfold Tr.get
    cases Nat.ble i 1 with
    | true => exact Or.inl h.1
    | false => cases Nat.beq (Nat.mod i 2) 0 with
      | true => exact h1 h.2.1 _
      | false => exact h2 h.2.2 _

theorem Cert.sound {τ : Type} {d : τ} {gen : τ → List Lit} {ok : τ → Bool} {k : Cert τ} (h : k.ok d gen ok = true) {E : ℕ → Prop}
    (hE : ∀ t, ok t = true → CHolds E (gen t)) : False := by
  simp only [Cert.ok, Bool.and_eq_true] at h
  refine ref_sound (A := fun i => E (k.vt.get 0 i)) (fun i => ?_) h.2
  unfold lookG
  rcases get_or (d := (d, [], 3)) h.1 (Nat.div i 4) with g | g
  · simp only [clOkG, Bool.and_eq_true] at g
    exact (cm_bits g.2).2 (hE _ g.1)
  · rw [g]; exact sat3 _

/-! ## Three-term clauses -/

/-- not all three products of the relation with common entries `A` have the sign `g` -/
def gpC (A : List ℕ) (a b c d : ℕ) (g x y z : Bool) : List Lit :=
  [litS (A ++ [a, b]) (!x), litS (A ++ [c, d]) (!(x == g)), litS (A ++ [a, c]) (!y), litS (A ++ [b, d]) (!(y == !g)),
   litS (A ++ [a, d]) (!z), litS (A ++ [b, c]) (!(z == g))]
def gpOk (r N : ℕ) (A : List ℕ) (a b c d : ℕ) : Bool :=
  okL r N (A ++ [a, b]) && (okL r N (A ++ [c, d]) && (okL r N (A ++ [a, c]) && (okL r N (A ++ [b, d]) && (okL r N (A ++ [a, d]) && okL r N (A ++ [b, c])))))

/-- if none of the literals holds, all signs are as named -/
lemma Chi.neg (H : Chi f r N) {l : List ℕ} (h : okL r N l = true) {b : Bool} (k : ¬ Holds (As f) (litS l (!b))) : Sgn (f l) b := by
  obtain ⟨h1, h2, h3⟩ := okL_spec h
  rw [H.lit h] at k
  exact (sgn_or (H.ne l h1 h2 h3) b).resolve_right k

lemma Chi.gpS (H : Chi f r N) {A : List ℕ} {a b c d : ℕ} (h : gpOk r N A a b c d = true) (g x y z : Bool) : CHolds (As f) (gpC A a b c d g x y z) := by
  simp only [gpOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  by_contra k
  have k : ∀ l ∈ gpC A a b c d g x y z, ¬ Holds (As f) l := fun l hl e => k ⟨l, hl, e⟩
  have k1 := H.neg (b := x) h1 (k _ (by simp [gpC]))
  have k2 := H.neg (b := x == g) h2 (k _ (by simp [gpC]))
  have k3 := H.neg (b := y) h3 (k _ (by simp [gpC]))
  have k4 := H.neg (b := y == !g) h4 (k _ (by simp [gpC]))
  have k5 := H.neg (b := z) h5 (k _ (by simp [gpC]))
  have k6 := H.neg (b := z == g) h6 (k _ (by simp [gpC]))
  have q1 := sgn_prod k1 k2
  have q2 := sgn_prod k3 k4
  have q3 := sgn_prod k5 k6
  have hl : A.length + 2 = r := by have := (okL_spec h1).2.1; simpa using this
  have := H.gp A a b c d hl
  rw [show (x == (x == g)) = g by cases x <;> cases g <;> rfl] at q1
  rw [show (y == (y == !g)) = !g by cases y <;> cases g <;> rfl] at q2
  rw [show (z == (z == g)) = g by cases z <;> cases g <;> rfl] at q3
  unfold Sgn at q1 q2 q3
  rw [sg_not] at q2
  have : sg g * (f (A ++ [a, b]) * f (A ++ [c, d]) - f (A ++ [a, c]) * f (A ++ [b, d]) + f (A ++ [a, d]) * f (A ++ [b, c])) = 0 := by rw [this, mul_zero]
  linarith

/-! ## The small sign problem of a rule -/

/-- points `0..n-1` lifted, point `n` = vertical direction; `ms` = members; `row` = five-lists ending in `n` with their signs -/
structure Rule where
  n : ℕ
  ms : List (List ℕ)
  row : List (List ℕ × Bool)

inductive RTag where
  | u : List ℕ → Bool → RTag
  | s : List ℕ → ℕ → ℕ → ℕ → Bool → RTag
  | g : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → RTag

def rgen (R : Rule) : RTag → List Lit
  | .u q z => [litS (q ++ [R.n]) z]
  | .s t x y w z => [litS (t ++ [x, y]) (!z), litS (t ++ [y, w]) (!z), litS (t ++ [w, x]) (!z)]
  | .g A a b c d g x y z => gpC A a b c d g x y z

def rok (R : Rule) : RTag → Bool
  | .u q z => decide ((q, z) ∈ R.row) && okL 5 (R.n + 1) (q ++ [R.n])
  | .s t x y w _ => decide (t ∈ R.ms) && (okL 5 (R.n + 1) (t ++ [x, y]) && (okL 5 (R.n + 1) (t ++ [y, w]) && okL 5 (R.n + 1) (t ++ [w, x])))
  | .g A a b c d _ _ _ _ => gpOk 5 (R.n + 1) A a b c d

theorem Rule.sound {R : Rule} {k : Cert RTag} (h : k.ok (.u [] true) (rgen R) (rok R) = true) (H : Chi f 5 (R.n + 1))
    (hs : ∀ t ∈ R.ms, ∀ x y w z, (∀ i ∈ [x, y, w], i < R.n + 1 ∧ i ∉ t) → Sgn (f (t ++ [x, y])) z → Sgn (f (t ++ [y, w])) z → Sgn (f (t ++ [w, x])) z → False)
    (hu : ∀ q z, (q, z) ∈ R.row → Sgn (f (q ++ [R.n])) z) : False := by
  refine Cert.sound h (E := As f) fun t ht => ?_
  cases t with
  | u q z =>
    simp only [rok, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ⟨_, List.mem_singleton_self _, (H.lit ht.2 z).mpr (hu q z ht.1)⟩
  | s t x y w z =>
    simp only [rok, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨m, h1, h2, h3⟩ := ht
    by_contra k
    have k : ∀ l ∈ rgen R (.s t x y w z), ¬ Holds (As f) l := fun l hl e => k ⟨l, hl, e⟩
    refine hs t m x y w z ?_ (H.neg h1 (k _ (by simp [rgen]))) (H.neg h2 (k _ (by simp [rgen]))) (H.neg h3 (k _ (by simp [rgen])))
    have a1 := okL_spec h1
    have a2 := okL_spec h2
    have d1 := List.nodup_append.mp a1.1
    have d2 := List.nodup_append.mp a2.1
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨a1.2.2 _ (by simp), fun e => d1.2.2 _ e _ (by simp) rfl⟩
    · exact ⟨a1.2.2 _ (by simp), fun e => d1.2.2 _ e _ (by simp) rfl⟩
    · exact ⟨a2.2.2 _ (by simp), fun e => d2.2.2 _ e _ (by simp) rfl⟩
  | g A a b c d g x y z => exact H.gpS ht g x y z

/-! ## The sign problem on 17 points -/

inductive GTag where
  | w : ℕ → ℕ → List ℕ → Bool → GTag
  | r : ℕ → List ℕ → Bool → GTag
  | g : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → GTag

/-- entry `i` of the list `l` (0 if there is none) -/
def ph (l : List ℕ) (i : ℕ) : ℕ := Shapes.P707.nt l i

/-- rules, members (as lists of three points) and windows (as lists of seven points) -/
structure Big where
  rules : List Rule
  mem : List (List ℕ)
  win : List (List ℕ)

def dR : Rule := ⟨0, [], []⟩

/-- the same points, in some order -/
def sameL (a b : List ℕ) : Bool := decide (a.Nodup) && (decide b.Nodup && Nat.beq (msk (srtS a).1) (msk (srtS b).1))

lemma sameL_spec {a b : List ℕ} (h : sameL a b = true) (x : ℕ) : x ∈ a ↔ x ∈ b := by
  simp only [sameL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have a1 := srtS_all h1
  have b1 := srtS_all h2
  have e : (srtS a).1 = (srtS b).1 := by rw [← msk_bits a1.1, ← msk_bits b1.1, Nat.eq_of_beq_eq_true h3]
  rw [← a1.2.1 x, ← b1.2.1 x, e]

def ggen (B : Big) : GTag → List Lit
  | .w u v q z => [litS (q.map (ph (B.win.getD u []))) (!z), litS (q.map (ph (B.win.getD v []))) z]
  | .r i φ z => ((B.rules.getD i dR).row).map fun q => litS (q.1.map (ph φ)) (!(q.2 == z))
  | .g A a b c d g x y z => gpC A a b c d g x y z

/-- the rule can be applied with the names `φ` -/
def rulOk (B : Big) (N : ℕ) (R : Rule) (φ : List ℕ) : Bool :=
  decide φ.Nodup && (Nat.beq φ.length R.n && (φ.all (fun x => Nat.blt x N) && (R.ms.all (fun t => B.mem.any fun m => sameL (t.map (ph φ)) m)
    && R.row.all fun q => okL 4 N (q.1.map (ph φ)))))

def gok (B : Big) (N : ℕ) : GTag → Bool
  | .w u v q _ => Nat.blt u B.win.length && (Nat.blt v B.win.length && (okL 4 7 q &&
      (okL 4 N (q.map (ph (B.win.getD u []))) && okL 4 N (q.map (ph (B.win.getD v []))))))
  | .r i φ _ => Nat.blt i B.rules.length && rulOk B N (B.rules.getD i dR) φ
  | .g A a b c d _ _ _ _ => gpOk 4 N A a b c d

theorem Big.sound {B : Big} {N : ℕ} {k : Cert GTag} (h : k.ok (.r 0 [] true) (ggen B) (gok B N) = true) (H : Chi f 4 N)
    (hw : ∀ u ∈ B.win, ∀ v ∈ B.win, ∀ q, okL 4 7 q = true → ∀ z, Sgn (f (q.map (ph u))) z → Sgn (f (q.map (ph v))) z)
    (hr : ∀ R ∈ B.rules, ∀ φ, rulOk B N R φ = true → ∀ z, ¬ ∀ q ∈ R.row, Sgn (f (q.1.map (ph φ))) (q.2 == z)) : False := by
  refine Cert.sound h (E := As f) fun t ht => ?_
  cases t with
  | w u v q z =>
    simp only [gok, Bool.and_eq_true, Nat.blt_eq] at ht
    obtain ⟨u1, v1, hq, h1, h2⟩ := ht
    by_contra k
    have k : ∀ l ∈ ggen B (.w u v q z), ¬ Holds (As f) l := fun l hl e => k ⟨l, hl, e⟩
    have k1 := H.neg (b := z) h1 (k _ (by simp [ggen]))
    refine k _ (by simp [ggen]) ((H.lit h2 z).mpr (hw _ ?_ _ ?_ q hq z k1))
    · rw [List.getD_eq_getElem _ _ u1]; exact List.getElem_mem _
    · rw [List.getD_eq_getElem _ _ v1]; exact List.getElem_mem _
  | r i φ z =>
    simp only [gok, Bool.and_eq_true, Nat.blt_eq] at ht
    obtain ⟨i1, h1⟩ := ht
    have m : B.rules.getD i dR ∈ B.rules := by rw [List.getD_eq_getElem _ _ i1]; exact List.getElem_mem _
    by_contra k
    refine hr _ m φ h1 z fun q hq => ?_
    simp only [rulOk, Bool.and_eq_true, List.all_eq_true] at h1
    exact H.neg (h1.2.2.2.2 q hq) fun e => k ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, e⟩
  | g A a b c d g x y z => exact H.gpS ht g x y z

end Shapes.Grid
