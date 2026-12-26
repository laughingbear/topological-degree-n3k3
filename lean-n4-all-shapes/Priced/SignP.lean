import Priced.Catch
import BelowSixth.Occ

/-!
# P881, (P-price): the sign model of P707, section 6, with prices
A fact of price 1 may be broken; then its own variable (code `chc S k`) is true.  At most `r - 1` of these variables are true
(clause `am`).  Facts of price 3 (F0, F2) and the patterns of clean fan triangles hold without exception.
`refuteP`: a certificate that passes the check contradicts the real star.
-/
open Finset TwoPolygons
set_option maxRecDepth 8000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {P : ℕ → V5} {N n : ℕ} {E : ℕ → Prop} {ω : ℝ} {br : List ℕ → ℕ → Prop}

/-- code of the variable "the fact (`S` without its corner `k`, corner `k` of `S`) is broken" -/
def chc (S : List ℕ) (k : ℕ) : ℕ := Nat.add 32768 (Nat.add (Nat.mul 8 (msk S)) k)
def decS (c : ℕ) : List ℕ := Nat.bitIndices ((c - 32768) / 8)
def decK (c : ℕ) : ℕ := (c - 32768) % 8

/-- the real signs, and the broken facts -/
def asgP (ω : ℝ) (X : Finset V5) (C : V5 → V4) (P : ℕ → V5) (n : ℕ) (br : List ℕ → ℕ → Prop) (c : ℕ) : Prop :=
  if c < 32768 then asg ω X C P n c else br (decS c) (decK c)

lemma asgP_lt {c : ℕ} (h : c < 32768) : asgP ω X C P n br c ↔ asg ω X C P n c := by unfold asgP; rw [ite_eq_left h]

lemma dec_chc {S : List ℕ} (h : S.Pairwise (· < ·)) {k : ℕ} (hk : k < 5) : decS (chc S k) = S ∧ decK (chc S k) = k := by
  have e : chc S k = 32768 + (8 * msk S + k) := rfl
  unfold decS decK
  rw [e, show 32768 + (8 * msk S + k) - 32768 = 8 * msk S + k by omega, show (8 * msk S + k) / 8 = msk S by omega, msk_bits h]
  exact ⟨rfl, by omega⟩

lemma asgP_chc {S : List ℕ} (h : S.Pairwise (· < ·)) {k : ℕ} (hk : k < 5) : asgP ω X C P n br (chc S k) ↔ br S k := by
  have e : ¬ chc S k < 32768 := by have : chc S k = 32768 + (8 * msk S + k) := rfl; omega
  unfold asgP; rw [ite_eq_right e, (dec_chc h hk).1, (dec_chc h hk).2]

lemma asgP_geo (hN : N ≤ 13) : Geo ω C P N (asgP ω X C P n br) := by
  intro l h1 h2 h3
  rw [asgP_lt (by have := msk_lt h1 fun x hx => (h2 x hx).trans_le hN; omega)]
  exact asg_geo hN l h1 h2 h3

lemma ncd_lt {T : List ℕ} (h : T.Pairwise (· < ·)) (hN : ∀ x ∈ T, x < 13) (s : Bool) : ncd T s < 32768 := by
  have k := msk_lt h hN
  cases s with
  | false => have : ncd T false = msk T + 8192 := rfl; omega
  | true => have : ncd T true = msk T + 16384 := rfl; omega

lemma holdsP {l : Lit} (h : l.1 < 32768) : Holds (asgP ω X C P n br) l ↔ Holds (asg ω X C P n) l := by unfold Holds; rw [asgP_lt h]

/-! ## Which facts are used -/

/-- **The facts that may be used, with prices.** `T` = `S` without corner number `k`, `v` = that corner; `0` and `1` are the ends. -/
structure PRight (X : Finset V5) (C : V5 → V4) (P : ℕ → V5) (n : ℕ) (free : List (List ℕ)) (br : List ℕ → ℕ → Prop) : Prop where
  /-- exactly one end in `T`, exactly `v` beyond: pattern (5) or (1); price 1 if `v` is a ring corner -/
  one : ∀ S k, Five (n + 2) S → k < 5 → ¬ (0 ∈ dropAt S k ↔ 1 ∈ dropAt S k) → Beyond X (im P (dropAt S k)) {P (nt S k)} →
    Pat C (P (nt S k)) (im P (dropAt S k)) ∨ (2 ≤ nt S k ∧ br S k)
  /-- `T` on the ring, exactly the two ends beyond, `v` an end: odd -/
  two : ∀ S k, Five (n + 2) S → k < 5 → 0 ∉ dropAt S k → 1 ∉ dropAt S k → nt S k < 2 → Beyond X (im P (dropAt S k)) {P 0, P 1} →
    ¬ EvenP C (im P (dropAt S k)) (P (nt S k))
  /-- `T` and `v` on the ring, exactly the two ends and `v` beyond: odd, or broken (price 1) -/
  three : ∀ S k, Five (n + 2) S → k < 5 → 0 ∉ dropAt S k → 1 ∉ dropAt S k → 2 ≤ nt S k → Beyond X (im P (dropAt S k)) {P 0, P 1, P (nt S k)} →
    ¬ EvenP C (im P (dropAt S k)) (P (nt S k)) ∨ br S k
  /-- surface tetrahedra with one end, or `p q c c'` in the list `free`: positive -/
  sur : ∀ T, T.Pairwise (· < ·) → Tet (n + 2) T → (0 ∈ T ∨ 1 ∈ T) → (0 ∈ T → 1 ∈ T → T ∈ free) → Beyond X (im P T) ∅ →
    ∀ x ∈ X \ im P T, Pos C (im P T) x

/-! ## The clauses with prices -/

/-- the names beyond, and "price 1" -/
def bey (S : List ℕ) (k : ℕ) : List ℕ × Bool :=
  cond (isIn (dropAt S k) 0 || isIn (dropAt S k) 1) ([nt S k], Nat.ble 2 (nt S k))
    (cond (Nat.blt (nt S k) 2) ([0, 1], false) ([0, 1, nt S k], true))

/-- "a named corner outside `S` is on the wrong side" -/
def othB (n : ℕ) (S T B : List ℕ) (s : Bool) : List Lit :=
  ((List.range (n + 2)).filter fun w => !isIn S w).map fun w => litS (T ++ [w]) (cond (isIn B w) (!s) s)

def clPr (n : ℕ) (S : List ℕ) (k : ℕ) (g : Bool) (l : List Bool) : List Lit :=
  (ncd (dropAt S k) (g == ev k), false) :: (msk S, !g) :: (othB n S (dropAt S k) (bey S k).1 (g == ev k) ++ (tail S g l ++
    cond (bey S k).2 [(chc S k, true)] []))

/-- the signs `l` break the fact -/
def badL (k : ℕ) (one : Bool) (l : List Bool) : Bool :=
  cond one (!(Nat.beq (cnt l) 5 || (Nat.beq (cnt l) 1 && !nb l k))) (Nat.beq (Nat.mod (cnt l) 2) 0)

def okPr (n : ℕ) (S : List ℕ) (k : ℕ) (l : List Bool) : Bool :=
  inc (n + 2) S && Nat.beq S.length 5 && Nat.blt k 5 && !(isIn (dropAt S k) 0 && isIn (dropAt S k) 1) &&
    badL k (isIn (dropAt S k) 0 || isIn (dropAt S k) 1) l

lemma othB_false (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P (n + 2)) (hE : Geo ω C P (n + 2) E) {S T B : List ℕ} (t : Tet (n + 2) T)
    (hTS : ∀ x ∈ T, x ∈ S) {s : Bool} (hc : ¬ CHolds E (othB n S T B s)) : ∀ i < n + 2, i ∉ S → (Sgn (sd ω P T (P i)) s ↔ i ∈ B) := by
  intro i hi hS
  have k : ¬ Holds E (litS (T ++ [i]) (cond (isIn B i) (!s) s)) := fun h => hc ⟨_, List.mem_map.mpr ⟨i, by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr hi, by simp [isIn_false.mpr hS]⟩, rfl⟩, h⟩
  have iT : i ∉ T := fun h => hS (hTS i h)
  rw [side_iff (ne0 hw) hX gn F hE t hi iT] at k
  have ne := sd_ne (ne0 hw) hX F t (F.mem i hi) (by rwa [im_mem F t.lt hi])
  cases e : isIn B i with
  | true =>
    rw [e] at k
    have := (sgn_or ne _).resolve_left k
    simp only [cond_true, Bool.not_not] at this
    exact ⟨fun _ => isIn_iff.mp e, fun _ => this⟩
  | false => rw [e] at k; exact ⟨fun h => absurd h k, fun h => absurd h (isIn_false.mp e)⟩

lemma even_iff (F : Fr X P N) {S : List ℕ} (h : Five N S) {l : List Bool} (hl : ∀ i < 5, Pos C (im P (dropAt S i)) (P (nt S i)) ↔ nb l i = true)
    {k : ℕ} (hk : k < 5) : EvenP C (im P (dropAt S k)) (P (nt S k)) ↔ cnt l % 2 = 0 := by
  unfold EvenP; rw [im_insert h hk, card_posSet F h hl, Nat.not_odd_iff_even, Nat.even_iff]

theorem pr_sound (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P (n + 2)) (h13 : n + 2 ≤ 13) {free : List (List ℕ)} (hR : PRight X C P n free br)
    {S : List ℕ} {k : ℕ} {l : List Bool} (hok : okPr n S k l = true) (g : Bool) : CHolds (asgP ω X C P n br) (clPr n S k g l) := by
  classical
  have hE := asgP_geo (ω := ω) (X := X) (C := C) (P := P) (n := n) (br := br) h13
  unfold okPr at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := hok
  have h := five_of o1 (Nat.eq_of_beq_eq_true o2)
  have hk : k < 5 := Nat.blt_eq.mp o3
  obtain ⟨t, ts⟩ := h.tet hk
  by_contra hc
  unfold clPr at hc
  rw [cholds_cons, cholds_cons, cholds_app, cholds_app] at hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  rw [holdsP (ncd_lt ts (fun x hx => (t.lt x hx).trans_le h13) _)] at h1
  rw [holdsP (by have := msk_lt h.srt fun x hx => (h.lt x hx).trans_le h13; exact this.trans (by norm_num))] at h2
  obtain ⟨hg, B, b1, b2, b3, b4⟩ := rule_start hw hX gn F h13 h hk h1 h2
  have hl := tail_false hw hX gn F hE h hg h4
  have ot := othB_false hw hX gn F hE t (fun x hx => (mem_split h hk x).mpr (Or.inr hx)) h3
  have vT := nt_notMem h hk
  have vN := h.lt _ (nt_mem (show k < S.length by rw [h.len]; exact hk))
  have nbr : (bey S k).2 = true → ¬ br S k := fun e hb => h5 (by
    rw [e]; exact ⟨_, List.mem_singleton.mpr rfl, by unfold Holds; simpa using (asgP_chc h.srt hk).mpr hb⟩)
  -- the named corners beyond are exactly the listed ones
  have key : ∀ L : List ℕ, (bey S k).1 = L → nt S k ∈ L → (∀ x ∈ L, x < n + 2 ∧ x ∉ dropAt S k) → B = im P L := by
    intro L e hv hL
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_im.mp (b1 hx)
      have hi := List.mem_range.mp hi
      obtain ⟨q1, q2⟩ := (b4 i hi).mp hx
      refine mem_im.mpr ⟨i, ?_, rfl⟩
      by_cases iS : i ∈ S
      · rcases (mem_split h hk i).mp iS with r | r
        · rw [r]; exact hv
        · exact absurd r q1
      · rw [← e]; exact (ot i hi iS).mp q2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_im.mp hx
      obtain ⟨q1, q2⟩ := hL i hi
      by_cases iS : i ∈ S
      · rcases (mem_split h hk i).mp iS with r | r
        · rw [r]; exact b3
        · exact absurd r q2
      · exact (b4 i q1).mpr ⟨q2, (ot i q1 iS).mpr (by rw [e]; exact hi)⟩
  have o4 : ¬ (0 ∈ dropAt S k ∧ 1 ∈ dropAt S k) := fun q => by
    rw [isIn_iff.mpr q.1, isIn_iff.mpr q.2] at o4; cases o4
  cases e1 : (isIn (dropAt S k) 0 || isIn (dropAt S k) 1) with
  | true =>
    have eb : bey S k = ([nt S k], Nat.ble 2 (nt S k)) := by unfold bey; rw [e1]; rfl
    have hB := key [nt S k] (by rw [eb]) (by simp) (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨vN, vT⟩)
    have hB : B = {P (nt S k)} := by rw [hB]; simp [im]
    rw [e1] at o5
    rw [Bool.or_eq_true, isIn_iff, isIn_iff] at e1
    rw [hB] at b2
    unfold badL at o5
    simp only [cond_true, Bool.not_eq_true', Bool.or_eq_false_iff] at o5
    rcases hR.one S k h hk (by tauto) b2 with r | ⟨v2, r⟩
    · have cp := card_posSet F h hl
      have e := im_insert (P := P) h hk
      have c5 : (im P S).card = 5 := by rw [im_card F h.lt h.nd, h.len]
      rcases r with r | ⟨x, hx, r⟩
      · rw [e] at r; unfold Pat5 at r; rw [r, c5] at cp
        rw [← cp] at o5; exact absurd o5.1 (by decide)
      · rw [e] at r; unfold Pat1 at r
        rw [r, card_singleton] at cp
        rw [← cp] at o5
        have q : nb l k = true := by simpa using o5.2
        have := (mem_posSet F h hk).mpr ((hl k hk).mpr q)
        rw [r, mem_singleton] at this
        rw [← this, im_mem F t.lt vN] at hx
        exact vT hx
    · exact nbr (by rw [eb]; exact Nat.ble_eq.mpr v2) r
  | false =>
    rw [e1] at o5
    have ev : cnt l % 2 = 0 := Nat.eq_of_beq_eq_true o5
    have ev := (even_iff (C := C) F h hl hk).mpr ev
    simp only [Bool.or_eq_false_iff, isIn_false] at e1
    have n2 : ∀ x ∈ ([0, 1] : List ℕ), x < n + 2 ∧ x ∉ dropAt S k := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by omega, e1.1⟩
      · exact ⟨by omega, e1.2⟩
    cases e2 : Nat.blt (nt S k) 2 with
    | true =>
      have v2 := Nat.blt_eq.mp e2
      have hB := key [0, 1] (by unfold bey; rw [isIn_false.mpr e1.1, isIn_false.mpr e1.2, e2]; rfl)
        (by generalize nt S k = v at v2; interval_cases v <;> simp) n2
      rw [hB, show im P [0, 1] = {P 0, P 1} by simp [im]] at b2
      exact hR.two S k h hk e1.1 e1.2 v2 b2 ev
    | false =>
      have v2 : 2 ≤ nt S k := by by_contra q; rw [Nat.blt_eq.mpr (by omega)] at e2; cases e2
      have eb : bey S k = ([0, 1, nt S k], true) := by unfold bey; rw [isIn_false.mpr e1.1, isIn_false.mpr e1.2, e2]; rfl
      have hB := key [0, 1, nt S k] (by rw [eb]) (by simp) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        exacts [n2 0 (by simp), n2 1 (by simp), ⟨vN, vT⟩])
      rw [hB, show im P [0, 1, nt S k] = {P 0, P 1, P (nt S k)} by simp [im]] at b2
      rcases hR.three S k h hk e1.1 e1.2 v2 b2 with r | r
      · exact r ev
      · exact nbr (by rw [eb]) r

theorem suP_sound (hw : ω * ω = 1) (hX : Config X) (gn : Gen4 X C) (F : Fr X P (n + 2)) (h13 : n + 2 ≤ 13) (h5 : 5 ≤ X.card) {free : List (List ℕ)}
    (hR : PRight X C P n free br) {T : List ℕ} (hok : okSu n free T = true) (s : Bool) : CHolds (asgP ω X C P n br) (clSu n T s) := by
  classical
  have hE := asgP_geo (ω := ω) (X := X) (C := C) (P := P) (n := n) (br := br) h13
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
  rw [holdsP (ncd_lt ts (fun x hx => (tl x hx).trans_le h13) _)] at h1
  unfold Holds at h1
  simp only [Bool.false_eq_true, iff_false, not_not] at h1
  rw [asg_ncd ts fun x hx => (tl x hx).trans_le h13] at h1
  obtain ⟨B, b1, b2, b3⟩ := beyond_of (ne0 hw) hX F t h1
  have ot : ∀ i < n + 2, i ∉ T → ¬ Sgn (sd ω P T (P i)) s := by
    intro i hi hS hs
    refine h3 ⟨litS (T ++ [i]) s, List.mem_map.mpr ⟨i, ?_, rfl⟩, ?_⟩
    · rw [List.mem_filter]; exact ⟨List.mem_range.mpr hi, by simp [isIn_false.mpr hS]⟩
    · rwa [side_iff (ne0 hw) hX gn F hE t hi hS]
  have hB : B = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := mem_im.mp (b1 hx)
    have hi := List.mem_range.mp hi
    exact ot i hi ((b3 i hi).mp hx).1 ((b3 i hi).mp hx).2
  rw [Bool.or_eq_true, isIn_iff, isIn_iff] at o3
  have r1 := hR.sur T ts t o3 (fun h0 h1 => by
    rw [isIn_iff.mpr h0, isIn_iff.mpr h1] at o4
    obtain ⟨f, hf, e⟩ := List.any_eq_true.mp (by simpa using o4)
    rwa [eqL_iff e]) (by rwa [hB] at b2)
  obtain ⟨x, hx, hxT⟩ : ∃ x ∈ X, x ∉ im P T := by
    by_contra k; push Not at k
    have := card_le_card (show X ⊆ im P T from k)
    rw [im_card F t.lt t.nd, t.len] at this; omega
  have p := r1 x (mem_sdiff.mpr ⟨hx, hxT⟩)
  rw [pos_iff (by rw [im_card F t.lt t.nd, t.len]), lam_im hw F t] at p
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

/-! ## Certificates with prices -/

inductive TagP where
  | o (t : Tag)
  | pr (S : List ℕ) (k : ℕ) (g : Bool) (l : List Bool)
  | su (T : List ℕ) (s : Bool)
  /-- not all of these facts are broken -/
  | am (cs : List ℕ)

def genP (c : Ctx) : TagP → List Lit
  | .o t => gen c t
  | .pr S k g l => clPr c.n S k g l
  | .su T s => clSu c.n T s
  | .am cs => cs.map fun x => (x, false)

/-- increasing, all at least `a` -/
def incF (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: l => Nat.ble a b && incF (Nat.succ b) l

def okO (c : Ctx) : Tag → Bool
  | .od _ _ _ _ _ => false
  | .le _ _ _ _ => false
  | .su _ _ => false
  | t => okA c t

def okP (c : Ctx) (r : ℕ) : TagP → Bool
  | .o t => okO c t
  | .pr S k _ l => okPr c.n S k l
  | .su T _ => okSu c.n c.free T
  | .am cs => incF 32768 cs && Nat.beq cs.length r

/-- the listed data hold in the real star; the facts hold with prices; fewer than `r` of the facts of price 1 are broken -/
structure RealP (ω : ℝ) (X : Finset V5) (C : V5 → V4) (P : ℕ → V5) (c : Ctx) (br : List ℕ → ℕ → Prop) (r : ℕ) : Prop where
  fr : Fr X P (c.n + 2)
  facts : ∀ f ∈ c.facts, FactOk X P (c.n + 2) f
  sgs : ∀ k ∈ c.sgs, k.1.Pairwise (· < ·) ∧ (∀ i ∈ k.1, i < c.n + 2) ∧ (k.1.length = 4 ∨ k.1.length = 5) ∧ Sgn (vl ω C P k.1) k.2
  right : PRight X C P c.n c.free br
  kinds : ∀ k ∈ c.kinds, Five (c.n + 2) k.1 ∧ ∀ i < 5, Pos C (im P (dropAt k.1 i)) (P (nt k.1 i)) ↔ nb k.2 i = true
  few : ∀ K : Finset ℕ, (∀ x ∈ K, 32768 ≤ x ∧ br (decS x) (decK x)) → K.card < r

lemma incF_spec {a : ℕ} {l : List ℕ} (h : incF a l = true) : l.Nodup ∧ ∀ x ∈ l, a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [incF, Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := ih h.2
    have hb := Nat.ble_eq.mp h.1
    refine ⟨List.nodup_cons.mpr ⟨fun k => absurd (i2 b k) (by omega), i1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · have := i2 x hx; omega

theorem okP_sound (hw : ω * ω = 1) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {c : Ctx} {r : ℕ} (R : RealP ω X C P c br r)
    (h13 : c.n + 2 ≤ 13) {t : TagP} (h : okP c r t = true) : CHolds (asgP ω X C P c.n br) (genP c t) := by
  have hE := asgP_geo (ω := ω) (X := X) (C := C) (P := P) (n := c.n) (br := br) h13
  cases t with
  | pr S k g l => exact pr_sound hw hX gn R.fr h13 R.right h g
  | su T s => exact suP_sound hw hX gn R.fr h13 h5 R.right h s
  | am cs =>
    simp only [okP, Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := incF_spec h.1
    by_contra hc
    have := R.few cs.toFinset fun x hx => by
      have hx := List.mem_toFinset.mp hx
      have b := i2 x hx
      refine ⟨b, ?_⟩
      by_contra q
      refine hc ⟨(x, false), List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
      unfold Holds asgP
      rw [ite_eq_right (by omega)]
      simpa using q
    rw [List.toFinset_card_of_nodup i1, Nat.eq_of_beq_eq_true h.2] at this
    exact lt_irrefl _ this
  | o t =>
    cases t with
    | od S k g l d => cases h
    | le S k g l => cases h
    | su T s => cases h
    | em j v s =>
      simp only [okP, okO, okA, Bool.and_eq_true, Bool.not_eq_true', isIn_false, Nat.blt_eq] at h
      have hf := R.facts _ (nd_mem ([], []) h.1.1)
      obtain ⟨l, hl, q⟩ := em_sound (ne0 hw) hX gn R.fr h13 hf h.1.2 h.2 s
      refine ⟨l, hl, (holdsP ?_).mpr q⟩
      simp only [clEm, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨s1, s2, _⟩ := srtS_all (nd_app hf.tet h.2)
        have : msk (srtS ((fac c j).1 ++ [v])).1 < 8192 := msk_lt s1 fun x hx => by
          rcases List.mem_append.mp ((s2 x).mp hx) with k | k
          · exact (hf.tet.lt x k).trans_le h13
          · rw [List.mem_singleton] at k; subst k; exact lt_of_lt_of_le h.1.2 h13
        exact this.trans (by norm_num)
      · exact ncd_lt hf.srt (fun x hx => (hf.tet.lt x hx).trans_le h13) _
    | ki j i g =>
      simp only [okP, okO, okA, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨k1, k2⟩ := R.kinds _ (nd_mem ([], []) h.1)
      exact ki_sound hw hX gn R.fr hE k1 h.2 (k2 i h.2) g
    | sn j =>
      simp only [okP, okO, okA, Nat.blt_eq] at h
      obtain ⟨k1, k2, k3, k4⟩ := R.sgs _ (nd_mem ([], true) h)
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      exact (holds_or (hE _ k1 k2 k3) (vl_ne (ne0 hw) hX gn R.fr (k1.imp fun h => ne_of_lt h) k2 k3) _).mpr k4
    | gp6 x k s z1 z2 z3 => exact okG_sound hw hX h5 hall gn R.fr hE R.facts (t := .gp6 x k s z1 z2 z3) h
    | gp7 x k s z1 z2 z3 => exact okG_sound hw hX h5 hall gn R.fr hE R.facts (t := .gp7 x k s z1 z2 z3) h
    | sp x f z => exact okG_sound hw hX h5 hall gn R.fr hE R.facts (t := .sp x f z) h
    | fa j u v z => exact okG_sound hw hX h5 hall gn R.fr hE R.facts (t := .fa j u v z) h

abbrev ClP := TagP × List ℕ × ℕ
def clOkP (c : Ctx) (r : ℕ) (vt : Tr ℕ) (x : ClP) : Bool := okP c r x.1 && cm vt (genP c x.1) x.2.1 0 x.2.2
def lookP (t : Tr ClP) (i : ℕ) : ℕ := (t.get (.am [], [], 3) i).2.2

structure CertP where
  vt : Tr ℕ
  ca : Tr ClP
  cr : Tr Cl
  learn : List Learn
  st : Tr ℕ
  pf : List (List ℕ)

/-- the certificate refutes "the listed data, and fewer than `r` broken facts of price 1"; `ex`: extra clauses -/
def certP (c : Ctx) (r : ℕ) (k : CertP) (ex : List (List Lit)) (xs : List (List ℕ × ℕ)) : Bool :=
  Nat.ble (Nat.add c.n 3) 13 && k.ca.all (clOkP c r k.vt) && k.cr.all (clOk c (okG c (Nat.add c.n 3)) k.vt) &&
  k.learn.all (learnOk c k.vt k.cr) && Nat.beq ex.length xs.length && (ex.zip xs).all (fun p => lcOk k.vt p.1 p.2 && p.1.all fun l => Nat.blt l.1 8192) &&
  refOk (fun h => cond (Nat.beq (Nat.mod h 4) 0) (lookP k.ca (Nat.div h 4)) (cond (Nat.beq (Nat.mod h 4) 2)
    (nd 3 (k.learn.map fun l => l.cl.2) (Nat.div h 4)) (lookL xs (Nat.div h 4)))) k.st k.pf

lemma lookP_sat {c : Ctx} {r : ℕ} {vt : Tr ℕ} {t : Tr ClP} (h : t.all (clOkP c r vt) = true)
    (hs : ∀ g, okP c r g = true → CHolds E (genP c g)) (i : ℕ) : Sat (fun i => E (vt.get 0 i)) (lookP t i) := by
  have gl : ∀ (A : ℕ → Prop) (t : Tr ClP), t.all (clOkP c r vt) = true → (∀ a : ClP, clOkP c r vt a = true → Sat A a.2.2) →
      ∀ i, Sat A (t.get (.am [], [], 3) i).2.2 := by
    intro A t h k
    induction t with
    | nil => intro i; exact sat3 _
    | node a l r h1 h2 =>
      intro i
      simp only [Tr.all, Bool.and_eq_true] at h
      unfold Tr.get
      cases Nat.ble i 1 with
      | true => exact k a h.1
      | false => cases Nat.beq (Nat.mod i 2) 0 with
        | true => exact h1 h.2.1 _
        | false => exact h2 h.2.2 _
  exact gl _ t h (fun a ha => by
    simp only [clOkP, Bool.and_eq_true] at ha
    exact (cm_bits ha.2).2 (hs _ ha.1)) i

/-- a learned fact is true (it speaks about points only, so prices do not matter): from `learn_sound` of P707 with the same proof -/
theorem learnP_sound (hw : ω * ω = 1) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {c : Ctx} {ρ : ℕ} (R : RealP ω X C P c br ρ) (h13 : c.n + 3 ≤ 13)
    {vt : Tr ℕ} {cr : Tr Cl} (hc : cr.all (clOk c (okG c (Nat.add c.n 3)) vt) = true) {l : Learn} (h : learnOk c vt cr l = true) :
    CHolds (asg ω X C P c.n) l.lits := by
  simp only [learnOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, _⟩ := h
  obtain ⟨t1, t2⟩ := inc_spec h1
  have t2 : ∀ x ∈ l.T, x < c.n + 2 := t2
  have tt : Tet (c.n + 2) l.T := ⟨t1.imp fun h => ne_of_lt h, t2, Nat.eq_of_beq_eq_true h2⟩
  by_contra hn
  unfold Learn.lits at hn
  rw [cholds_cons] at hn
  simp only [not_or] at hn
  obtain ⟨n1, n2⟩ := hn
  unfold Holds at n1
  simp only [iff_true] at n1
  rw [asg_ncd t1 fun x hx => (t2 x hx).trans_le (by omega)] at n1
  unfold NS at n1
  push Not at n1
  obtain ⟨r, hr, hr2, hs⟩ := n1
  -- the further corner `r` gets the name `n + 2`
  let Q := ext P (c.n + 2) r
  have Qi : ∀ i < c.n + 2, Q i = P i := fun i hi => by simp only [Q, ext]; exact ite_eq_right (by omega)
  have Qr : Q (c.n + 2) = r := by simp [Q, ext]
  have F : Fr X Q (c.n + 3) := by
    refine ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Qi i hi]; exact R.fr.mem i hi
      · rw [Qr]; exact hr
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Qi i hi, Qi j hj] at e; exact R.fr.inj i hi j hj e
      · rw [Qi i hi, Qr] at e; exact absurd e.symm (hr2 i hi)
      · rw [Qi j hj, Qr] at e; exact absurd e (hr2 j hj)
      · rfl
  have hE := asg_geo (ω := ω) (X := X) (C := C) (P := Q) (N := c.n + 3) (n := c.n) h13
  have hf : ∀ f ∈ c.facts, FactOk X Q (c.n + 3) f := by
    intro f hf
    have k := R.facts f hf
    have k' := k.mono (show c.n + 2 ≤ c.n + 3 by omega)
    exact ⟨k'.srt, k'.tet, k'.lt, by
      rw [im_congr (Q := P) fun i hi => Qi i (k.tet.lt i hi), im_congr (Q := P) fun i hi => Qi i (k.lt i hi)]; exact k.bey⟩
  -- the core holds, also in the new assignment
  have ha : ∀ x ∈ l.asm c.n, Holds (asg ω X C Q c.n) x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [side_iff (v := Nat.add c.n 2) (ne0 hw) hX gn F hE ⟨tt.nd, fun i hi => (t2 i hi).trans (by omega), tt.len⟩ (Nat.lt_succ_self _) fun q => absurd (t2 _ q) (lt_irrefl _)]
      have e : sd ω Q l.T (Q (Nat.add c.n 2)) = sd ω P l.T r := by
        rw [show Q (Nat.add c.n 2) = r from Qr]
        obtain ⟨a, b, c', d, e⟩ : ∃ a b c d, l.T = [a, b, c, d] := by
          match l.T, tt.len with
          | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
        rw [e] at t2 ⊢
        show ω * d5 (Q a) (Q b) (Q c') (Q d) r = _
        rw [Qi a (t2 a (by simp)), Qi b (t2 b (by simp)), Qi c' (t2 c' (by simp)), Qi d (t2 d (by simp))]; rfl
      rw [e]; exact hs
    · have lt : x.1 < 2 ^ (c.n + 2) := Nat.blt_eq.mp (List.all_eq_true.mp h3 x hx)
      have b13 : x.1 < 8192 := lt.trans_le (by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show c.n + 2 ≤ 13 by omega); simpa using this)
      have same : asg ω X C Q c.n x.1 ↔ asg ω X C P c.n x.1 := by
        unfold asg
        rw [ite_eq_left b13, ite_eq_left b13, vl_congr fun i hi => Qi i (bits_lt lt i hi)]
      have : ¬ Holds (asg ω X C P c.n) (x.1, !x.2) := fun q => n2 ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, q⟩
      unfold Holds at this ⊢
      rw [same]
      cases e : x.2 <;> simp [e] at this ⊢ <;> exact this
  refine ref_sound (A := fun i => asg ω X C Q c.n (vt.get 0 i)) (fun h => ?_) h6
  cases Nat.beq (Nat.mod h 4) 0 with
  | true => exact lookC_sat hc (fun g hg => okG_sound hw hX h5 hall gn F hE hf hg) _
  | false => exact lookL_sat (asOk_sat h4 ha) _

/-- the learned clause, with the broken facts as further variables -/
lemma learnP_sound' (hw : ω * ω = 1) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {c : Ctx} {ρ : ℕ} (R : RealP ω X C P c br ρ)
    (h13 : c.n + 3 ≤ 13) {vt : Tr ℕ} {cr : Tr Cl} (hc : cr.all (clOk c (okG c (Nat.add c.n 3)) vt) = true) {l : Learn} (h : learnOk c vt cr l = true) :
    CHolds (asgP ω X C P c.n br) l.lits := by
  obtain ⟨x, hx, q⟩ := learnP_sound hw hX h5 hall gn R h13 hc h
  refine ⟨x, hx, (holdsP ?_).mpr q⟩
  simp only [learnOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩, _⟩ := h
  obtain ⟨t1, t2⟩ := inc_spec h1
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ncd_lt t1 (fun x hx => lt_of_lt_of_le (show x < c.n + 2 from t2 x hx) (by omega)) _
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have lt : y.1 < 2 ^ (c.n + 2) := Nat.blt_eq.mp (List.all_eq_true.mp h3 y hy)
    exact lt.trans_le ((Nat.pow_le_pow_right (by norm_num) (show c.n + 2 ≤ 13 by omega)).trans (by norm_num))

/-- **A certificate that passes the check contradicts the real star** (with the extra clauses `ex`). -/
theorem refuteP (hw : ω * ω = 1) (hX : Config X) (h5 : 5 ≤ X.card) (hall : AllEdges X) (gn : Gen4 X C) {c : Ctx} {ρ : ℕ} (R : RealP ω X C P c br ρ)
    {k : CertP} {ex : List (List Lit)} {xs : List (List ℕ × ℕ)} (h : certP c ρ k ex xs = true) (hex : ∀ e ∈ ex, CHolds (asg ω X C P c.n) e) : False := by
  simp only [certP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩, h8⟩ := h
  have h13 : c.n + 3 ≤ 13 := Nat.ble_eq.mp h1
  have h6 := Nat.eq_of_beq_eq_true h6
  refine ref_sound (A := fun i => asgP ω X C P c.n br (k.vt.get 0 i)) (fun h => ?_) h8
  cases Nat.beq (Nat.mod h 4) 0 with
  | true => exact lookP_sat h2 (fun g hg => okP_sound hw hX h5 hall gn R (by omega) hg) _
  | false => cases Nat.beq (Nat.mod h 4) 2 with
    | true =>
      show Sat _ (nd 3 (k.learn.map fun l => l.cl.2) (Nat.div h 4))
      rcases nd_cases 3 (k.learn.map fun l => l.cl.2) (Nat.div h 4) with q | q
      · obtain ⟨l, hl, e⟩ := List.mem_map.mp q
        rw [← e]
        have lo := List.all_eq_true.mp h4 l hl
        have := learnP_sound' hw hX h5 hall gn R h13 h3 lo
        simp only [learnOk, Bool.and_eq_true] at lo
        exact (cm_bits lo.2).2 this
      · rw [q]; exact sat3 _
    | false =>
      refine lookL_sat (fun x hx => ?_) _
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have := List.all_eq_true.mp h7 (ex[i]'(by omega), xs[i]) (by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
      rw [Bool.and_eq_true] at this
      obtain ⟨y, hy, q⟩ := hex _ (List.getElem_mem (show i < ex.length by omega))
      have b := Nat.blt_eq.mp (List.all_eq_true.mp this.2 y hy)
      exact (cm_bits this.1).2 ⟨y, hy, (holdsP (by omega)).mpr q⟩

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.refuteP
