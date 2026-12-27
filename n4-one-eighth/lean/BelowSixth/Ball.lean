import BelowSixth.Plane

/-!
# P707, step 2, part 9: the ball between the two fans of an edge (P704, B217 section 3)
Every triangle of a tetrahedron of the ball is a fan triangle of exactly one fan or is shared with exactly one other
tetrahedron of the ball; every fan triangle lies on exactly one tetrahedron of the ball (degree > 3).
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707

variable {X : Finset V5} {p q : V5}

section translate
variable (hX : Config X) {τ : Finset V5} (hτ : τ ⊆ X) (h3 : τ.card = 3) {D : V5 → V5 → ℝ} (P : Pl X τ D) {y : V5} (hy : y ∈ X)
  (hy' : y ∉ τ)
include hX hτ h3 P hy hy'

lemma hole_pl {v : V5} : insert y τ ∈ hole X v ↔ v ∈ X ∧ v ∉ τ ∧ v ≠ y ∧
    ∀ x ∈ X, x ∉ τ → x ≠ y → x ≠ v → D y x * D y v < 0 := by
  rw [mem_hole_iff hX]
  constructor
  · rintro ⟨_, _, h1, h2, h3⟩
    rw [mem_insert, not_or] at h2
    exact ⟨h1, h2.2, h2.1, fun x hx a b c => (P.sgn y hy hy' x hx a b v).mp (h3 x hx (by rw [mem_insert, not_or]; exact ⟨b, a⟩) c)⟩
  · rintro ⟨h1, h2, h4, h5⟩
    refine ⟨insert_subset hy hτ, by rw [card_insert_of_notMem hy', h3], h1, by rw [mem_insert, not_or]; exact ⟨h4, h2⟩, ?_⟩
    intro x hx a c
    rw [mem_insert, not_or] at a
    exact (P.sgn y hy hy' x hx a.2 a.1 v).mpr (h5 x hx a.2 a.1 c)

lemma ball_pl : insert y τ ∈ ball X p q ↔ p ∈ X ∧ p ∉ τ ∧ p ≠ y ∧ q ∈ X ∧ q ∉ τ ∧ q ≠ y ∧ 0 < D y q * D y p ∧
    ∀ x ∈ X, x ∉ τ → x ≠ y → x ≠ p → x ≠ q → D y x * D y p < 0 := by
  rw [mem_ball_iff hX]
  constructor
  · rintro ⟨_, _, h1, h2, h4, h5, h6, h7⟩
    rw [mem_insert, not_or] at h2 h5
    exact ⟨h1, h2.2, h2.1, h4, h5.2, h5.1, (P.sg y hy hy' q h4 h5.2 h5.1 p).mp h6, fun x hx a b c d =>
      (P.sgn y hy hy' x hx a b p).mp (h7 x hx (by rw [mem_insert, not_or]; exact ⟨b, a⟩) c d)⟩
  · rintro ⟨h1, h2, h2', h4, h5, h5', h6, h7⟩
    refine ⟨insert_subset hy hτ, by rw [card_insert_of_notMem hy', h3], h1, by rw [mem_insert, not_or]; exact ⟨h2', h2⟩, h4,
      by rw [mem_insert, not_or]; exact ⟨h5', h5⟩, (P.sg y hy hy' q h4 h5 h5' p).mpr h6, ?_⟩
    intro x hx a c d
    rw [mem_insert, not_or] at a
    exact (P.sgn y hy hy' x hx a.2 a.1 p).mpr (h7 x hx a.2 a.1 c d)

lemma tets_pl (h5 : 5 ≤ X.card) : insert y τ ∈ tets X ↔ ∀ x ∈ X, x ∉ τ → x ≠ y → ∀ x' ∈ X, x' ∉ τ → x' ≠ y →
    0 < D y x * D y x' := by
  rw [mem_tets_iff hX h5]
  constructor
  · rintro ⟨_, _, h⟩ x hx a b x' hx' a' b'
    exact (P.sg y hy hy' x hx a b x').mp (h x hx (by rw [mem_insert, not_or]; exact ⟨b, a⟩) x' hx'
      (by rw [mem_insert, not_or]; exact ⟨b', a'⟩))
  · intro h
    refine ⟨insert_subset hy hτ, by rw [card_insert_of_notMem hy', h3], fun x hx a x' hx' a' => ?_⟩
    rw [mem_insert, not_or] at a a'
    exact (P.sg y hy hy' x hx a.2 a.1 x').mpr (h x hx a.2 a.1 x' hx' a'.2 a'.1)

end translate

lemma same_sign {a b c : ℝ} (h1 : a * c < 0) (h2 : b * c < 0) : 0 < a * b := by
  rcases mul_neg_iff.mp h1 with ⟨x, y⟩ | ⟨x, y⟩
  · exact mul_pos x ((mul_neg_iff.mp h2).elim (fun h => h.1) fun h => absurd h.2 y.not_gt)
  · exact mul_pos_of_neg_of_neg x ((mul_neg_iff.mp h2).elim (fun h => absurd h.2 y.not_gt) fun h => h.1)

/-- **One triangle of a tetrahedron of the ball.** -/
lemma face_cases (hX : Config X) (h8 : 8 ≤ X.card) (hpq : p ≠ q) {τ : Finset V5} (h3 : τ.card = 3) {a : V5} (ha : a ∉ τ)
    (hS : insert a τ ∈ ball X p q) :
    ((∃ b ∉ τ, b ≠ a ∧ insert b τ ∈ ball X p q ∧ ∀ c ∉ τ, insert c τ ∈ ball X p q → c = a ∨ c = b) ∧
        insert q τ ∉ hole X p ∧ insert p τ ∉ hole X q) ∨
      (insert q τ ∈ hole X p ∧ insert p τ ∉ hole X q ∧ ∀ c ∉ τ, insert c τ ∈ ball X p q → c = a) ∨
      (insert p τ ∈ hole X q ∧ insert q τ ∉ hole X p ∧ ∀ c ∉ τ, insert c τ ∈ ball X p q → c = a) := by
  classical
  obtain ⟨s1, s2, hp, hpS, hq, hqS, _, _⟩ := (mem_ball_iff hX).mp hS
  have hτ : τ ⊆ X := (subset_insert _ _).trans s1
  have haX := s1 (mem_insert_self _ _)
  rw [mem_insert, not_or] at hpS hqS
  obtain ⟨D0, P0⟩ := exists_plane hX hτ h3
  -- choose the direction of the plane
  obtain ⟨D, P, dp⟩ : ∃ D, Pl X τ D ∧ 0 < D a p := by
    rcases lt_or_gt_of_ne (P0.ne a haX ha p hp hpS.2 (Ne.symm hpS.1)) with h | h
    · exact ⟨_, P0.neg, neg_pos.mpr h⟩
    · exact ⟨D0, P0, h⟩
  obtain ⟨_, _, _, _, _, _, b1, b2⟩ := (ball_pl hX hτ h3 P haX ha).mp hS
  have dq : 0 < D a q := (pos_iff_pos_of_mul_pos b1).mpr dp
  have dx : ∀ x ∈ X, x ∉ τ → x ≠ a → x ≠ p → x ≠ q → D a x < 0 := fun x hx a1 a2 a3 a4 => by
    have := b2 x hx a1 a2 a3 a4
    rw [mul_comm] at this; exact (mneg dp).mp this
  -- the other tetrahedron on `τ` in the shape without `p` and `q`
  set Y := (X.erase p).erase q with hY
  have hYX : Y ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
  have hYc : Y.card = X.card - 2 := by
    rw [hY, card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq⟩), card_erase_of_mem hp]; omega
  have hY5 : 5 ≤ Y.card := by omega
  have hXY := hX.mono hYX
  have mY : ∀ {x}, x ∈ Y ↔ x ≠ q ∧ x ≠ p ∧ x ∈ X := by intro x; rw [hY, mem_erase, mem_erase]
  have aY : a ∈ Y := mY.mpr ⟨Ne.symm hqS.1, Ne.symm hpS.1, haX⟩
  have τY : τ ⊆ Y := fun x hx => mY.mpr ⟨fun e => hqS.2 (e ▸ hx), fun e => hpS.2 (e ▸ hx), hτ hx⟩
  have PY : Pl Y τ D := ⟨P.anti, fun x hx a y hy b => P.ne x (hYX hx) a y (hYX hy) b,
    fun a b hb hb' c hc hc' => P.gp a b (hYX hb) hb' c (hYX hc) hc', fun y hy hy' x hx => P.sg y (hYX hy) hy' x (hYX hx),
    fun y hy hy' x hx => P.sgn y (hYX hy) hy' x (hYX hx)⟩
  have ft : IsFacet Y (insert a τ) := by
    rw [← mem_tets, tets_pl hXY τY h3 PY aY ha hY5]
    intro x hx a1 a2 x' hx' a1' a2'
    obtain ⟨c1, c2, c3⟩ := mY.mp hx
    obtain ⟨c1', c2', c3'⟩ := mY.mp hx'
    exact mul_pos_of_neg_of_neg (dx x c3 a1 a2 c2 c1) (dx x' c3' a1' a2' c2' c1')
  obtain ⟨t', t1, t2, t3, t4⟩ := exists_across hXY hY5 ft (mem_insert_self a τ)
  rw [erase_insert ha] at t2
  obtain ⟨b, hbt, hbτ⟩ : ∃ b ∈ t', b ∉ τ := by
    by_contra! hh
    have := card_le_card hh; rw [t1.2.1, h3] at this; omega
  have ht' : t' = insert b τ := by
    symm; apply eq_of_subset_of_card_le (insert_subset hbt t2); rw [t1.2.1, card_insert_of_notMem hbτ, h3]
  have hba : b ≠ a := fun e => t4 (e ▸ hbt)
  have bY : b ∈ Y := t1.1 hbt
  obtain ⟨bq, bp, bX⟩ := mY.mp bY
  have tb := (tets_pl hXY τY h3 PY bY hbτ hY5).mp (mem_tets.mpr (ht' ▸ t1))
  have dba : 0 < D b a := by rw [P.anti]; linarith [dx b bX hbτ hba bp bq]
  have dbx : ∀ x ∈ X, x ∉ τ → x ≠ b → x ≠ p → x ≠ q → 0 < D b x := fun x hx a1 a2 a3 a4 =>
    (mpos dba).mp (tb a aY ha hba.symm x (mY.mpr ⟨a4, a3, hx⟩) a1 a2)
  -- a further tetrahedron of the ball on `τ` is one of the two
  have two : ∀ c ∉ τ, insert c τ ∈ ball X p q → c = a ∨ c = b := by
    intro c hc h
    obtain ⟨u1, _, _, u2, _, u3, _, _⟩ := (mem_ball_iff hX).mp h
    have hcX := u1 (mem_insert_self _ _)
    rw [mem_insert, not_or] at u2 u3
    obtain ⟨_, _, _, _, _, _, v1, v2⟩ := (ball_pl hX hτ h3 P hcX hc).mp h
    by_contra! hh
    have e1 := v2 a haX ha (Ne.symm hh.1) (Ne.symm hpS.1) (Ne.symm hqS.1)
    have e2 := v2 b bX hbτ (Ne.symm hh.2) bp bq
    have e3 := same_sign e1 e2
    have f1 : 0 < D c a := by rw [P.anti]; linarith [dx c hcX hc hh.1 (Ne.symm u2.1) (Ne.symm u3.1)]
    have f2 : D c b < 0 := by rw [P.anti]; linarith [dbx c hcX hc hh.2 (Ne.symm u2.1) (Ne.symm u3.1)]
    nlinarith
  have bball : insert b τ ∈ ball X p q ↔ D b p < 0 ∧ D b q < 0 := by
    rw [ball_pl hX hτ h3 P bX hbτ]
    constructor
    · rintro ⟨_, _, _, _, _, _, v1, v2⟩
      have := (mneg dba).mp (v2 a haX ha hba.symm (Ne.symm hpS.1) (Ne.symm hqS.1))
      exact ⟨this, by rw [mul_comm] at v1; nlinarith [(mposn this).mp v1]⟩
    · rintro ⟨v1, v2⟩
      exact ⟨hp, hpS.2, Ne.symm bp, hq, hqS.2, Ne.symm bq, mul_pos_of_neg_of_neg v2 v1, fun x hx a1 a2 a3 a4 =>
        mul_neg_of_pos_of_neg (dbx x hx a1 a2 a3 a4) v1⟩
  -- signs at `p` and at `q`
  have np := P.ne b bX hbτ p hp hpS.2 bp
  have nq := P.ne b bX hbτ q hq hqS.2 bq
  have dab : D a b < 0 := dx b bX hbτ hba bp bq
  have dpa : D p a < 0 := by rw [P.anti]; linarith
  have dqa : D q a < 0 := by rw [P.anti]; linarith
  have gen : ∀ r ∈ X, r ∉ τ → r ≠ a → r ≠ b → 0 < D a r → 0 < D b r → ∀ x ∈ X, x ∉ τ → x ≠ p → x ≠ q → D r x < 0 := by
    intro r hr r1 r2 r3 r4 r5 x hx x1 x2 x3
    by_cases e1 : x = a
    · rw [e1, P.anti]; linarith
    by_cases e2 : x = b
    · rw [e2, P.anti]; linarith
    have g := P.gp a b bX hbτ r hr r1 r3.symm x
    have h1 := dx x hx x1 e1 x2 x3
    have h2 := dbx x hx x1 e2 x2 x3
    by_contra hh
    nlinarith [mul_pos r4 h2, mul_neg_of_neg_of_pos h1 r5, mul_nonneg (neg_nonneg.mpr dab.le) (not_lt.mp hh)]
  have nP : D b q < 0 → insert q τ ∉ hole X p := by
    intro h hh
    obtain ⟨_, _, _, v⟩ := (hole_pl hX hτ h3 P hq hqS.2).mp hh
    have e := same_sign (v a haX ha (Ne.symm hqS.1) (Ne.symm hpS.1)) (v b bX hbτ bq bp)
    have : 0 < D q b := by rw [P.anti]; linarith
    nlinarith
  have nQ : D b p < 0 → insert p τ ∉ hole X q := by
    intro h hh
    obtain ⟨_, _, _, v⟩ := (hole_pl hX hτ h3 P hp hpS.2).mp hh
    have e := same_sign (v a haX ha (Ne.symm hpS.1) (Ne.symm hqS.1)) (v b bX hbτ bp bq)
    have : 0 < D p b := by rw [P.anti]; linarith
    nlinarith
  have uniq : ¬ (D b p < 0 ∧ D b q < 0) → ∀ c ∉ τ, insert c τ ∈ ball X p q → c = a := fun h c hc hh =>
    (two c hc hh).resolve_right fun e => h (bball.mp (e ▸ hh))
  have ndpq := P.ne p hp hpS.2 q hq hqS.2 hpq
  have mP : 0 < D b q → 0 < D q p → insert q τ ∈ hole X p := fun h1 h2 =>
    (hole_pl hX hτ h3 P hq hqS.2).mpr ⟨hp, hpS.2, hpq, fun x hx a1 a2 a3 =>
      mul_neg_of_neg_of_pos (gen q hq hqS.2 hqS.1 bq.symm dq h1 x hx a1 a3 a2) h2⟩
  have mQ : 0 < D b p → 0 < D p q → insert p τ ∈ hole X q := fun h1 h2 =>
    (hole_pl hX hτ h3 P hp hpS.2).mpr ⟨hq, hqS.2, hpq.symm, fun x hx a1 a2 a3 =>
      mul_neg_of_neg_of_pos (gen p hp hpS.2 hpS.1 bp.symm dp h1 x hx a1 a2 a3) h2⟩
  have g := P.gp a b bX hbτ p hp hpS.2 bp q
  rcases lt_or_gt_of_ne np with h1 | h1 <;> rcases lt_or_gt_of_ne nq with h2 | h2
  · exact Or.inl ⟨⟨b, hbτ, hba, bball.mpr ⟨h1, h2⟩, two⟩, nP h2, nQ h1⟩
  · -- only `p` beyond `b + τ`
    have : 0 < D q p := by
      rw [P.anti]
      by_contra hh
      nlinarith [mul_pos dp h2, mul_neg_of_pos_of_neg dq h1, mul_nonneg (neg_nonneg.mpr dab.le) (show 0 ≤ D p q by linarith)]
    exact Or.inr (Or.inl ⟨mP h2 this, nQ h1, uniq fun h => h.2.not_gt h2⟩)
  · have : 0 < D p q := by
      by_contra hh
      nlinarith [mul_neg_of_pos_of_neg dp h2, mul_pos dq h1, mul_nonneg (neg_nonneg.mpr dab.le) (neg_nonneg.mpr (not_lt.mp hh))]
    exact Or.inr (Or.inr ⟨mQ h1 this, nP h2, uniq fun h => h.1.not_gt h1⟩)
  · rcases lt_or_gt_of_ne ndpq with h | h
    · have h' : 0 < D q p := by rw [P.anti]; linarith
      refine Or.inr (Or.inl ⟨mP h2 h', fun hh => ?_, uniq fun h => h.1.not_gt h1⟩)
      obtain ⟨_, _, _, v⟩ := (hole_pl hX hτ h3 P hp hpS.2).mp hh
      have := v a haX ha (Ne.symm hpS.1) (Ne.symm hqS.1)
      nlinarith
    · have h' : D q p < 0 := by rw [P.anti]; linarith
      refine Or.inr (Or.inr ⟨mQ h1 h, fun hh => ?_, uniq fun h => h.1.not_gt h1⟩)
      obtain ⟨_, _, _, v⟩ := (hole_pl hX hτ h3 P hq hqS.2).mp hh
      have := v a haX ha (Ne.symm hqS.1) (Ne.symm hpS.1)
      nlinarith

end Shapes.P707
