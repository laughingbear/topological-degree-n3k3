import Priced.SignP

/-!
# P881, (P-price): from a pattern in a real star to the priced sign model
`price_of`: if a pattern with a certificate for the price `r` occurs on a connected part `O` with clean border triangles, then
the damage on `O` is at least `r`.
-/
open Finset TwoPolygons
set_option maxRecDepth 4000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q : V5} {ω : ℝ} {φ : ℕ → V5} {O : Finset (Finset V5)}

/-! ## Clean triangles and facts of price 3 on the part `O` -/

lemma CleanOn.symm (h : CleanOn X C p q O) : CleanOn X C q p O := fun S hS a ha => ⟨(h S hS a ha).2, (h S hS a ha).1⟩

/-- a tetrahedron of the ball whose corners are corners of `O` lies in `O` -/
lemma mem_of_corners (s : Star X C p q) (hO : O ⊆ ball X p q) (cO : Conn O) (nO : O.Nonempty) {S : Finset V5} (hS : S ∈ ball X p q)
    (h : S ⊆ O.biUnion id) : S ∈ O := by
  classical
  obtain ⟨b1, b2⟩ := ball_corners s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg
  have c4 := (ball4 s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg hS).1
  have hr : S ⊆ ring' X p q := by rw [← b1]; exact fun x hx => mem_biUnion.mpr ⟨S, hS, hx⟩
  have l := place_spec ((star_lemma4 s hr (by omega)).2 (by omega))
  have e := l.2 {S} (singleton_subset_iff.mpr hS) (singleton_nonempty _)
    (fun U hU nU _ => by
      rcases subset_singleton_iff.mp hU with h | h
      · rw [h] at nU; exact absurd nU (by simp)
      · exact h) (by simp)
  rw [mem_singleton] at e
  rw [← e]; exact l.2 O hO nO cO h

/-- a fan triangle whose corners are corners of `O` is a border triangle of `O`, so it is clean -/
lemma clean_of_corners (s : Star X C p q) (hO : O ⊆ ball X p q) (cO : Conn O) (nO : O.Nonempty) (hC : CleanOn X C p q O) {T : Finset V5}
    (hT : T ∈ fan X p q) (h : T.erase q ⊆ O.biUnion id) : Clean X C p T := by
  classical
  obtain ⟨b1, b2⟩ := ball_corners s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg
  have tr := ball_tree s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg
  obtain ⟨t1, t2⟩ := mem_fan.mp hT
  have hh := hole_facts t1
  have h3 : (T.erase q).card = 3 := by rw [card_erase_of_mem t2, hh.2.2.1]
  have hF : FanTri X p q (T.erase q) := Or.inl ⟨notMem_erase _ _, by rw [insert_erase t2]; exact t1⟩
  obtain ⟨S0, s1, s2⟩ : ∃ S ∈ ball X p q, T.erase q ⊆ S := by
    obtain ⟨a, _, h⟩ := fan_cov s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg h3 hF
    exact ⟨_, h, subset_insert _ _⟩
  let Sc : V5 → Finset (Finset V5) := fun x => (ball X p q).filter fun S => x ∈ S
  have inB : ∀ x ∈ T.erase q, x ∈ (ball X p q).biUnion id := fun x hx => mem_biUnion.mpr ⟨S0, s1, s2 hx⟩
  obtain ⟨S, h1, h2⟩ := helly tr ((T.erase q).image Sc)
    (fun A h => by obtain ⟨x, hx, rfl⟩ := mem_image.mp h; exact ⟨filter_subset _ _, b2 x (inB x hx)⟩)
    (fun A h A' h' => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h; obtain ⟨y, hy, rfl⟩ := mem_image.mp h'
      exact ⟨S0, mem_inter.mpr ⟨mem_filter.mpr ⟨s1, s2 hx⟩, mem_filter.mpr ⟨s1, s2 hy⟩⟩⟩)
    O hO cO nO (fun A h' => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
      obtain ⟨S, u1, u2⟩ := mem_biUnion.mp (h hx)
      exact ⟨S, mem_inter.mpr ⟨u1, mem_filter.mpr ⟨hO u1, u2⟩⟩⟩)
  have sub : T.erase q ⊆ S := fun x hx => (mem_filter.mp (h2 _ (mem_image_of_mem _ hx))).2
  obtain ⟨a, a1, a2, a3⟩ := ex_cap h3 (tr.c4 S (hO h1)) sub
  have e : insert q (S.erase a) = T := by rw [← a3, erase_insert a1, insert_erase t2]
  have := (hC S h1 a a2).1
  rw [e] at this
  exact this hT

lemma clean_pat {T : Finset V5} (h : Clean X C p T) : Pat C p T := h.imp id fun ⟨x, hx, k, _⟩ => ⟨x, hx, k⟩

/-- a surface face at `p` of a clean pair `(p,T)` is positive -/
lemma clean_face (hX : Config X) {T : Finset V5} (hT : T ∈ hole X p) (h : Clean X C p T) {y : V5} (hy : y ∈ T)
    (hf : IsFacet X (insert p (T.erase y))) : ∀ x ∈ X \ insert p (T.erase y), Pos C (insert p (T.erase y)) x := by
  classical
  have hh := hole_facts hT
  have pT : p ∉ T := hh.1
  have ne : y ≠ p := fun e => pT (e ▸ hy)
  have e : (insert p T).erase y = insert p (T.erase y) := erase_insert_of_ne ne.symm
  have py : Pos C (insert p (T.erase y)) y := by
    have m : y ∈ posSet C (insert p T) := by
      rcases h with h | ⟨x, hx, h, h'⟩
      · unfold Pat5 at h; rw [h]; exact mem_insert_of_mem hy
      · by_cases k : y = x
        · unfold Pat1 at h; rw [h, k]; exact mem_singleton_self _
        · exact absurd hf (h' y hy k)
    unfold posSet at m
    have := (mem_filter.mp m).2
    rwa [e] at this
  have c4 := hf.2.1
  have yn : y ∉ insert p (T.erase y) := by simp [ne]
  have yX : y ∈ X := (mem_hole.mp hT).1 hy
  intro x hx
  obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
  rw [pos_iff c4] at py ⊢
  exact (posT_iff hX hf yX yn).mpr py x x1 x2

/-! ## The broken facts of price 1 -/

/-- the fact (`S` without corner `k`, corner `k`) is a broken fact F1 or F3 of the star -/
def Brk (X : Finset V5) (C : V5 → V4) (P : ℕ → V5) (n : ℕ) (S : List ℕ) (k : ℕ) : Prop :=
  Five (n + 2) S ∧ k < 5 ∧ 2 ≤ nt S k ∧
    ((¬ (0 ∈ dropAt S k ↔ 1 ∈ dropAt S k) ∧ Beyond X (im P (dropAt S k)) {P (nt S k)} ∧ ¬ Pat C (P (nt S k)) (im P (dropAt S k))) ∨
     (0 ∉ dropAt S k ∧ 1 ∉ dropAt S k ∧ Beyond X (im P (dropAt S k)) {P 0, P 1, P (nt S k)} ∧ EvenP C (im P (dropAt S k)) (P (nt S k))))

section
variable {n : ℕ} {P : ℕ → V5} (s : Star X C (P 0) (P 1)) (hO : O ⊆ ball X (P 0) (P 1)) (cO : Conn O) (nO : O.Nonempty)
  (hC : CleanOn X C (P 0) (P 1) O) (F : Fr X P (n + 2)) (hc : ∀ i, 2 ≤ i → i < n + 2 → P i ∈ O.biUnion id)
include s hO cO nO F hc

omit cO nO F hc in
lemma corner_ring : O.biUnion id ⊆ ring' X (P 0) (P 1) := by
  classical
  obtain ⟨b1, _⟩ := ball_corners s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg
  rw [← b1]; exact biUnion_subset_biUnion_of_subset_left _ hO

omit s hO cO nO in
lemma im_corner {T : List ℕ} (t : ∀ i ∈ T, i < n + 2) {a : ℕ} (ha : a < 2) (h : ∀ i ∈ T, i < 2 → i = a) : (im P T).erase (P a) ⊆ O.biUnion id := by
  intro x hx
  obtain ⟨x1, x2⟩ := mem_erase.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_im.mp x2
  refine hc i ?_ (t i hi)
  by_contra k
  exact x1 (by rw [h i hi (by omega)])

omit s hO cO nO F in
lemma im_corner' {T : List ℕ} (t : ∀ i ∈ T, i < n + 2) (h0 : 0 ∉ T) (h1 : 1 ∉ T) : im P T ⊆ O.biUnion id := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_im.mp hx
  refine hc i ?_ (t i hi)
  by_contra k
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  exacts [h0 hi, h1 hi]

omit s hO cO nO F hc in
lemma one_or {a b : Prop} (h : ¬ (a ↔ b)) : ((a ∧ ¬ b) ∨ (b ∧ ¬ a)) ∨ (¬ a ∧ ¬ b) := by tauto

open Classical in
/-- **The broken facts of price 1 are counted by the damage.** -/
lemma brk_card (K : Finset ℕ) (hK : ∀ x ∈ K, 32768 ≤ x ∧ Brk X C P n (decS x) (decK x)) : K.card ≤ ∑ S ∈ O, dmg X C (P 0) (P 1) S := by
  refine le_trans ?_ (dmg_ge s hO cO nO)
  unfold inside
  let T : ℕ → List ℕ := fun x => dropAt (decS x) (decK x)
  let v : ℕ → ℕ := fun x => nt (decS x) (decK x)
  let f : ℕ → (Σ _ : V5, Finset V5) := fun x => ⟨P (v x), im P (T x)⟩
  have ring := corner_ring s hO
  -- different codes, different facts
  have inj : ∀ x ∈ K, ∀ y ∈ K, f x = f y → x = y := by
    intro x hx y hy e
    obtain ⟨x0, x1, x2, x3, _⟩ := hK x hx
    obtain ⟨y0, y1, y2, y3, _⟩ := hK y hy
    have e1 : P (v x) = P (v y) := congrArg Sigma.fst e
    have e2 : im P (T x) = im P (T y) := by injection e
    have vx := x1.lt _ (nt_mem (show decK x < (decS x).length by rw [x1.len]; exact x2))
    have vy := y1.lt _ (nt_mem (show decK y < (decS y).length by rw [y1.len]; exact y2))
    have ev : v x = v y := F.inj _ vx _ vy e1
    have eS : decS x = decS y := by
      have mem : ∀ i, i ∈ decS x ↔ i ∈ decS y := by
        intro i
        rw [mem_split x1 x2, mem_split y1 y2]
        have a : i ∈ T x ↔ i ∈ T y := by
          constructor
          · intro h
            have b := (x1.tet x2).1.lt i h
            rwa [← im_mem F (x1.tet x2).1.lt b, e2, im_mem F (y1.tet y2).1.lt b] at h
          · intro h
            have b := (y1.tet y2).1.lt i h
            rwa [← im_mem F (y1.tet y2).1.lt b, ← e2, im_mem F (x1.tet x2).1.lt b] at h
        exact or_congr (by rw [show nt (decS x) (decK x) = nt (decS y) (decK y) from ev]) a
      exact ((List.perm_ext_iff_of_nodup x1.nd y1.nd).mpr mem).eq_of_pairwise (fun a b _ _ h h' => absurd h (by omega)) x1.srt y1.srt
    have ek : decK x = decK y := nt_five_inj F x1 x2 y2 (by rw [show P (nt (decS x) (decK x)) = P (nt (decS y) (decK y)) from e1, eS])
    have h8 : (x - 32768) / 8 = (y - 32768) / 8 := by
      have := congrArg (fun l : List ℕ => (l.map fun i => 2 ^ i).sum) eS
      simpa [decS] using this
    have : (x - 32768) % 8 = (y - 32768) % 8 := ek
    omega
  -- three kinds
  let K0 := K.filter fun x => 0 ∈ T x ∧ 1 ∉ T x
  let K1 := K.filter fun x => 1 ∈ T x ∧ 0 ∉ T x
  let K2 := K.filter fun x => 0 ∉ T x ∧ 1 ∉ T x
  have cov : K ⊆ (K0 ∪ K1) ∪ K2 := by
    intro x hx
    obtain ⟨_, _, _, _, h⟩ := hK x hx
    simp only [mem_union, K0, K1, K2, mem_filter, hx, true_and]
    rcases h with ⟨h, _⟩ | ⟨h, h', _⟩
    · exact one_or h
    · exact Or.inr ⟨h, h'⟩
  have ends : ∀ a b : ℕ, (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) → ∀ x ∈ K, a ∈ T x → b ∉ T x →
      f x ∈ (F1 X C (P a) (P b)).filter fun x => insert x.1 (x.2.erase (P a)) ⊆ O.biUnion id := by
    intro a b hab x hx ha hb
    obtain ⟨_, x1, x2, x3, h⟩ := hK x hx
    have t := (x1.tet x2).1
    have a2 : a < 2 := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have b2 : b < 2 := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have vN := x1.lt _ (nt_mem (show decK x < (decS x).length by rw [x1.len]; exact x2))
    obtain ⟨h1, h2⟩ : Beyond X (im P (T x)) {P (v x)} ∧ ¬ Pat C (P (v x)) (im P (T x)) := by
      rcases h with ⟨_, h1, h2⟩ | ⟨h0, h1, _⟩
      · exact ⟨h1, h2⟩
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [absurd ha h0, absurd ha h1]
    have sub : insert (P (v x)) ((im P (T x)).erase (P a)) ⊆ O.biUnion id := by
      refine insert_subset (hc _ x3 vN) (im_corner F hc t.lt a2 fun i hi h2 => ?_)
      have : i ≠ b := fun e => hb (e ▸ hi)
      omega
    have rc : ring' X (P a) (P b) = ring' X (P 0) (P 1) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, ring_comm _ _]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨F.mem _ vN, mem_hole.mpr h1⟩, h2, ?_, ?_, ?_, ?_⟩, sub⟩
    · exact (im_mem F t.lt (by omega)).mpr ha
    · exact fun k => hb ((im_mem F t.lt (by omega)).mp k)
    · intro e
      have : b = v x := F.inj b (by omega) _ vN e
      have : v x = nt (decS x) (decK x) := rfl
      omega
    · rw [rc]; exact sub.trans ring
  have c0 : K0.card ≤ ((F1 X C (P 0) (P 1)).filter fun x => insert x.1 (x.2.erase (P 0)) ⊆ O.biUnion id).card :=
    card_le_card_of_injOn f (fun x hx => by obtain ⟨h, h1, h2⟩ := mem_filter.mp hx; exact ends 0 1 (Or.inl ⟨rfl, rfl⟩) x h h1 h2)
      fun x hx y hy e => inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 e
  have c1 : K1.card ≤ ((F1 X C (P 1) (P 0)).filter fun x => insert x.1 (x.2.erase (P 1)) ⊆ O.biUnion id).card :=
    card_le_card_of_injOn f (fun x hx => by obtain ⟨h, h1, h2⟩ := mem_filter.mp hx; exact ends 1 0 (Or.inr ⟨rfl, rfl⟩) x h h1 h2)
      fun x hx y hy e => inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 e
  have c2 : K2.card ≤ ((F3 X C (P 0) (P 1)).filter fun x => insert x.1 x.2 ⊆ O.biUnion id).card := by
    refine card_le_card_of_injOn f (fun x hx => ?_) fun x hx y hy e => inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 e
    obtain ⟨h, h0, h1⟩ := mem_filter.mp hx
    obtain ⟨_, x1, x2, x3, h⟩ := hK x h
    have t := (x1.tet x2).1
    have vN := x1.lt _ (nt_mem (show decK x < (decS x).length by rw [x1.len]; exact x2))
    rcases h with ⟨h, _⟩ | ⟨_, _, h2, h3⟩
    · exact absurd (iff_of_false h0 h1) h
    · have sub : insert (P (v x)) (im P (T x)) ⊆ O.biUnion id := insert_subset (hc _ x3 vN) (im_corner' hc t.lt h0 h1)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨F.mem _ vN, mem_powersetCard.mpr ⟨h2.1, h2.2.1⟩⟩, sub.trans ring,
        fun k => nt_notMem x1 x2 ((im_mem F t.lt vN).mp k), h2, h3⟩, sub⟩
  have := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  omega

include hC in
/-- the facts that may be used hold, if the damage on `O` is less than 3 -/
lemma pright (h3 : ∑ S ∈ O, dmg X C (P 0) (P 1) S < 3) {free : List (List ℕ)}
    (hf : ∀ T ∈ free, IsFacet X (im P T) → ∀ x ∈ X \ im P T, Pos C (im P T) x) : PRight X C P n free (Brk X C P n) := by
  classical
  have g := dmg_ge s hO cO nO
  unfold inside at g
  have hX := s.hX
  have ring := corner_ring s hO
  have two' : ∀ T : List ℕ, Tet (n + 2) T → 0 ∉ T → 1 ∉ T → Beyond X (im P T) {P 0, P 1} → ¬ EvenP C (im P T) (P 0) ∧ ¬ EvenP C (im P T) (P 1) := by
    intro T t h0 h1 hb
    have m := mem_of_corners s hO cO nO (mem_ball.mpr hb) (im_corner' hc t.lt h0 h1)
    constructor <;> intro k
    · have : 0 < (O.filter fun S => EvenP C S (P 0)).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨m, k⟩⟩; omega
    · have : 0 < (O.filter fun S => EvenP C S (P 1)).card := card_pos.mpr ⟨_, mem_filter.mpr ⟨m, k⟩⟩; omega
  refine ⟨fun S k h hk hne hb => ?_, fun S k h hk h0 h1 v2 hb => ?_, fun S k h hk h0 h1 v2 hb => ?_, fun T ts t he hfr hb => ?_⟩
  · -- fan triangles and F1
    obtain ⟨t, _⟩ := h.tet hk
    by_cases v2 : 2 ≤ nt S k
    · by_cases r : Pat C (P (nt S k)) (im P (dropAt S k))
      · exact Or.inl r
      · exact Or.inr ⟨v2, h, hk, v2, Or.inl ⟨hne, hb, r⟩⟩
    · left
      have vT := nt_notMem h hk
      have v2 : nt S k = 0 ∨ nt S k = 1 := by omega
      rcases v2 with e | e <;> rw [e] at hb vT ⊢
      · have h1 : 1 ∈ dropAt S k := by tauto
        exact clean_pat (clean_of_corners s hO cO nO hC (mem_fan.mpr ⟨mem_hole.mpr hb, (im_mem F t.lt (by omega)).mpr h1⟩)
          (im_corner F hc t.lt (by omega) fun i hi h2 => by
            have : i ≠ 0 := fun e => vT (e ▸ hi)
            omega))
      · have h0 : 0 ∈ dropAt S k := by tauto
        exact clean_pat (clean_of_corners s.symm (by rw [ball_comm]; exact hO) cO nO hC.symm (mem_fan.mpr ⟨mem_hole.mpr hb, (im_mem F t.lt (by omega)).mpr h0⟩)
          (im_corner F hc t.lt (by omega) fun i hi h2 => by
            have : i ≠ 1 := fun e => vT (e ▸ hi)
            omega))
  · have r := two' _ (h.tet hk).1 h0 h1 hb
    have : nt S k = 0 ∨ nt S k = 1 := by omega
    rcases this with e | e <;> rw [e]
    exacts [r.1, r.2]
  · by_cases r : EvenP C (im P (dropAt S k)) (P (nt S k))
    · exact Or.inr ⟨h, hk, v2, Or.inr ⟨h0, h1, hb, r⟩⟩
    · exact Or.inl r
  · -- surface tetrahedra
    have fac : IsFacet X (im P T) := by
      obtain ⟨b1, b2, _, y, y0, _, y2⟩ := hb
      exact ⟨b1, b2, y, y0, fun x hx hxT => y2 x hx hxT (by simp)⟩
    have c4 := hb.2.1
    by_cases both : 0 ∈ T ∧ 1 ∈ T
    · exact hf T (hfr both.1 both.2) fac
    · have pt : PosT X C (im P T) := by
        by_contra np
        have mk : ∀ a b : ℕ, (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) → a ∈ T → b ∉ T →
            0 < ((F0 X C (P a) (P b)).filter fun T => T.erase (P a) ⊆ O.biUnion id).card := by
          intro a b hab ha hb
          have sub := im_corner F hc t.lt (a := a) (by omega) fun i hi h2 => by
            have : i ≠ b := fun e => hb (e ▸ hi)
            omega
          have rc : ring' X (P a) (P b) = ring' X (P 0) (P 1) := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [rfl, ring_comm _ _]
          exact card_pos.mpr ⟨im P T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_tets.mpr fac, np, (im_mem F t.lt (by omega)).mpr ha,
            fun k => hb ((im_mem F t.lt (by omega)).mp k), by rw [rc]; exact sub.trans ring⟩, sub⟩⟩
        by_cases h0 : 0 ∈ T
        · have := mk 0 1 (Or.inl ⟨rfl, rfl⟩) h0 (fun h => both ⟨h0, h⟩); omega
        · have := mk 1 0 (Or.inr ⟨rfl, rfl⟩) (by tauto) h0; omega
      intro x hx
      obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
      exact (pos_iff c4 x).mpr (pt x x1 x2)
end

/-! ## Patterns -/

section
variable (hX : Config X) {o : Obj} (ho : okObj o = true) (O' : Occ ω X C p q φ o) (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q)
include hX ho O' hp hq hpq

/-- **an occurrence gives the data of the sign model** -/
theorem occ_realP {br : List ℕ → ℕ → Prop} {r : ℕ} (hR : PRight X C (nam p q φ) o.n (mkCtx o).free br)
    (hF : ∀ K : Finset ℕ, (∀ x ∈ K, 32768 ≤ x ∧ br (decS x) (decK x)) → K.card < r) : RealP ω X C (nam p q φ) (mkCtx o) br r := by
  have F := occ_fr hX ho O' hp hq hpq
  have hR' := hR
  simp only [okObj, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩ := ho
  have fac0 : ∀ {T : List ℕ}, T.Pairwise (· < ·) → Tet (o.n + 2) T → IsFacet X (im (nam p q φ) T) → FactOk X (nam p q φ) (o.n + 2) (T, []) := by
    intro T s t hf
    refine ⟨s, t, by simp, ?_⟩
    rw [im_nil]; exact beyond_empty hX hf (im_sub F t.lt) (by rw [im_card F t.lt t.nd, t.len])
  have hn : (mkCtx o).n = o.n := rfl
  refine ⟨F, fun f hf => ?_, fun k hk => ?_, hR', fun k hk => ?_, hF⟩
  · simp only [mkCtx, List.mem_append, List.mem_map] at hf
    rcases hf with ((⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · obtain ⟨e1, e2⟩ := h4 e he
      refine fac0 (by simp; omega) ⟨by simp; omega, by simp; omega, rfl⟩ ?_
      have := O'.ring e he
      simpa [im, nam] using this
    · obtain ⟨⟨t1, t2⟩, _⟩ := h2 t ht
      obtain ⟨s1, s2, s3⟩ := sh_inc t1
      have hl : (sh t.2.1).length = 3 := by unfold sh; rw [List.length_map]; exact Nat.eq_of_beq_eq_true t2
      obtain ⟨u1, u2⟩ := O'.tris t ht
      cases e : t.1 with
      | true =>
        obtain ⟨c1, c2⟩ := cons_tet (N := o.n + 2) (a := 1) (by omega) (by omega) s1 s2 s3 hl
        refine ⟨c1, c2, by simp, ?_⟩
        have := mem_hole.mp (mem_fan.mp (u1 e)).1
        simpa [cond, im_cons, im_sh, im_nil, nam] using this
      | false =>
        obtain ⟨c1, c2⟩ := cons_tet (N := o.n + 2) (a := 0) (by omega) (by omega) s1 s2 s3 hl
        refine ⟨c1, c2, by simp, ?_⟩
        have := mem_hole.mp (mem_fan.mp (u2 e)).1
        simpa [cond, im_cons, im_sh, im_nil, nam] using this
    · obtain ⟨t1, t2⟩ := h3 t ht
      obtain ⟨s1, s2, s3⟩ := sh_inc t1
      have hl : (sh t.2).length = 3 := by unfold sh; rw [List.length_map]; exact Nat.eq_of_beq_eq_true t2
      have u := O'.surf t ht
      cases e : t.1 with
      | true =>
        obtain ⟨c1, c2⟩ := cons_tet (N := o.n + 2) (a := 0) (by omega) (by omega) s1 s2 s3 hl
        refine fac0 c1 c2 ?_
        rw [e] at u; rw [im_cons, im_sh]; exact u
      | false =>
        obtain ⟨c1, c2⟩ := cons_tet (N := o.n + 2) (a := 1) (by omega) (by omega) s1 s2 s3 hl
        refine fac0 c1 c2 ?_
        rw [e] at u; rw [im_cons, im_sh]; exact u
    · obtain ⟨t1, t2⟩ := h1 t ht
      obtain ⟨s1, s2, s3⟩ := sh_inc t1
      refine ⟨s1, ⟨s1.imp fun h => ne_of_lt h, s2, by unfold sh; rw [List.length_map]; exact Nat.eq_of_beq_eq_true t2⟩, by simp, ?_⟩
      have := mem_ball.mp (O'.tets t ht)
      simpa [im_cons, im_sh, im_nil, nam] using this
  · simp only [mkCtx, List.mem_append, List.mem_map, List.mem_flatMap] at hk
    rcases hk with ⟨t, ht, x, hx, rfl⟩ | ⟨e, he, rfl⟩
    · obtain ⟨t1, t2⟩ := h1 t ht
      obtain ⟨i1, i2⟩ := inc_spec t1
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, t = [a, b, c, d] := by
        match t, Nat.eq_of_beq_eq_true t2 with
        | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      have ia := i2 a (by simp); have ib := i2 b (by simp); have ic := i2 c (by simp); have id := i2 d (by simp)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at i1
      obtain ⟨⟨q1, q2, q3⟩, ⟨q4, q5⟩, q6, _⟩ := i1
      have ps := O'.pos _ ht
      simp only [trip, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
      · refine ⟨by simp [sh]; omega, by simp [sh]; omega, Or.inr rfl, ?_⟩
        rw [sgn_true]
        exact ps _ _ _ (by simp [trip])
    · obtain ⟨e1, e2⟩ := h5 e he
      exact ⟨by simp; omega, by simp; omega, Or.inl rfl, O'.sides e he⟩
  · simp only [mkCtx, List.mem_filterMap, Option.map_eq_some_iff] at hk
    obtain ⟨t, ht, l, hl, rfl⟩ := hk
    obtain ⟨⟨t1, t2⟩, _⟩ := h2 t ht
    obtain ⟨s1, s2, s3⟩ := sh_inc t1
    refine ⟨⟨?_, ?_, ?_⟩, O'.kinds t ht l hl⟩
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun x hx => ?_, s1⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := s3 x hx; omega
      · have := s3 x hx; omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.succ_pos _
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.succ_lt_succ (Nat.succ_pos _)
      · exact s2 i hi
    · have := Nat.eq_of_beq_eq_true t2
      simp only [List.length_cons, sh, List.length_map, this]

end

/-- the tetrahedra of a pattern in the star -/
noncomputable def part (φ : ℕ → V5) (o : Obj) : Finset (Finset V5) := by classical exact o.tets.toFinset.image fun t => im φ t

/-- **A pattern with a certificate for the price `r ≤ 3` costs at least `r`**, or one of the extra clauses is false. -/
theorem price_of (s : Star X C p q) {o : Obj} (ho : okObj o = true) (O' : Occ ω X C p q φ o) (hw : ω * ω = 1) (cO : Conn (part φ o))
    (hC : CleanOn X C p q (part φ o)) {r : ℕ} (r3 : r ≤ 3) {k : CertP} {ex : List (List Lit)} {xs : List (List ℕ × ℕ)}
    (hk : certP (mkCtx o) r k ex xs = true) (hex : ∀ e ∈ ex, CHolds (asg ω X C (nam p q φ) o.n) e) : r ≤ ∑ S ∈ part φ o, dmg X C p q S := by
  classical
  by_contra lt
  push Not at lt
  have F := occ_fr s.hX ho O' s.hp s.hq s.hpq
  have ho' := ho
  simp only [okObj, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, _⟩, h6⟩, h7⟩, _⟩ := ho
  have mA : ∀ t ∈ o.tets, im φ t ∈ part φ o := fun t ht => mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩
  have hO : part φ o ⊆ ball X p q := fun S hS => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hS; exact O'.tets t (List.mem_toFinset.mp ht)
  obtain ⟨t0, ht0⟩ := List.exists_mem_of_length_pos h7
  have nO : (part φ o).Nonempty := ⟨_, mA t0 ht0⟩
  have cor : ∀ i, 2 ≤ i → i < o.n + 2 → nam p q φ i ∈ (part φ o).biUnion id := fun i hi hi' => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨t, ht, e⟩ := List.any_eq_true.mp (h6 j (List.mem_range.mpr (by omega)))
    exact mem_biUnion.mpr ⟨_, mA t ht, mem_im.mpr ⟨j, isIn_iff.mp e, rfl⟩⟩
  have PR := pright (P := nam p q φ) (n := o.n) s hO cO nO hC F cor (lt_of_lt_of_le lt r3) (free := (mkCtx o).free) (by
    intro T hT hf
    simp only [mkCtx, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true, isIn_iff] at hT
    obtain ⟨e, ⟨he, tr, htr, i1, i2⟩, rfl⟩ := hT
    obtain ⟨e1, e2⟩ := h4 e he
    obtain ⟨⟨r1, r2⟩, r3⟩ := h2 tr htr
    obtain ⟨T, hT, r4⟩ := List.any_eq_true.mp r3
    have r4 := List.all_eq_true.mp r4
    obtain ⟨j1, j2⟩ := inc_spec r1
    have c3 : (im φ tr.2.1).card = 3 := by
      unfold im
      rw [List.toFinset_card_of_nodup, List.length_map]
      · exact Nat.eq_of_beq_eq_true r2
      · exact (List.nodup_map_iff_inj_on (j1.imp fun h => ne_of_lt h)).mpr fun x hx y hy e => O'.inj x (j2 x hx) y (j2 y hy) e
    have ne : φ e.1 ≠ φ e.2 := fun k => by have := O'.inj _ (by omega) _ (by omega) k; omega
    have sub : ({φ e.1, φ e.2} : Finset V5) ⊆ im φ tr.2.1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [mem_im.mpr ⟨_, i1, rfl⟩, mem_im.mpr ⟨_, i2, rfl⟩]
    obtain ⟨y, y1, y2⟩ : ∃ y ∈ im φ tr.2.1, (im φ tr.2.1).erase y = {φ e.1, φ e.2} := by
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (im φ tr.2.1 \ {φ e.1, φ e.2}).card by rw [card_sdiff_of_subset sub, c3, card_pair ne]; omega)
      obtain ⟨y1, y2⟩ := mem_sdiff.mp hy
      refine ⟨y, y1, (eq_of_subset_of_card_le (fun x hx => mem_erase.mpr ⟨fun k => y2 (by rw [← k]; exact hx), sub hx⟩) ?_).symm⟩
      rw [card_erase_of_mem y1, c3, card_pair ne]
    have ime : im (nam p q φ) [0, 1, e.1 + 2, e.2 + 2] = {p, q, φ e.1, φ e.2} := by simp [im, nam]
    rw [ime] at hf ⊢
    have yS : im φ tr.2.1 ⊆ im φ T := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_im.mp hx; exact mem_im.mpr ⟨i, isIn_iff.mp (r4 i hi), rfl⟩
    have c4 := ball4 s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg (O'.tets T hT)
    have np : p ∉ im φ tr.2.1 := fun k => c4.2.2.1 (yS k)
    have nq : q ∉ im φ tr.2.1 := fun k => c4.2.2.2 (yS k)
    have sO : im φ tr.2.1 ⊆ (part φ o).biUnion id := fun x hx => mem_biUnion.mpr ⟨_, mA T hT, yS hx⟩
    obtain ⟨u1, u2⟩ := O'.tris tr htr
    cases e0 : tr.1 with
    | true =>
      have m := u1 e0
      have cl := clean_of_corners s hO cO nO hC m (by rw [erase_insert nq]; exact sO)
      have ex : insert p ((insert q (im φ tr.2.1)).erase y) = {p, q, φ e.1, φ e.2} := by
        rw [erase_insert_of_ne (fun k => nq (by rw [k]; exact y1)), y2]
      have := clean_face s.hX (mem_fan.mp m).1 cl (mem_insert_of_mem y1)
      rw [ex] at this; exact this hf
    | false =>
      have m := u2 e0
      have cl := clean_of_corners s.symm (by rw [ball_comm]; exact hO) cO nO hC.symm m (by rw [erase_insert np]; exact sO)
      have ex : insert q ((insert p (im φ tr.2.1)).erase y) = {p, q, φ e.1, φ e.2} := by
        rw [erase_insert_of_ne (fun k => np (by rw [k]; exact y1)), y2, insert_comm]
      have := clean_face s.hX (mem_fan.mp m).1 cl (mem_insert_of_mem y1)
      rw [ex] at this; exact this hf)
  exact refuteP hw s.hX (by have := s.h8; omega) s.hall s.gen (occ_realP s.hX ho' O' s.hp s.hq s.hpq PR
    (fun K hK => lt_of_le_of_lt (brk_card (P := nam p q φ) (n := o.n) s hO cO nO F cor K hK) lt)) hk hex

open Classical in
/-- the damage does not depend on the order of the ends -/
lemma dmg_comm (hX : Config X) (S : Finset V5) : dmg X C q p S = dmg X C p q S := by
  have h3 : F3 X C q p = F3 X C p q := by
    unfold F3
    refine filter_congr fun x _ => ?_
    rw [ring_comm q p, insert_comm q p]
  unfold dmg
  rw [ball_comm (p := q) (q := p), h3]; ring

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.price_of
