import MThree.Heights
import JThm.Final

/-!
# P833: the model problem M3 has only `o(n^2)` members, GIVEN the two named published theorems `FreimanZ` and `FurstenbergKatznelson`
-/
open Finset Filter Topology
namespace Shapes.MThree
open Shapes.Curve

variable {P Q X : Type}

/-! ### the statement -/

/-- the vectors of M3 in `ℝ^5`: `(1, 0, p_i)`, `(0, 1, q_j)`, `(1, 1, w_x)` -/
structure Model (P Q X : Type) where
  p : P → Aff
  q : Q → Aff
  w : X → Aff

/-- **strict face**: a linear function on `ℝ^5` that is `0` at the three vectors of `m` and `> 0` at all the others -/
def Model.Face (K : Model P Q X) (m : P × Q × X) : Prop := ∃ y : (ℝ × ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ,
  y (1, 0, K.p m.1) = 0 ∧ y (0, 1, K.q m.2.1) = 0 ∧ y (1, 1, K.w m.2.2) = 0 ∧
  (∀ i, i ≠ m.1 → 0 < y (1, 0, K.p i)) ∧ (∀ j, j ≠ m.2.1 → 0 < y (0, 1, K.q j)) ∧ ∀ x, x ≠ m.2.2 → 0 < y (1, 1, K.w x)

/-- **M3 = o(n^2)** (theorem of P833): for every `c > 0`, if `n` is large, a family of strict faces of three groups of at most `n` vectors, no two of which share
two vectors, has at most `c n^2` members -/
def TheoremM3 : Prop := ∀ c : ℝ, 0 < c → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Model P Q X) (M : Finset (P × Q × X)),
  Fintype.card P ≤ n → Fintype.card Q ≤ n → Fintype.card X ≤ n → (∀ m ∈ M, K.Face m) → Disj M → (M.card : ℝ) ≤ c * n ^ 2

/-! ### in a plane chart -/

/-- the slope of `p + q - w` in the first direction -/
def sl (K : Plane P Q X) (m : P × Q × X) : ℝ := (K.1 m.1).1 + (K.2.1 m.2.1).1 - (K.2.2 m.2.2).1

/-- a member survives small moves if the first slope of its own `p + q - w` is not zero -/
lemma stay1 [Finite P] [Finite Q] [Finite X] {K : Plane P Q X} {m : P × Q × X} (hm : PMember K m) (hs : sl K m ≠ 0) : ∀ᶠ K' in 𝓝 K, PMember K' m := by
  obtain ⟨i, j, x⟩ := m
  obtain ⟨v, h1, h2, h3, h4⟩ := hm
  dsimp only at h1 h2 h3 h4
  have cp : ∀ i, ContinuousAt (fun K' : Plane P Q X => K'.1 i) K := fun i => by fun_prop
  have cq : ∀ i, ContinuousAt (fun K' : Plane P Q X => K'.2.1 i) K := fun i => by fun_prop
  have cw : ∀ i, ContinuousAt (fun K' : Plane P Q X => K'.2.2 i) K := fun i => by fun_prop
  let D : Plane P Q X → ℝ := fun K' => (K'.1 i).1 + (K'.2.1 j).1 - (K'.2.2 x).1
  let s : Plane P Q X → ℝ := fun K' => -(ev (K'.1 i) v + ev (K'.2.1 j) v - ev (K'.2.2 x) v) / D K'
  let f : Plane P Q X → ℝ × ℝ := fun K' => (v.1 + s K', v.2)
  have D0 : D K ≠ 0 := hs
  have Dc : ContinuousAt D K := by simp only [D]; fun_prop
  have cv : ContinuousAt (fun _ : Plane P Q X => v) K := continuousAt_const
  have sc : ContinuousAt s K := ContinuousAt.div (((ev_contA (cp i) cv).add (ev_contA (cq j) cv)).sub (ev_contA (cw x) cv)).neg Dc D0
  have fc : ContinuousAt f K := by simp only [f]; exact (continuousAt_const.add sc).prodMk continuousAt_const
  have s0 : s K = 0 := by simp only [s, h3, neg_zero, zero_div]
  have f0 : f K = v := by simp only [f, s0, add_zero]
  have e1 : ∀ᶠ K' in 𝓝 K, ∀ k, k ≠ i → ev (K'.1 i) (f K') < ev (K'.1 k) (f K') := by
    rw [Filter.eventually_all]; intro k
    by_cases hk : k = i
    · exact Filter.Eventually.of_forall fun _ h => absurd hk h
    refine ((ev_contA (cp i) fc).eventually_lt (ev_contA (cp k) fc) ?_).mono fun _ h _ => h
    rw [f0]; exact h1 k hk
  have e2 : ∀ᶠ K' in 𝓝 K, ∀ k, k ≠ j → ev (K'.2.1 j) (f K') < ev (K'.2.1 k) (f K') := by
    rw [Filter.eventually_all]; intro k
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hk h
    refine ((ev_contA (cq j) fc).eventually_lt (ev_contA (cq k) fc) ?_).mono fun _ h _ => h
    rw [f0]; exact h2 k hk
  have e3 : ∀ᶠ K' in 𝓝 K, ∀ y, y ≠ x → ev (K'.1 i) (f K') + ev (K'.2.1 j) (f K') - ev (K'.2.2 y) (f K') < 0 := by
    rw [Filter.eventually_all]; intro y
    by_cases hy : y = x
    · exact Filter.Eventually.of_forall fun _ h => absurd hy h
    refine ((((ev_contA (cp i) fc).add (ev_contA (cq j) fc)).sub (ev_contA (cw y) fc)).eventually_lt continuousAt_const ?_).mono fun _ h _ => h
    show ev (K.1 i) (f K) + ev (K.2.1 j) (f K) - ev (K.2.2 y) (f K) < 0
    rw [f0]; exact h4 y hy
  filter_upwards [e1, e2, e3, Dc.eventually_ne D0] with K' a b c d
  refine ⟨f K', a, b, ?_, c⟩
  show ev (K'.1 i) (f K') + ev (K'.2.1 j) (f K') - ev (K'.2.2 x) (f K') = 0
  have g : ∀ q : Aff, ev q (f K') = ev q v + q.1 * s K' := fun q => by simp only [ev, f]; ring
  have : D K' * s K' = -(ev (K'.1 i) v + ev (K'.2.1 j) v - ev (K'.2.2 x) v) := mul_div_cancel₀ _ d
  rw [g, g, g]; simp only [D] at this; linarith

/-- general position of the slopes -/
structure GenS (K : Plane P Q X) : Prop where
  ia : Function.Injective fun i => (K.1 i).1
  ib : Function.Injective fun j => (K.2.1 j).1
  id : Function.Injective fun x => (K.2.2 x).1
  gen : ∀ i j x, (K.1 i).1 + (K.2.1 j).1 ≠ (K.2.2 x).1

/-- the small move -/
noncomputable def mv [Fintype P] [Fintype Q] [Fintype X] (K : Plane P Q X) (e : ℝ) : Plane P Q X :=
  (fun i => ((K.1 i).1 + e * nu i, (K.1 i).2), fun j => ((K.2.1 j).1 + e * nu j, (K.2.1 j).2), fun x => ((K.2.2 x).1 - e * nu x, (K.2.2 x).2))

lemma lin_ne (a b : ℝ) (h : b ≠ 0) : ∀ᶠ e in 𝓝[≠] (0 : ℝ), a + b * e ≠ 0 := by
  have := ev_fin (fin_roots a b 0 0 (Or.inl h))
  filter_upwards [this] with e he h'
  refine he ?_
  show a + b * e + 0 * e ^ 2 + 0 * e ^ 3 = 0
  linarith

lemma exists_gen [Fintype P] [Fintype Q] [Fintype X] {K : Plane P Q X} {M : Finset (P × Q × X)} (hM : ∀ m ∈ M, PMember K m) (hs : ∀ m ∈ M, sl K m ≠ 0) :
    ∃ K' : Plane P Q X, GenS K' ∧ ∀ m ∈ M, PMember K' m := by
  have c : ContinuousAt (mv K) 0 := by unfold mv; fun_prop
  have f0 : mv K 0 = K := by refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> simp [mv]
  have t := c.tendsto; rw [f0] at t
  have a1 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ m ∈ M, PMember (mv K e) m :=
    (t.eventually ((eventually_all_finset M).mpr fun m hm => stay1 (hM m hm) (hs m hm))).filter_mono nhdsWithin_le_nhds
  have a2 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i i' : P, i ≠ i' → ((K.1 i).1 - (K.1 i').1) + (nu i - nu i') * e ≠ 0 := by
    simp only [Filter.eventually_all]; exact fun i i' h => lin_ne _ _ (nu_ne h.symm)
  have a3 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i i' : Q, i ≠ i' → ((K.2.1 i).1 - (K.2.1 i').1) + (nu i - nu i') * e ≠ 0 := by
    simp only [Filter.eventually_all]; exact fun i i' h => lin_ne _ _ (nu_ne h.symm)
  have a4 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i i' : X, i ≠ i' → ((K.2.2 i).1 - (K.2.2 i').1) + (nu i' - nu i) * e ≠ 0 := by
    simp only [Filter.eventually_all]; exact fun i i' h => lin_ne _ _ (nu_ne h)
  have a5 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ (i : P) (j : Q) (x : X), ((K.1 i).1 + (K.2.1 j).1 - (K.2.2 x).1) + (nu i + nu j + nu x) * e ≠ 0 := by
    simp only [Filter.eventually_all]; exact fun i j x => lin_ne _ _ (by have := nu_pos i; have := nu_pos j; have := nu_pos x; positivity)
  obtain ⟨e, b1, b2, b3, b4, b5⟩ := (a1.and (a2.and (a3.and (a4.and a5)))).exists
  refine ⟨mv K e, ⟨fun i i' h => ?_, fun i i' h => ?_, fun i i' h => ?_, fun i j x h => ?_⟩, b1⟩
  · by_contra hn; refine b2 i i' hn ?_; simp only [mv] at h; linarith
  · by_contra hn; refine b3 i i' hn ?_; simp only [mv] at h; linarith
  · by_contra hn; refine b4 i i' hn ?_; simp only [mv] at h; linarith
  · refine b5 i j x ?_; simp only [mv] at h; linarith

/-- the mirror `v1 -> -v1` -/
def mir (K : Plane P Q X) : Plane P Q X := (fun i => (-(K.1 i).1, (K.1 i).2), fun i => (-(K.2.1 i).1, (K.2.1 i).2), fun i => (-(K.2.2 i).1, (K.2.2 i).2))

lemma mir_mem {K : Plane P Q X} {m : P × Q × X} (h : PMember K m) : PMember (mir K) m := by
  obtain ⟨v, h1, h2, h3, h4⟩ := h
  have e : ∀ u : Aff, ev (-u.1, u.2) (-v.1, v.2) = ev u v := fun u => by simp only [ev]; ring
  refine ⟨(-v.1, v.2), fun i hi => ?_, fun j hj => ?_, ?_, fun y hy => ?_⟩ <;> simp only [mir, e]
  · exact h1 i hi
  · exact h2 j hj
  · exact h3
  · exact h4 y hy

lemma mir_gen {K : Plane P Q X} (h : GenS K) : GenS (mir K) :=
  ⟨fun _ _ e => h.ia (neg_injective e), fun _ _ e => h.ib (neg_injective e), fun _ _ e => h.id (neg_injective e), fun i j x e => h.gen i j x (by simp only [mir] at e; linarith)⟩

/-- the box bound, from Corollary 7 -/
lemma box7 [Fintype P] [Fintype Q] [Fintype X] {K : Plane P Q X} {M : Finset (P × Q × X)} (hM : ∀ m ∈ M, PMember K m) (hD : Disj M) (A : Finset P) (B : Finset Q) (E : Finset X)
    (h : ∀ p ∈ A, ∀ q ∈ B, ∀ x ∈ E, (K.2.2 x).1 < (K.1 p).1 + (K.2.1 q).1) (N : Finset (P × Q × X)) (hN : N ⊆ M) (hb : ∀ m ∈ N, m.1 ∈ A ∧ m.2.1 ∈ B ∧ m.2.2 ∈ E) :
    (N.card : ℝ) ≤ 39 * (Real.sqrt (A.card * B.card * E.card) + A.card + B.card + E.card) := by
  classical
  let K' : Plane A B E := (fun i => K.1 i, fun j => K.2.1 j, fun x => K.2.2 x)
  let ι : A × B × E → P × Q × X := fun m => (m.1, m.2.1, m.2.2)
  have hι : Function.Injective ι := fun m m' e => by
    simp only [ι, Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) (Prod.ext (Subtype.ext e.2.1) (Subtype.ext e.2.2))
  let N' : Finset (A × B × E) := univ.filter fun m => ι m ∈ N
  have hN' : ∀ {m}, m ∈ N' → ι m ∈ N := fun hm => (mem_filter.mp hm).2
  have c : N.card ≤ N'.card := by
    refine (card_le_card fun m hm => ?_).trans (card_image_le (f := ι))
    obtain ⟨b1, b2, b3⟩ := hb m hm
    exact mem_image.mpr ⟨(⟨m.1, b1⟩, ⟨m.2.1, b2⟩, ⟨m.2.2, b3⟩), mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
  have t := corollary7 A B E K' N' ⟨(1, 0), fun i j x => by have := h i i.2 j j.2 x x.2; simp only [K']; linarith⟩ (fun m hm => ?_) fun m hm m' hm' hne => ?_
  · simp only [Fintype.card_coe] at t
    have c' : (N.card : ℝ) ≤ N'.card := by exact_mod_cast c
    have := Nat.cast_nonneg (α := ℝ) A.card
    have := Nat.cast_nonneg (α := ℝ) B.card
    have := Nat.cast_nonneg (α := ℝ) E.card
    linarith
  · obtain ⟨v, h1, h2, h3, h4⟩ := hM _ (hN (hN' hm))
    exact ⟨v, fun i hi => h1 i fun e => hi (Subtype.ext e), fun j hj => h2 j fun e => hj (Subtype.ext e), h3, fun y hy => h4 y fun e => hy (Subtype.ext e)⟩
  · obtain ⟨d1, d2, d3⟩ := hD _ (hN (hN' hm)) _ (hN (hN' hm')) fun e => hne (hι e)
    exact ⟨fun e => d1 ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2⟩, fun e => d2 ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2⟩, fun e => d3 ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2⟩⟩

/-- families whose own slopes are all positive -/
theorem pos_small (hF : FreimanZ) (hFK : FurstenbergKatznelson) (c : ℝ) (hc : 0 < c) : ∃ n0 : ℕ, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Plane P Q X)
    (M : Finset (P × Q × X)) (n : ℕ), Fintype.card P ≤ n → Fintype.card Q ≤ n → Fintype.card X ≤ n → n0 ≤ n → GenS K → (∀ m ∈ M, PMember K m) → (∀ m ∈ M, 0 < sl K m) → Disj M →
    (M.card : ℝ) < c * n ^ 2 := by
  obtain ⟨N, hN⟩ := no_grid
  obtain ⟨n0, h0⟩ := Sys.thm10 hF hFK c hc N
  refine ⟨n0, fun P Q X _ _ _ K M n hP hQ hX hn G hM hs hD => ?_⟩
  by_contra hh; push Not at hh
  let S : Sys P Q X := ⟨fun i => (K.1 i).1, fun j => (K.2.1 j).1, fun x => (K.2.2 x).1, M, G.ia, G.ib, G.id, G.gen, fun m hm => by have := hs m hm; unfold sl at this; linarith, hD,
    fun A B E h N hN hb => box7 hM hD A B E h N hN hb⟩
  exact hN P Q X K M hM hD (fun m _ e => G.gen m.1 m.2.1 m.2.2 (by rw [← e]; rfl)) (h0 P Q X S n hP hQ hX hn hh)

/-- a chart in which the own slopes are not zero -/
theorem chart_small (hF : FreimanZ) (hFK : FurstenbergKatznelson) (c : ℝ) (hc : 0 < c) : ∃ n0 : ℕ, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (K : Plane P Q X)
    (M : Finset (P × Q × X)) (n : ℕ), Fintype.card P ≤ n → Fintype.card Q ≤ n → Fintype.card X ≤ n → n0 ≤ n → (∀ m ∈ M, PMember K m) → (∀ m ∈ M, sl K m ≠ 0) → Disj M →
    (M.card : ℝ) ≤ c * n ^ 2 := by
  classical
  obtain ⟨n0, h0⟩ := pos_small hF hFK (c / 2) (by positivity)
  refine ⟨n0, fun P Q X _ _ _ K M n hP hQ hX hn hM hs hD => ?_⟩
  obtain ⟨K', G, hM'⟩ := exists_gen hM hs
  have sub : ∀ {T : Finset (P × Q × X)}, T ⊆ M → Disj T := fun h m hm m' hm' => hD m (h hm) m' (h hm')
  have s1 := h0 P Q X K' (M.filter fun m => 0 < sl K' m) n hP hQ hX hn G (fun m hm => hM' m (mem_filter.mp hm).1) (fun m hm => (mem_filter.mp hm).2) (sub (filter_subset _ _))
  have s2 := h0 P Q X (mir K') (M.filter fun m => ¬ 0 < sl K' m) n hP hQ hX hn (mir_gen G) (fun m hm => mir_mem (hM' m (mem_filter.mp hm).1)) (fun m hm => by
    have a := (mem_filter.mp hm).2
    have b : sl K' m ≠ 0 := fun h => G.gen m.1 m.2.1 m.2.2 (by unfold sl at h; linarith)
    have e : sl (mir K') m = - sl K' m := by simp only [sl, mir]; ring
    rw [e]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp a) b)) (sub (filter_subset _ _))
  have : (M.card : ℝ) = _ := (Nat.cast_inj.mpr (card_filter_add_card_filter_not (s := M) fun m => 0 < sl K' m)).symm
  push_cast at this
  linarith

/-! ### from `ℝ^5` to the charts -/
open Shapes.JThm (dot dot_add dot_sub dot_smul ch ev_ch)

lemma face_eta {K : Model P Q X} {m : P × Q × X} (h : K.Face m) : ∃ η : Aff, (∀ i, i ≠ m.1 → dot η (K.p m.1) < dot η (K.p i)) ∧ (∀ j, j ≠ m.2.1 → dot η (K.q m.2.1) < dot η (K.q j)) ∧
    dot η (K.p m.1) + dot η (K.q m.2.1) - dot η (K.w m.2.2) = 0 ∧ ∀ y, y ≠ m.2.2 → dot η (K.p m.1) + dot η (K.q m.2.1) - dot η (K.w y) < 0 := by
  obtain ⟨η, a1, a2, a3, a4⟩ := Shapes.JThm.member_eta (K := ⟨fun _ => 0, K.p, K.q, fun _ => 1, K.w⟩) (m := m) h
  refine ⟨η, fun i hi => ?_, a2, ?_, fun y hy => ?_⟩
  · have := a1 i hi; dsimp only at this; linarith
  · dsimp only at a3; linarith
  · have := a4 y hy; dsimp only at this; linarith

/-- a direction that is not orthogonal to any of finitely many vectors -/
lemma avoid (T : Finset Aff) (h : ∀ d ∈ T, d ≠ 0) : ∃ b : Aff, b ≠ 0 ∧ ∀ d ∈ T, dot b d ≠ 0 := by
  have : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ d ∈ T, dot (1, e, e ^ 2) d ≠ 0 := by
    rw [eventually_all_finset]
    intro d hd
    by_cases z : d.2 = 0
    · have : d.1 ≠ 0 := fun h1 => h d hd (Prod.ext h1 z)
      refine Eventually.of_forall fun e he => this ?_
      have e1 : d.2.1 = 0 := by rw [z]; rfl
      have e2 : d.2.2 = 0 := by rw [z]; rfl
      simp only [dot, e1, e2] at he; linarith
    · have nz : d.2.1 ≠ 0 ∨ d.2.2 ≠ 0 ∨ (0 : ℝ) ≠ 0 := by
        by_contra hh; push Not at hh; exact z (Prod.ext hh.1 hh.2.1)
      filter_upwards [ev_fin (fin_roots d.1 d.2.1 d.2.2 0 nz)] with e he h'
      refine he ?_
      show d.1 + d.2.1 * e + d.2.2 * e ^ 2 + 0 * e ^ 3 = 0
      simp only [dot] at h'; linarith
  obtain ⟨e, he⟩ := this.exists
  exact ⟨(1, e, e ^ 2), fun h => by simpa using congrArg Prod.fst h, he⟩

/-- **THEOREM (P833), from the two named published theorems** -/
theorem theoremM3 (hF : FreimanZ) (hFK : FurstenbergKatznelson) : TheoremM3 := by
  classical
  intro c hc
  obtain ⟨n1, h1⟩ := chart_small hF hFK (c / 4) (by positivity)
  obtain ⟨n2, h2⟩ := exists_nat_gt (4 / c)
  refine ⟨max n1 (max n2 1), fun n hn P Q X _ _ _ K M hP hQ hX hM hD => ?_⟩
  have g1 : n1 ≤ n := (le_max_left _ _).trans hn
  have g2 : (n2 : ℝ) ≤ n := by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have g3 : (1 : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have g4 : 4 < c * n := by rw [div_lt_iff₀ hc] at h2; nlinarith
  have g5 : (n : ℝ) ≤ c / 4 * n ^ 2 := by nlinarith
  choose! η hη using fun m (hm : m ∈ M) => face_eta (hM m hm)
  let D : P × Q × X → Aff := fun m => K.p m.1 + K.q m.2.1 - K.w m.2.2
  have dD : ∀ m ∈ M, dot (η m) (D m) = 0 := fun m hm => by
    simp only [D, dot_sub, dot_add]; exact (hη m hm).2.2.1
  -- members with `p + q = w`: at most one for each hub
  let M0 := M.filter fun m => D m = 0
  let M1 := M.filter fun m => D m ≠ 0
  have c0 : (M0.card : ℝ) ≤ n := by
    have : M0.card ≤ Fintype.card X := by
      refine (card_le_card_of_injOn (fun m => m.2.2) (fun _ _ => mem_coe.mpr (mem_univ _)) fun m hm m' hm' e => ?_).trans card_univ.le
      obtain ⟨a1, a2⟩ := mem_filter.mp hm
      obtain ⟨b1, b2⟩ := mem_filter.mp hm'
      by_contra hn
      obtain ⟨_, d2, d3⟩ := hD m a1 m' b1 hn
      have i1 : m'.1 ≠ m.1 := fun h => d2 ⟨h.symm, e⟩
      have i2 : m'.2.1 ≠ m.2.1 := fun h => d3 ⟨h.symm, e⟩
      have x1 := (hη m a1).1 _ i1
      have x2 := (hη m a1).2.1 _ i2
      have x3 := (hη m a1).2.2.1
      have x4 : dot (η m) (D m') = 0 := by rw [b2]; simp [dot]
      simp only [D, dot_sub, dot_add] at x4
      have e' : m.2.2 = m'.2.2 := e
      rw [e'] at x3
      linarith
    exact_mod_cast this.trans hX
  have split : (M.card : ℝ) = M0.card + M1.card := by exact_mod_cast (card_filter_add_card_filter_not (s := M) _).symm
  -- the first axis of the chart
  obtain ⟨b1, b0, hb1⟩ := avoid (M1.image D) fun d hd => by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hd; exact (mem_filter.mp hm).2
  obtain ⟨T, hT⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) (V := Aff) (x := (1, 0, 0)) (y := b1) (by simp) b0
  set b2 := T (0, 1, 0) with hb2
  set b3 := T (0, 0, 1) with hb3
  have basis : ∀ η : Aff, ∃ ξ : Aff, η = ξ.1 • b1 + ξ.2.1 • b2 + ξ.2.2 • b3 := fun η => by
    refine ⟨T.symm η, ?_⟩
    rw [← hT, hb2, hb3, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    have : (T.symm η).1 • ((1, 0, 0) : Aff) + (T.symm η).2.1 • ((0, 1, 0) : Aff) + (T.symm η).2.2 • ((0, 0, 1) : Aff) = T.symm η := by ext <;> simp
    rw [this, T.apply_symm_apply]
  choose ξ hξ using fun m => basis (η m)
  have hM1 : ∀ {m}, m ∈ M1 → m ∈ M ∧ D m ≠ 0 := fun h => mem_filter.mp h
  have two : 1 < M1.card → ∀ m ∈ M1, η m ≠ 0 := fun one m hm h => by
    have dz : ∀ w, dot (η m) w = 0 := fun w => by rw [h]; simp [dot]
    have : M1 ⊆ {m} := fun m' _ => by
      obtain ⟨a1, a2, _, a4⟩ := hη m (hM1 hm).1
      rw [mem_singleton]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · by_contra hh; have := a1 _ hh; simp only [dz] at this; linarith
      · by_contra hh; have := a2 _ hh; simp only [dz] at this; linarith
      · by_contra hh; have := a4 _ hh; simp only [dz] at this; linarith
    have := card_le_card this
    rw [card_singleton] at this; omega
  by_cases one : M1.card ≤ 1
  · have : (M1.card : ℝ) ≤ 1 := by exact_mod_cast one
    nlinarith
  push Not at one
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (M1.image fun m => (ξ m).2.2 / (ξ m).2.1)
  have h0 : ∀ m ∈ M1, (ξ m).2.2 - t * (ξ m).2.1 ≠ 0 := fun m hm h => by
    by_cases z : (ξ m).2.1 = 0
    · have z3 : (ξ m).2.2 = 0 := by rw [z] at h; linarith
      have e := hξ m
      rw [z, z3, zero_smul, zero_smul, add_zero, add_zero] at e
      have d := dD m (hM1 hm).1
      have : (ξ m).1 * dot b1 (D m) = 0 := by rw [← d, e]; simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have := (mul_eq_zero.mp this).resolve_right (hb1 _ (mem_image_of_mem D hm))
      rw [this, zero_smul] at e
      exact two one m hm e
    · refine ht (mem_image.mpr ⟨m, hm, ?_⟩)
      field_simp; linarith
  have side : ∀ s : ℝ, s * s = 1 → ((M1.filter fun m => 0 < s * ((ξ m).2.2 - t * (ξ m).2.1)).card : ℝ) ≤ c / 4 * n ^ 2 := fun s ss => by
    refine h1 P Q X (fun i => ch b1 b2 b3 t s (K.p i), fun j => ch b1 b2 b3 t s (K.q j), fun x => ch b1 b2 b3 t s (K.w x)) _ n hP hQ hX g1 (fun m hm => ?_) (fun m hm => ?_)
      fun m hm m' hm' => hD m (hM1 (mem_filter.mp hm).1).1 m' (hM1 (mem_filter.mp hm').1).1
    · obtain ⟨hm, H0⟩ := mem_filter.mp hm
      obtain ⟨a1, a2, a3, a4⟩ := hη m (hM1 hm).1
      set H := s * ((ξ m).2.2 - t * (ξ m).2.1) with hH
      have E : ∀ w, dot (η m) w = H * ev (ch b1 b2 b3 t s w) ((ξ m).1 / H, (ξ m).2.1 / H) := fun w => by
        conv_lhs => rw [hξ m]
        exact ev_ch b1 b2 b3 t s ss (ξ m) hH H0.ne' w
      simp only [E] at a1 a2 a3 a4
      refine ⟨((ξ m).1 / H, (ξ m).2.1 / H), fun i hi => lt_of_mul_lt_mul_left (a1 i hi) H0.le, fun j hj => lt_of_mul_lt_mul_left (a2 j hj) H0.le, ?_, fun y hy => ?_⟩
      · refine (mul_eq_zero.mp (?_ : H * _ = 0)).resolve_left H0.ne'
        linear_combination a3
      · refine lt_of_mul_lt_mul_left (?_ : H * _ < H * 0) H0.le
        have := a4 y hy
        linarith
    · have := hb1 _ (mem_image_of_mem D (mem_filter.mp hm).1)
      simp only [D, dot_sub, dot_add] at this
      exact this
  have cov : M1 ⊆ (M1.filter fun m => 0 < (1 : ℝ) * ((ξ m).2.2 - t * (ξ m).2.1)) ∪ M1.filter fun m => 0 < (-1 : ℝ) * ((ξ m).2.2 - t * (ξ m).2.1) := fun m hm => by
    rcases lt_or_gt_of_ne (h0 m hm) with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨hm, by linarith⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, by linarith⟩)
  have cc := (Nat.cast_le (α := ℝ)).mpr ((card_le_card cov).trans (card_union_le _ _))
  push_cast at cc
  have s1 := side 1 (by norm_num)
  have s2 := side (-1) (by norm_num)
  linarith
end Shapes.MThree
#print axioms Shapes.MThree.theoremM3
