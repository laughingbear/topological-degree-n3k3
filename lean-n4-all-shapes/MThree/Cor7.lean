import MThree.Cor7Gen

/-!
# Corollary 7 of P833: the small moves to general position, and the theorem
Three moves (pieces, then `q`, then hubs), then one number added to all hubs.
-/
open Finset Topology
namespace Shapes.MThree
open Shapes.Curve
variable {P Q X R : Type}

/-! ### members survive small moves -/

lemma ev_contA {T : Type} [TopologicalSpace T] {p : T → Aff} {f : T → ℝ × ℝ} {z : T} (hp : ContinuousAt p z) (hf : ContinuousAt f z) :
    ContinuousAt (fun z => ev (p z) (f z)) z := by unfold ev; fun_prop

lemma stay [Finite P] [Finite Q] [Finite X] {K : Plane P Q X} (S : Up K) {m : P × Q × X} (hm : PMember K m) : ∀ᶠ K' in 𝓝 K, PMember K' m := by
  obtain ⟨i, j, x⟩ := m
  obtain ⟨v, h1, h2, h3, h4⟩ := hm
  dsimp only at h1 h2 h3 h4
  have cp : ∀ i, ContinuousAt (fun K' : Plane P Q X => K'.1 i) K := fun i => by fun_prop
  have cq : ∀ i, ContinuousAt (fun K' : Plane P Q X => K'.2.1 i) K := fun i => by fun_prop
  have cw : ∀ i, ContinuousAt (fun K' : Plane P Q X => K'.2.2 i) K := fun i => by fun_prop
  let D : Plane P Q X → ℝ := fun K' => (K'.1 i).1 + (K'.2.1 j).1 - (K'.2.2 x).1
  let s : Plane P Q X → ℝ := fun K' => -(ev (K'.1 i) v + ev (K'.2.1 j) v - ev (K'.2.2 x) v) / D K'
  let f : Plane P Q X → ℝ × ℝ := fun K' => (v.1 + s K', v.2)
  have D0 : D K ≠ 0 := (S i j x).ne'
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

lemma stay_up [Finite P] [Finite Q] [Finite X] {K : Plane P Q X} (S : Up K) : ∀ᶠ K' in 𝓝 K, Up K' := by
  unfold Up
  simp only [Filter.eventually_all]
  intro i j x
  have c : ContinuousAt (fun K' : Plane P Q X => (K'.1 i).1 + (K'.2.1 j).1 - (K'.2.2 x).1) K := by fun_prop
  exact continuousAt_const.eventually_lt c (S i j x)

/-! ### conditions on the gradients that survive small moves -/

/-- the pieces of one roof -/
structure GP (p : R → Aff) : Prop where
  g1 : ∀ i j, i ≠ j → (p i).1 ≠ (p j).1
  g2 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det2 (p i) (p j) (p k) ≠ 0
  g3 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → det3 (p i) (p j) (p k) (p l) ≠ 0

lemma ev_ne {T : Type} [TopologicalSpace T] {f : T → ℝ} {z : T} (hf : ContinuousAt f z) {p : Prop} (h : p → f z ≠ 0) : ∀ᶠ y in 𝓝 z, p → f y ≠ 0 := by
  by_cases hp : p
  · exact (hf.eventually_ne (h hp)).mono fun _ h _ => h
  · exact Filter.Eventually.of_forall fun _ h => absurd h hp

lemma GP.stay [Finite R] {T : Type} [TopologicalSpace T] {p : T → R → Aff} {z : T} (hp : ContinuousAt p z) (h : GP (p z)) : ∀ᶠ y in 𝓝 z, GP (p y) := by
  have c : ∀ i, ContinuousAt (fun y => p y i) z := fun i => (continuous_apply i).continuousAt.comp hp
  have a1 : ∀ᶠ y in 𝓝 z, ∀ i j, i ≠ j → (p y i).1 - (p y j).1 ≠ 0 := by
    simp only [Filter.eventually_all (ι := R)]; intro i j
    exact ev_ne (by fun_prop) fun h' => sub_ne_zero.mpr (h.g1 i j h')
  have a2 : ∀ᶠ y in 𝓝 z, ∀ i j k, (i ≠ j ∧ i ≠ k ∧ j ≠ k) → det2 (p y i) (p y j) (p y k) ≠ 0 := by
    simp only [Filter.eventually_all (ι := R)]; intro i j k
    exact ev_ne (by unfold det2; fun_prop) fun h' => h.g2 i j k h'.1 h'.2.1 h'.2.2
  have a3 : ∀ᶠ y in 𝓝 z, ∀ i j k l, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) → det3 (p y i) (p y j) (p y k) (p y l) ≠ 0 := by
    simp only [Filter.eventually_all (ι := R)]; intro i j k l
    exact ev_ne (by unfold det3; fun_prop) fun h' => h.g3 i j k l h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2
  filter_upwards [a1, a2, a3] with y b1 b2 b3
  exact ⟨fun i j h => sub_ne_zero.mp (b1 i j h), fun i j k x y z => b2 i j k ⟨x, y, z⟩, fun i j k l a b c d e f => b3 i j k l ⟨a, b, c, d, e, f⟩⟩

/-- `det` of two gradients -/
def dt (u v : Aff) : ℝ := u.1 * v.2.1 - u.2.1 * v.1

/-- wall lines of `f` and of `g` are never parallel -/
def GX (p : P → Aff) (q : Q → Aff) : Prop := ∀ i i' j j', (i ≠ i' ∧ j ≠ j') → dt (p i - p i') (q j - q j') ≠ 0
/-- the zero line of `p + q - w_x` is never parallel to the line `w_x = w_y` -/
def GW (K : Plane P Q X) : Prop := ∀ i j x y, x ≠ y → dt (K.1 i + K.2.1 j - K.2.2 x) (K.2.2 x - K.2.2 y) ≠ 0

lemma GX.stay [Finite P] [Finite Q] {K : Plane P Q X} (h : GX K.1 K.2.1) : ∀ᶠ K' in 𝓝 K, GX K'.1 K'.2.1 := by
  unfold GX
  simp only [Filter.eventually_all (ι := P), Filter.eventually_all (ι := Q)]
  intro i i' j j'
  exact ev_ne (by unfold dt; fun_prop) (h i i' j j')

/-- different positive numbers -/
noncomputable def nu [Fintype R] (i : R) : ℝ := mu i + 1
lemma nu_pos [Fintype R] (i : R) : 0 < nu i := by unfold nu mu; positivity
lemma nu_ne [Fintype R] {i j : R} (h : i ≠ j) : nu j - nu i ≠ 0 := by have := mu_ne h; unfold nu; intro e; apply this; linarith

/-- the second move: only `q` -/
noncomputable def mvq [Fintype Q] (q : Q → Aff) (e : ℝ) (j : Q) : Aff := ((q j).1 + e * nu j, (q j).2.1 + e ^ 2 * nu j, (q j).2.2)
/-- the third move: only the hubs -/
noncomputable def mvw [Fintype X] (w : X → Aff) (e : ℝ) (x : X) : Aff := ((w x).1 + e * nu x, (w x).2.1 + e ^ 2 * nu x ^ 2, (w x).2.2)

lemma genX [Fintype P] [Fintype Q] (p : P → Aff) (q : Q → Aff) (hp : ∀ i j, i ≠ j → (p i).1 ≠ (p j).1) : ∀ᶠ e in 𝓝[≠] (0 : ℝ), GX p (mvq q e) := by
  unfold GX
  simp only [Filter.eventually_all (ι := P), Filter.eventually_all (ι := Q)]
  intro i i' j j'
  by_cases h : i ≠ i' ∧ j ≠ j'
  · have nz : ((p i).1 - (p i').1) * (nu j - nu j') ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hp _ _ h.1)) (nu_ne h.2.symm)
    filter_upwards [ev_fin (fin_roots (dt (p i - p i') (q j - q j')) (-((p i).2.1 - (p i').2.1) * (nu j - nu j')) _ 0 (Or.inr (Or.inl nz)))] with e he _ h'
    refine he ?_
    show _ = _
    refine Eq.trans ?_ h'
    simp only [dt, mvq, Prod.fst_sub, Prod.snd_sub]; ring
  · exact Filter.Eventually.of_forall fun _ h' => absurd h' h

lemma genW [Fintype P] [Fintype Q] [Fintype X] (p : P → Aff) (q : Q → Aff) (w : X → Aff) : ∀ᶠ e in 𝓝[≠] (0 : ℝ), GW (p, q, mvw w e) := by
  unfold GW
  simp only [Filter.eventually_all (ι := P), Filter.eventually_all (ι := Q), Filter.eventually_all (ι := X)]
  intro i j x y
  by_cases h : x = y
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · have nz : -(nu x * nu y * (nu x - nu y)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (nu_pos x).ne' (nu_pos y).ne') (nu_ne (Ne.symm h)))
    filter_upwards [ev_fin (fin_roots (dt (p i + q j - w x) (w x - w y))
      (-nu x * ((w x).2.1 - (w y).2.1) - ((p i).2.1 + (q j).2.1 - (w x).2.1) * (nu x - nu y))
      (((p i).1 + (q j).1 - (w x).1) * (nu x ^ 2 - nu y ^ 2) + nu x ^ 2 * ((w x).1 - (w y).1)) _ (Or.inr (Or.inr nz)))] with e he _ h'
    refine he ?_
    show _ = _
    refine Eq.trans ?_ h'
    simp only [dt, mvw, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring

lemma two_pt {u v : Aff} (h : dt u v ≠ 0) {a b : ℝ × ℝ} (a1 : ev u a = 0) (a2 : ev v a = 0) (b1 : ev u b = 0) (b2 : ev v b = 0) : a = b := by
  simp only [ev, dt] at *
  refine Prod.ext ?_ ?_
  · refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left h)
    linear_combination v.2.1 * (a1 - b1) - u.2.1 * (a2 - b2)
  · refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left h)
    linear_combination u.1 * (a2 - b2) - v.1 * (a1 - b1)

lemma ev_sub (u v : Aff) (z : ℝ × ℝ) : ev (u - v) z = ev u z - ev v z := by simp only [ev, Prod.fst_sub, Prod.snd_sub]; ring
lemma ev_add (u v : Aff) (z : ℝ × ℝ) : ev (u + v) z = ev u z + ev v z := by simp only [ev, Prod.fst_add, Prod.snd_add]; ring

/-- the last move: the number `d` is added to every hub -/
def shf (K : Plane P Q X) (d : ℝ) : Plane P Q X := (K.1, K.2.1, fun x => ((K.2.2 x).1, (K.2.2 x).2.1, (K.2.2 x).2.2 + d))

section
variable [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] [Fintype R] [Nonempty R]

lemma F_shf (K : Plane P Q X) (d : ℝ) (y : X) (v : ℝ × ℝ) : F (shf K d) y v = F K y v - d := by simp only [F, shf, ev]; ring

/-- almost no `d` puts a given point on the curve -/
lemma off_pt (K : Plane P Q X) (v0 : ℝ × ℝ) : ∀ᶠ d in 𝓝[≠] (0 : ℝ), ¬ On (shf K d) v0 := by
  filter_upwards [ev_fin (Set.finite_range fun y => F K y v0)] with d hd ⟨_, y, hy⟩
  exact hd ⟨y, by rw [F_shf] at hy; show F K y v0 = d; linarith⟩

lemma off_corner (K : Plane P Q X) (r : R → Aff) (hr : GP r) :
    ∀ᶠ d in 𝓝[≠] (0 : ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ v, On (shf K d) v → ¬ (ev (r i) v = ev (r j) v ∧ ev (r i) v = ev (r k) v) := by
  simp only [Filter.eventually_all (ι := R)]; intro i j k
  by_cases h : (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ ∃ v, ev (r i) v = ev (r j) v ∧ ev (r i) v = ev (r k) v
  · obtain ⟨⟨a, b, c⟩, v0, h1, h2⟩ := h
    filter_upwards [off_pt K v0] with d hd _ _ _ v hv ⟨g1, g2⟩
    rw [one_pt (hr.g2 i j k a b c) g1 g2 h1 h2] at hv
    exact hd hv
  · exact Filter.Eventually.of_forall fun d a b c v _ g => h ⟨⟨a, b, c⟩, v, g⟩

lemma off_cross (K : Plane P Q X) (h : GX K.1 K.2.1) : ∀ᶠ d in 𝓝[≠] (0 : ℝ), ∀ i i' j j', i ≠ i' → j ≠ j' → ∀ v, On (shf K d) v →
    ¬ (ev (K.1 i) v = ev (K.1 i') v ∧ ev (K.2.1 j) v = ev (K.2.1 j') v) := by
  simp only [Filter.eventually_all (ι := P), Filter.eventually_all (ι := Q)]; intro i i' j j'
  by_cases hh : (i ≠ i' ∧ j ≠ j') ∧ ∃ v, ev (K.1 i) v = ev (K.1 i') v ∧ ev (K.2.1 j) v = ev (K.2.1 j') v
  · obtain ⟨a, v0, h1, h2⟩ := hh
    filter_upwards [off_pt K v0] with d hd _ _ v hv ⟨g1, g2⟩
    rw [two_pt (h i i' j j' a) (a := v) (b := v0) (by rw [ev_sub, g1, sub_self]) (by rw [ev_sub, g2, sub_self]) (by rw [ev_sub, h1, sub_self])
      (by rw [ev_sub, h2, sub_self])] at hv
    exact hd hv
  · exact Filter.Eventually.of_forall fun d a b v _ g => hh ⟨⟨a, b⟩, v, g⟩

/-- two hubs have only finitely many heights in common -/
lemma fin_ties {K : Plane P Q X} (h : GW K) : {s | ∃ x y, x ≠ y ∧ F K x (GG K s) = 0 ∧ F K y (GG K s) = 0}.Finite := by
  have : {s | ∃ x y, x ≠ y ∧ F K x (GG K s) = 0 ∧ F K y (GG K s) = 0} ⊆ ⋃ c : P × Q × X × X,
      {s | c.2.2.1 ≠ c.2.2.2 ∧ ev (K.1 c.1 + K.2.1 c.2.1 - K.2.2 c.2.2.1) (GG K s) = 0 ∧ ev (K.2.2 c.2.2.1 - K.2.2 c.2.2.2) (GG K s) = 0} := by
    rintro s ⟨x, y, hxy, h1, h2⟩
    obtain ⟨i, j, e⟩ := F_ex K x (GG K s)
    refine Set.mem_iUnion.mpr ⟨(i, j, x, y), hxy, ?_, ?_⟩
    · rw [ev_sub, ev_add, ← e, h1]
    · rw [ev_sub]; unfold F at h1 h2; linarith
  refine (Set.finite_iUnion fun c => Set.Subsingleton.finite ?_).subset this
  rintro s ⟨a, b, c⟩ u ⟨_, b', c'⟩
  exact congrArg Prod.snd (two_pt (h _ _ _ _ a) b c b' c')

/-- **Corollary 7 with the direction as first axis** -/
theorem cor7_up {K : Plane P Q X} (S : Up K) (M : Finset (P × Q × X)) (hM : ∀ m ∈ M, PMember K m) (hD : Disj M) :
    (M.card : ℝ) ≤ 4 * Fintype.card X + 39 * Real.sqrt (Fintype.card P * Fintype.card Q * Fintype.card X) := by
  have ok : ∀ {K : Plane P Q X}, Up K → (∀ m ∈ M, PMember K m) → ∀ᶠ K' in 𝓝 K, Up K' ∧ ∀ m ∈ M, PMember K' m := fun S hM =>
    (stay_up S).and (by rw [Filter.eventually_all_finset]; exact fun m hm => stay S (hM m hm))
  -- first move
  obtain ⟨K1, S1, M1, p1, q1⟩ : ∃ K1 : Plane P Q X, Up K1 ∧ (∀ m ∈ M, PMember K1 m) ∧ GP K1.1 ∧ GP K1.2.1 := by
    let φ : ℝ → Plane P Q X := fun e => (mvA K.1 e, mvA K.2.1 e, K.2.2)
    have c : ContinuousAt φ 0 := by simp only [φ]; unfold mvA; fun_prop
    have f0 : φ 0 = K := by
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl) <;> simp [φ, mvA]
    have t := c.tendsto; rw [f0] at t
    obtain ⟨e, ⟨a1, a2⟩, e1, e2, e3, e4, e5, e6⟩ := (((t.eventually (ok S hM)).filter_mono nhdsWithin_le_nhds).and ((gen1 K.1).and ((gen1 K.2.1).and
      ((gen2 K.1).and ((gen2 K.2.1).and ((gen3 K.1).and (gen3 K.2.1))))))).exists
    exact ⟨φ e, a1, a2, ⟨e1, e3, e5⟩, ⟨e2, e4, e6⟩⟩
  -- second move
  obtain ⟨K2, S2, M2, p2, q2, x2⟩ : ∃ K2 : Plane P Q X, Up K2 ∧ (∀ m ∈ M, PMember K2 m) ∧ GP K2.1 ∧ GP K2.2.1 ∧ GX K2.1 K2.2.1 := by
    let φ : ℝ → Plane P Q X := fun e => (K1.1, mvq K1.2.1 e, K1.2.2)
    have c : ContinuousAt φ 0 := by simp only [φ]; unfold mvq; fun_prop
    have f0 : φ 0 = K1 := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl); simp [φ, mvq]
    have t := c.tendsto; rw [f0] at t
    have g := GP.stay (p := fun K' : Plane P Q X => K'.2.1) (z := K1) (by fun_prop) q1
    obtain ⟨e, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := (((t.eventually ((ok S1 M1).and g)).filter_mono nhdsWithin_le_nhds).and (genX K1.1 K1.2.1 p1.g1)).exists
    exact ⟨φ e, a1, a2, p1, a3, a4⟩
  -- third move
  obtain ⟨K3, S3, M3, p3, q3, x3, w3⟩ : ∃ K3 : Plane P Q X, Up K3 ∧ (∀ m ∈ M, PMember K3 m) ∧ GP K3.1 ∧ GP K3.2.1 ∧ GX K3.1 K3.2.1 ∧ GW K3 := by
    let φ : ℝ → Plane P Q X := fun e => (K2.1, K2.2.1, mvw K2.2.2 e)
    have c : ContinuousAt φ 0 := by simp only [φ]; unfold mvw; fun_prop
    have f0 : φ 0 = K2 := by
      refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)); simp [φ, mvw]
    have t := c.tendsto; rw [f0] at t
    obtain ⟨e, ⟨a1, a2⟩, a4⟩ := (((t.eventually (ok S2 M2)).filter_mono nhdsWithin_le_nhds).and (genW K2.1 K2.2.1 K2.2.2)).exists
    exact ⟨φ e, a1, a2, p2, q2, x2, a4⟩
  -- the shift
  have c : ContinuousAt (shf K3) 0 := by unfold shf; fun_prop
  have f0 : shf K3 0 = K3 := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)); simp [shf]
  have t := c.tendsto; rw [f0] at t
  obtain ⟨d, ⟨S4, M4⟩, d1, d2, d3⟩ := (((t.eventually (ok S3 M3)).filter_mono nhdsWithin_le_nhds).and ((off_corner K3 _ p3).and ((off_corner K3 _ q3).and
    (off_cross K3 x3)))).exists
  refine cor7_gen S4 ⟨fun i j h => by_contra fun hn => p3.g1 i j hn h, fun i j h => by_contra fun hn => q3.g1 i j hn h, no_four p3.g3, no_four q3.g3, ?_, ?_, ?_, ?_⟩ M M4 hD
  · rintro s i j k a b c ⟨h1, h2, h3⟩
    exact d1 i j k a b c _ (GG_on S4 s) ⟨h1.trans h2.symm, h1.trans h3.symm⟩
  · rintro s i j k a b c ⟨h1, h2, h3⟩
    exact d2 i j k a b c _ (GG_on S4 s) ⟨h1.trans h2.symm, h1.trans h3.symm⟩
  · exact fun i i' j j' a b s => d3 i i' j j' a b _ (GG_on S4 s)
  · exact fin_ties (K := shf K3 d) fun i j x y hxy => by
      have := w3 i j x y hxy
      simpa only [dt, shf, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] using this
end

/-- **Corollary 7 of P833 holds.** -/
theorem corollary7 : Corollary7 := by
  intro P Q X _ _ _ K M ⟨e, he⟩ hM hD
  rcases M.eq_empty_or_nonempty with rfl | ⟨m0, _⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  haveI : Nonempty P := ⟨m0.1⟩
  haveI : Nonempty Q := ⟨m0.2.1⟩
  haveI : Nonempty X := ⟨m0.2.2⟩
  have e0 : e.1 ^ 2 + e.2 ^ 2 ≠ 0 := fun h => by
    have h1 : e.1 = 0 := by nlinarith [sq_nonneg e.1, sq_nonneg e.2]
    have h2 : e.2 = 0 := by nlinarith [sq_nonneg e.1, sq_nonneg e.2]
    have := he m0.1 m0.2.1 m0.2.2
    rw [h1, h2] at this; simp at this
  let d : ℝ × ℝ := (-e.2, e.1)
  let K' : Plane P Q X := (fun i => chg e d (K.1 i), fun j => chg e d (K.2.1 j), fun x => chg e d (K.2.2 x))
  have S : Up K' := fun i j x => by have := he i j x; simp only [K', chg]; linarith
  refine cor7_up S M (fun m hm => ?_) hD
  obtain ⟨v, h⟩ := hM m hm
  let v' : ℝ × ℝ := ((v.1 * e.1 + v.2 * e.2) / (e.1 ^ 2 + e.2 ^ 2), (e.1 * v.2 - e.2 * v.1) / (e.1 ^ 2 + e.2 ^ 2))
  have key : ∀ p : Aff, ev (chg e d p) v' = ev p v := fun p => by
    simp only [ev, chg, v', d]; field_simp; ring
  exact ⟨v', by simpa only [K', key] using h⟩

end Shapes.MThree
#print axioms Shapes.MThree.corollary7
