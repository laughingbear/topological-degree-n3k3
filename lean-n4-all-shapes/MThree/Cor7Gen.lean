import MThree.Arcs

/-!
# Corollary 7 in general position
-/
open Finset
namespace Shapes.MThree
open Shapes.Curve
variable {P Q X R : Type} [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] [Fintype R] [Nonempty R] {K : Plane P Q X}

/-- the members of one arc, in the order of height: two lists of walls, the first crossed before the second -/
lemma arc_walls (S : Up K) (G : Gen K) (N : Finset (P × Q × X)) (x : X) (s : P × Q × X → ℝ) (inj : Set.InjOn s N)
    (sp : ∀ m ∈ N, Alone K.1 m.1 (GG K (s m))) (sq : ∀ m ∈ N, Alone K.2.1 m.2.1 (GG K (s m)))
    (dif : ∀ m ∈ N, ∀ m' ∈ N, m ≠ m' → m.1 ≠ m'.1 ∧ m.2.1 ≠ m'.2.1) (lo hi : ℝ) (own : ∀ t, lo ≤ t → t ≤ hi → F K x (GG K t) = 0)
    (h1 : ∀ m ∈ N, lo ≤ s m) (h2 : ∀ m ∈ N, s m ≤ hi) :
    ∃ (k : ℕ) (W : Finset (P × P)) (E : Finset (Q × Q)), N.card ≤ 2 * k + 2 ∧ k ≤ 2 * W.card ∧ k ≤ 2 * E.card ∧
      (∀ w ∈ W, Wall K.1 w) ∧ (∀ z ∈ E, Wall K.2.1 z) ∧
      ∀ w ∈ W, ∀ z ∈ E, ∃ a b, lo ≤ a ∧ a < b ∧ b ≤ hi ∧ Tie K.1 w (GG K a) ∧ Tie K.2.1 z (GG K b) := by
  classical
  rcases N.eq_empty_or_nonempty with h0 | ⟨m0, hm0⟩
  · exact ⟨0, ∅, ∅, by rw [h0]; simp, by simp, by simp, by simp, by simp, by simp⟩
  have ci : (N.image s).card = N.card := card_image_of_injOn inj
  let r := (N.image s).orderEmbOfFin ci
  have hr : ∀ n, ∃ m ∈ N, s m = r n := fun n => mem_image.mp (orderEmbOfFin_mem _ ci n)
  choose μ μN μr using hr
  let σ : ℕ → P × Q × X := fun n => if h : n < N.card then μ ⟨n, h⟩ else m0
  have σN : ∀ n, σ n ∈ N := fun n => by simp only [σ]; split_ifs; exacts [μN _, hm0]
  have σlt : ∀ n, n + 1 < N.card → s (σ n) < s (σ (n + 1)) := fun n h => by
    simp only [σ, dif_pos h, dif_pos (show n < N.card by omega)]
    rw [μr, μr]
    exact r.strictMono (by simp [Fin.lt_def])
  have σne : ∀ n, n + 1 < N.card → σ n ≠ σ (n + 1) := fun n h e => by have := σlt n h; rw [e] at this; exact lt_irrefl _ this
  let k := (N.card - 1) / 2
  have hk : 2 * k + 1 ≤ N.card := by have : 0 < N.card := card_pos.mpr ⟨m0, hm0⟩; simp only [k]; omega
  obtain ⟨W, W1, W2⟩ := walls_on S (x := x) G.ip G.cp k (fun n => s (σ n)) (fun n => (σ n).1) (fun n hn => σlt n (by omega))
    (fun n hn => (dif _ (σN _) _ (σN _) (σne n (by omega))).1) (fun n _ => sp _ (σN n))
    (fun u a b => own u ((h1 _ (σN _)).trans a) (b.trans (h2 _ (σN _))))
  obtain ⟨E, E1, E2⟩ := walls_on S (x := x) G.iq G.cq k (fun n => s (σ (k + n))) (fun n => (σ (k + n)).2.1) (fun n hn => σlt (k + n) (by omega))
    (fun n hn => (dif _ (σN _) _ (σN _) (σne (k + n) (by omega))).2) (fun n _ => sq _ (σN _))
    (fun u a b => own u ((h1 _ (σN _)).trans a) (b.trans (h2 _ (σN _))))
  refine ⟨k, W, E, by simp only [k]; omega, W1, E1, fun w hw => (W2 w hw).1, fun z hz => (E2 z hz).1, fun w hw z hz => ?_⟩
  obtain ⟨_, a, a1, a2, a3⟩ := W2 w hw
  obtain ⟨_, b, b1, b2, b3⟩ := E2 z hz
  exact ⟨a, b, (h1 _ (σN _)).trans a1.le, a2.trans b1, b2.le.trans (h2 _ (σN _)), a3, b3⟩

/-- **Corollary 7 in general position** -/
theorem cor7_gen (S : Up K) (G : Gen K) (M : Finset (P × Q × X)) (hM : ∀ m ∈ M, PMember K m) (hD : Disj M) :
    (M.card : ℝ) ≤ 4 * Fintype.card X + 39 * Real.sqrt (Fintype.card P * Fintype.card Q * Fintype.card X) := by
  classical
  have hv : ∀ m ∈ M, ∃ s, Alone K.1 m.1 (GG K s) ∧ Alone K.2.1 m.2.1 (GG K s) ∧ Str K m.2.2 s := fun m hm => by
    obtain ⟨v, a, b, c, d⟩ := hM m hm
    obtain ⟨e1, e2⟩ := mem_str S (Alone.le a) (Alone.le b) c d
    refine ⟨v.2, ?_, ?_, e2⟩
    · rw [← e1]; exact a
    · rw [← e1]; exact b
  choose! s sp sq ss using hv
  have single : ∀ {R : Type} [Fintype R] {p : R → Aff} {i j : R} {v}, Alone p i v → Alone p j v → i = j := fun {R _ p i j v} h h' => by
    by_contra hn
    exact lt_asymm (h j (Ne.symm hn)) (h' i hn)
  have inj : Set.InjOn s M := fun m hm m' hm' e =>
    Prod.ext (single (sp m hm) (e ▸ sp m' hm')) (Prod.ext (single (sq m hm) (e ▸ sq m' hm')) ((ss m' hm').uniq (e ▸ (ss m hm).1)))
  -- same arc
  let Rl : P × Q × X → P × Q × X → Prop := fun m m' => m.2.2 = m'.2.2 ∧ ∀ t, min (s m) (s m') ≤ t → t ≤ max (s m) (s m') → F K m.2.2 (GG K t) = 0
  have rf : ∀ m ∈ M, Rl m m := fun m hm => ⟨rfl, fun t a b => by
    rw [min_self] at a; rw [max_self] at b; rw [le_antisymm b a]; exact (ss m hm).1⟩
  have sy : ∀ {m m'}, Rl m m' → Rl m' m := fun h => ⟨h.1.symm, fun t a b => by rw [← h.1]; exact h.2 t (by rwa [min_comm]) (by rwa [max_comm])⟩
  have tr : ∀ {m m' m''}, Rl m m' → Rl m' m'' → Rl m m'' := fun {m m' m''} h h' => ⟨h.1.trans h'.1, fun t a b => by
    rcases min_le_iff.mp a with a | a <;> rcases le_max_iff.mp b with b | b
    · rw [le_antisymm b a]; exact h.2 _ (min_le_left _ _) (le_max_left _ _)
    · rcases le_total t (s m') with c | c
      · exact h.2 t ((min_le_left _ _).trans a) (c.trans (le_max_right _ _))
      · rw [h.1]; exact h'.2 t ((min_le_left _ _).trans c) (b.trans (le_max_right _ _))
    · rcases le_total t (s m') with c | c
      · rw [h.1]; exact h'.2 t ((min_le_right _ _).trans a) (c.trans (le_max_left _ _))
      · exact h.2 t ((min_le_right _ _).trans c) (b.trans (le_max_left _ _))
    · rw [le_antisymm b a, h.1]; exact h'.2 _ (min_le_right _ _) (le_max_right _ _)⟩
  let cls : P × Q × X → Finset (P × Q × X) := fun a => M.filter fun m => Rl m a
  -- the lowest member of each arc
  let A := M.filter fun a => ∀ m ∈ M, Rl m a → s a ≤ s m
  have hA : ∀ a ∈ A, a ∈ M ∧ ∀ m ∈ M, Rl m a → s a ≤ s m := fun a ha => mem_filter.mp ha
  have cov : M ⊆ A.biUnion cls := fun m hm => by
    obtain ⟨a, ha, hmin⟩ := (M.filter fun m' => Rl m' m).exists_min_image s ⟨m, mem_filter.mpr ⟨hm, rf m hm⟩⟩
    obtain ⟨a1, a2⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨a1, fun m' h1 h2 => hmin m' (mem_filter.mpr ⟨h1, tr h2 a2⟩)⟩, mem_filter.mpr ⟨hm, sy a2⟩⟩
  have last : ∀ a ∈ A, ∃ m ∈ cls a, ∀ m' ∈ cls a, s m' ≤ s m := fun a ha => (cls a).exists_max_image s ⟨a, mem_filter.mpr ⟨(hA a ha).1, rf a (hA a ha).1⟩⟩
  choose! la la1 la2 using last
  have own : ∀ a ∈ A, ∀ t, s a ≤ t → t ≤ s (la a) → F K a.2.2 (GG K t) = 0 := fun a ha t h1 h2 =>
    (sy (mem_filter.mp (la1 a ha)).2).2 t ((min_le_left _ _).trans h1) (h2.trans (le_max_right _ _))
  -- Lemma A: number of arcs
  have cA : A.card ≤ 2 * Fintype.card X := by
    have iA : Set.InjOn s A := inj.mono fun a ha => (hA a ha).1
    rw [← card_image_of_injOn iA]
    have hb : ∀ u ∈ A.image s, ∃ a ∈ A, s a = u := fun u hu => mem_image.mp hu
    choose! b b1 b2 using hb
    haveI : Nonempty (P × Q × X) := inferInstance
    refine arcs_le S G _ (fun u => (b u).2.2) (fun u hu => ?_) fun u hu u' hu' l e => ?_
    · have := ss (b u) (hA _ (b1 u hu)).1; rwa [b2 u hu] at this
    · by_contra hn
      push Not at hn
      have h1 := (hA _ (b1 u hu)).1
      have h2 := (hA _ (b1 u' hu')).1
      have : Rl (b u) (b u') := ⟨e, fun t a c => by
        rw [b2 u hu, b2 u' hu', min_eq_left l.le] at a; rw [b2 u hu, b2 u' hu', max_eq_right l.le] at c
        rcases a.eq_or_lt with rfl | a
        · have := (ss _ h1).1; rwa [b2 u hu] at this
        rcases c.eq_or_lt with rfl | c
        · have := (ss _ h2).1; rwa [b2 t hu', ← e] at this
        exact hn t a c⟩
      have := (hA _ (b1 u' hu')).2 _ h1 this
      rw [b2 u hu, b2 u' hu'] at this; linarith
  -- the arcs are apart
  have dis : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → s (la a) < s b ∨ s (la b) < s a := by
    have half : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → s a ≤ s b → s (la a) < s b := fun a ha b hb hne l => by
      by_contra hh; push Not at hh
      have o := own a ha (s b) l hh
      have e := (ss b (hA b hb).1).uniq o
      have : Rl a b := ⟨e, fun t h1 h2 => own a ha t (by rwa [min_eq_left l] at h1) ((by rwa [max_eq_right l] at h2 : t ≤ s b).trans hh)⟩
      have := (hA b hb).2 a (hA a ha).1 this
      exact hne (inj (hA a ha).1 (hA b hb).1 (le_antisymm l this))
    intro a ha b hb hne
    rcases le_total (s a) (s b) with h | h
    · exact Or.inl (half a ha b hb hne h)
    · exact Or.inr (half b hb a ha hne.symm h)
  have wl : ∀ a ∈ A, _ := fun a ha => arc_walls S G (cls a) a.2.2 s (inj.mono fun m hm => (mem_filter.mp hm).1)
    (fun m hm => sp m (mem_filter.mp hm).1) (fun m hm => sq m (mem_filter.mp hm).1) (fun m hm m' hm' hne => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hm
      obtain ⟨h1', h2'⟩ := mem_filter.mp hm'
      obtain ⟨_, b, c⟩ := hD m h1 m' h1' hne
      exact ⟨fun h => b ⟨h, h2.1.trans h2'.1.symm⟩, fun h => c ⟨h, h2.1.trans h2'.1.symm⟩⟩) (s a) (s (la a)) (own a ha)
    (fun m hm => (hA a ha).2 m (mem_filter.mp hm).1 (mem_filter.mp hm).2) (la2 a ha)
  choose! k W E h1 h2 h3 h4 h5 h6 using wl
  let WP : Finset (P × P) := univ.filter fun w => Wall K.1 w
  let WQ : Finset (Q × Q) := univ.filter fun w => Wall K.2.1 w
  have cP : WP.card ≤ 3 * Fintype.card P := card_walls G.fp G.ip _ fun w hw => (mem_filter.mp hw).2
  have cQ : WQ.card ≤ 3 * Fintype.card Q := card_walls G.fq G.iq _ fun w hw => (mem_filter.mp hw).2
  have dc : ∑ x ∈ A, (W x).card * (E x).card ≤ 45 * (Fintype.card P * Fintype.card Q) := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := WP ×ˢ WQ) (fun x e => e ∈ W x ×ˢ E x)
    have a : ∀ x ∈ A, (W x).card * (E x).card ≤ ((WP ×ˢ WQ).bipartiteAbove (fun x e => e ∈ W x ×ˢ E x) x).card := fun x hx => by
      rw [← card_product]
      refine card_le_card fun e he => mem_filter.mpr ⟨?_, he⟩
      obtain ⟨q1, q2⟩ := mem_product.mp he
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h4 x hx _ q1⟩, mem_filter.mpr ⟨mem_univ _, h5 x hx _ q2⟩⟩
    have b : ∀ e ∈ WP ×ˢ WQ, (A.bipartiteBelow (fun x e => e ∈ W x ×ˢ E x) e).card ≤ 5 := fun e he => by
      obtain ⟨q1, q2⟩ := mem_product.mp he
      have g1 := (mem_filter.mp q1).2.1
      have g2 := (mem_filter.mp q2).2.1
      refine five S g1 g2 (G.off _ _ _ _ (fun h => by rw [h] at g1; exact lt_irrefl _ g1) (fun h => by rw [h] at g2; exact lt_irrefl _ g2)) _ s (fun a => s (la a))
        (fun a ha b hb hne => dis a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne) fun x hx => ?_
      obtain ⟨xA, hx⟩ := mem_filter.mp hx
      obtain ⟨r1, r2⟩ := mem_product.mp hx
      exact h6 x xA _ r1 _ r2
    calc ∑ x ∈ A, (W x).card * (E x).card ≤ _ := sum_le_sum fun x hx => a x hx
      _ = _ := e
      _ ≤ (WP ×ˢ WQ).card • 5 := sum_le_card_nsmul _ _ _ b
      _ ≤ 45 * (Fintype.card P * Fintype.card Q) := by
        rw [card_product, smul_eq_mul]
        have := Nat.mul_le_mul cP cQ
        nlinarith
  have sq : ∑ x ∈ A, (k x : ℝ) ^ 2 ≤ 180 * (Fintype.card P * Fintype.card Q) := by
    have : ∑ x ∈ A, k x ^ 2 ≤ 4 * ∑ x ∈ A, (W x).card * (E x).card := by
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      have := Nat.mul_le_mul (h2 x hx) (h3 x hx)
      nlinarith
    have : ∑ x ∈ A, k x ^ 2 ≤ 180 * (Fintype.card P * Fintype.card Q) := by omega
    exact_mod_cast this
  have cs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => (k x : ℝ))
  have cA' : (A.card : ℝ) ≤ 2 * Fintype.card X := by exact_mod_cast cA
  set B : ℝ := Fintype.card P * Fintype.card Q * Fintype.card X with hB
  have B0 : 0 ≤ B := by positivity
  have c2 : (∑ x ∈ A, (k x : ℝ)) ^ 2 ≤ 360 * B := by
    refine cs.trans ((mul_le_mul cA' sq (by positivity) (by positivity)).trans (le_of_eq ?_))
    rw [hB]; ring
  have c3 : 2 * ∑ x ∈ A, (k x : ℝ) ≤ 39 * Real.sqrt B := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt B0]
    nlinarith
  have c1 : M.card ≤ ∑ x ∈ A, (2 * k x + 2) :=
    (card_le_card cov).trans (card_biUnion_le.trans (sum_le_sum fun x hx => h1 x hx))
  have c1' : (M.card : ℝ) ≤ ∑ x ∈ A, (2 * (k x : ℝ) + 2) := by exact_mod_cast c1
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at c1'
  linarith
end Shapes.MThree
#print axioms Shapes.MThree.cor7_gen
