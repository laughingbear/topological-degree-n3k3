import Bend.EriDef
/-! # Edges of a facet: two at every corner; pairs in three facets; the choice of a triple -/
open Finset Module
namespace Shapes.Eri
variable {X : Finset V5} (hX : Pol X)

/-- **Two edges at every corner** of a facet with at least three corners -/
lemma two_edges (hX : Pol X) {Q : Finset V5} (hQ : Q ⊆ X) (h3 : 3 ≤ Q.card) {u : V5} (hu : u ∈ Q) :
    ∃ x x', x ≠ x' ∧ Ed Q u x ∧ Ed Q u x' := by
  classical
  obtain ⟨a, a0, a1⟩ := hX.corner u (hQ hu)
  let R := Q.erase u
  have hR : 1 < R.card := by rw [card_erase_of_mem hu]; omega
  have aR : ∀ z ∈ R, 0 < a z := fun z hz => a1 z (hQ (mem_of_mem_erase hz)) (ne_of_mem_erase hz)
  -- a form `b` with `b u = 0` that separates the directions
  let I := {p : V5 × V5 // p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2}
  haveI : Finite I := by
    apply Finite.of_injective (β := R × R) (fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩))
    intro p q h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  let w : I → V5 := fun p => a p.1.2 • p.1.1 - a p.1.1 • p.1.2
  let S : Submodule ℝ (Dual ℝ V5) := (Submodule.span ℝ {u}).dualAnnihilator
  have hS : ∀ b : Dual ℝ V5, b ∈ S ↔ b u = 0 := fun b => by
    rw [Submodule.mem_dualAnnihilator]
    exact ⟨fun h => h u (Submodule.mem_span_singleton_self u), fun h z hz => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz; rw [map_smul, h, smul_zero]⟩
  obtain ⟨b, bS, hb⟩ : ∃ b ∈ S, ∀ i : I, b (w i) ≠ 0 := by
    have key : ∀ i : I, ∃ b ∈ S, b (w i) ≠ 0 := by
      rintro ⟨⟨q, q'⟩, h1, h2, h3⟩
      by_contra! hno
      have hm : w ⟨⟨q, q'⟩, h1, h2, h3⟩ ∈ Submodule.span ℝ {u} := by
        rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := Submodule.span ℝ {u}), Submodule.mem_dualCoannihilator]
        exact fun φ hφ => hno φ hφ
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
      have hr' : r • u + (-a q') • q + (a q) • q' = 0 := by
        rw [hr]; simp only [w]; module
      have := hX.rel3 (hQ hu) (hQ (mem_of_mem_erase h1)) (hQ (mem_of_mem_erase h2)) (ne_of_mem_erase h1).symm
        (ne_of_mem_erase h2).symm h3 hr'
      exact (aR q h1).ne' this.2.2
    obtain ⟨φ, h1, h2⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists S (fun i => Dual.eval ℝ V5 (w i)) key
    exact ⟨φ, h1, h2⟩
  have bu := (hS b).mp bS
  have inj : ∀ q ∈ R, ∀ q' ∈ R, q ≠ q' → b q / a q ≠ b q' / a q' := by
    intro q h1 q' h2 h3 e
    refine hb ⟨⟨q, q'⟩, h1, h2, h3⟩ ?_
    rw [div_eq_div_iff (aR q h1).ne' (aR q' h2).ne'] at e
    simp only [w, map_sub, map_smul, smul_eq_mul]; linarith
  have edge : ∀ (c : Dual ℝ V5), c u = 0 → (∀ q ∈ R, ∀ q' ∈ R, q ≠ q' → c q / a q ≠ c q' / a q') →
      ∀ x ∈ R, (∀ z ∈ R, c x / a x ≤ c z / a z) → Ed Q u x := by
    intro c cu ci x hx hm
    refine ⟨hu, mem_of_mem_erase hx, (ne_of_mem_erase hx).symm, c - (c x / a x) • a, ?_, ?_, fun z hz h1 h2 => ?_⟩
    · simp [cu, a0]
    · simp [div_mul_cancel₀ _ (aR x hx).ne']
    · have zR : z ∈ R := mem_erase.mpr ⟨h1, hz⟩
      have := (hm z zR).lt_of_ne (ci x hx z zR h2.symm)
      rw [lt_div_iff₀ (aR z zR)] at this
      simpa using this
  obtain ⟨x, hx, hxm⟩ := exists_min_image R (fun z => b z / a z) (card_pos.mp (by omega))
  obtain ⟨x', hx', hxm'⟩ := exists_max_image R (fun z => b z / a z) (card_pos.mp (by omega))
  refine ⟨x, x', ?_, edge b bu inj x hx hxm, edge (-b) (by simp [bu]) ?_ x' hx' ?_⟩
  · rintro rfl
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hR
    exact inj p hp q hq hpq (le_antisymm ((hxm' p hp).trans (hxm q hq)) ((hxm' q hq).trans (hxm p hp)))
  · intro q h1 q' h2 h3 e
    apply inj q h1 q' h2 h3
    simpa [neg_div] using e
  · intro z hz
    simpa [neg_div] using hxm' z hz

/-- three forms that vanish at three independent vectors of `R⁵` satisfy a linear relation -/
lemma rel_forms {x y z : V5} (hi : LinearIndependent ℝ ![x, y, z]) {y₁ y₂ y₃ : Fm} (h1 : y₁ x = 0 ∧ y₁ y = 0 ∧ y₁ z = 0)
    (h2 : y₂ x = 0 ∧ y₂ y = 0 ∧ y₂ z = 0) (h3 : y₃ x = 0 ∧ y₃ y = 0 ∧ y₃ z = 0) :
    ∃ α β γ : ℝ, α • y₁ + β • y₂ + γ • y₃ = 0 ∧ ¬ (α = 0 ∧ β = 0 ∧ γ = 0) := by
  obtain ⟨W, hWd⟩ : ∃ W, W = Submodule.span ℝ (Set.range ![x, y, z]) := ⟨_, rfl⟩
  have hW : finrank ℝ W = 3 := by rw [hWd, finrank_span_eq_card hi]; simp
  have hA : finrank ℝ W.dualAnnihilator = 2 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [hW, show finrank ℝ V5 = 5 by simp] at this; omega
  have mem : ∀ f : Fm, (f x = 0 ∧ f y = 0 ∧ f z = 0) → (f : Dual ℝ V5) ∈ W.dualAnnihilator := by
    intro f ⟨b1, b2, b3⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    have : W ≤ LinearMap.ker f := by
      rw [hWd]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa using b1
      · simpa using b2
      · simpa using b3
    exact LinearMap.mem_ker.mp (this hv)
  have hn : ¬ LinearIndependent ℝ (![y₁, y₂, y₃] : Fin 3 → Dual ℝ V5) := fun h => by
    have h3' := finrank_span_eq_card h
    have : Submodule.span ℝ (Set.range (![y₁, y₂, y₃] : Fin 3 → Dual ℝ V5)) ≤ W.dualAnnihilator := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact mem _ h1
      · exact mem _ h2
      · exact mem _ h3
    have := Submodule.finrank_mono this
    rw [h3', hA] at this; simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨g 0, g 1, g 2, ?_, fun h => hi ?_⟩
  · rw [Fin.sum_univ_three] at hg
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hg
  · fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

/-- a form of a facet is not a combination with coefficients `≥ 0` of forms of two other facets -/
lemma comb_facet (hX : Pol X) {Q Q' Q'' : Finset V5} {f f' f'' : Fm} (F : Fac X Q) (F' : Fac X Q') (F'' : Fac X Q'')
    (n1 : Q ≠ Q') (n2 : Q ≠ Q'') (g' : ∀ x ∈ X, 0 ≤ f' x) (g'' : ∀ x ∈ X, 0 ≤ f'' x) (q : ∀ x, x ∈ Q ↔ x ∈ X ∧ f x = 0)
    (q' : ∀ x, x ∈ Q' ↔ x ∈ X ∧ f' x = 0) (q'' : ∀ x, x ∈ Q'' ↔ x ∈ X ∧ f'' x = 0) (w : 0 < f (∑ x ∈ X, x))
    {a b c : ℝ} (e : a • f + b • f' + c • f'' = 0) (ha : 0 < a) (hb : b ≤ 0) (hc : c ≤ 0) : False := by
  have ev : ∀ v, a * f v = (-b) * f' v + (-c) * f'' v := fun v => by
    have := congrArg (fun l : Fm => l v) e
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this; linarith
  rcases hb.lt_or_eq with hb | hb
  · refine n1 (Fac.eq_of_sub hX F F' fun v hv => ?_)
    obtain ⟨v1, v2⟩ := (q v).mp hv
    have := ev v; rw [v2, mul_zero] at this
    have t1 := mul_nonneg (by linarith : 0 ≤ -b) (g' v v1); have t2 := mul_nonneg (by linarith : 0 ≤ -c) (g'' v v1)
    exact (q' v).mpr ⟨v1, (mul_eq_zero.mp (by linarith : -b * f' v = 0)).resolve_left (by linarith)⟩
  rcases hc.lt_or_eq with hc | hc
  · refine n2 (Fac.eq_of_sub hX F F'' fun v hv => ?_)
    obtain ⟨v1, v2⟩ := (q v).mp hv
    have := ev v; rw [v2, mul_zero] at this
    have t1 := mul_nonneg (by linarith : 0 ≤ -b) (g' v v1); have t2 := mul_nonneg (by linarith : 0 ≤ -c) (g'' v v1)
    exact (q'' v).mpr ⟨v1, (mul_eq_zero.mp (by linarith : -c * f'' v = 0)).resolve_left (by linarith)⟩
  · have := ev (∑ x ∈ X, x)
    rw [hb, hc] at this
    have := mul_pos ha w; linarith

lemma no_zero_comb {a b c s t u : ℝ} (px : 0 < s) (py : 0 < t) (pz : 0 < u) (e : a * s + b * t + c * u = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : 0 < a + b + c) : False := by
  have q1 := mul_nonneg ha px.le; have q2 := mul_nonneg hb py.le; have q3 := mul_nonneg hc pz.le
  have a0 : a = 0 := (mul_eq_zero.mp (by linarith : a * s = 0)).resolve_right px.ne'
  have b0 : b = 0 := (mul_eq_zero.mp (by linarith : b * t = 0)).resolve_right py.ne'
  have c0 : c = 0 := (mul_eq_zero.mp (by linarith : c * u = 0)).resolve_right pz.ne'
  linarith

/-- the sign cases: `P a b c` stands for "`a, b, c` is a relation" -/
lemma sign_cases {P : ℝ → ℝ → ℝ → Prop} (neg : ∀ a b c, P a b c → P (-a) (-b) (-c)) (k1 : ∀ a b c, P a b c → 0 < a → b ≤ 0 → c ≤ 0 → False)
    (k2 : ∀ a b c, P a b c → 0 < b → a ≤ 0 → c ≤ 0 → False) (k3 : ∀ a b c, P a b c → 0 < c → a ≤ 0 → b ≤ 0 → False)
    (k0 : ∀ a b c, P a b c → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 < a + b + c → False) {a b c : ℝ} (h : P a b c) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h' := neg _ _ _ h
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    rcases lt_trichotomy c 0 with hc | hc | hc
  all_goals first
    | exact ⟨ha, hb, hc⟩
    | exact (k1 _ _ _ h (by linarith) (by linarith) (by linarith)).elim
    | exact (k2 _ _ _ h (by linarith) (by linarith) (by linarith)).elim
    | exact (k3 _ _ _ h (by linarith) (by linarith) (by linarith)).elim
    | exact (k1 _ _ _ h' (by linarith) (by linarith) (by linarith)).elim
    | exact (k2 _ _ _ h' (by linarith) (by linarith) (by linarith)).elim
    | exact (k3 _ _ _ h' (by linarith) (by linarith) (by linarith)).elim
    | exact (k0 _ _ _ h (by linarith) (by linarith) (by linarith) (by linarith)).elim
    | exact (k0 _ _ _ h' (by linarith) (by linarith) (by linarith) (by linarith)).elim

/-- three different facets have at most two common corners -/
lemma three_facets (hX : Pol X) {Q₁ Q₂ Q₃ : Finset V5} (h1 : Fac X Q₁) (h2 : Fac X Q₂) (h3 : Fac X Q₃)
    (h12 : Q₁ ≠ Q₂) (h13 : Q₁ ≠ Q₃) (h23 : Q₂ ≠ Q₃) {x y z : V5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a1 : x ∈ Q₁ ∧ y ∈ Q₁ ∧ z ∈ Q₁) (a2 : x ∈ Q₂ ∧ y ∈ Q₂ ∧ z ∈ Q₂) (a3 : x ∈ Q₃ ∧ y ∈ Q₃ ∧ z ∈ Q₃) : False := by
  obtain ⟨y₁, p1, q1, r1⟩ := id h1
  obtain ⟨y₂, p2, q2, r2⟩ := id h2
  obtain ⟨y₃, p3, q3, r3⟩ := id h3
  have ne0 : ∀ {Q : Finset V5} {y : Fm}, (∀ x, x ∈ Q ↔ x ∈ X ∧ y x = 0) → finrank ℝ (Submodule.span ℝ (Q : Set V5)) = 4 → y ≠ 0 := by
    rintro Q y q r rfl
    have : Q = X := by ext v; simp [q]
    rw [this, hX.full, finrank_top] at r
    simp at r
  obtain ⟨α, β, γ, hrel, hne⟩ := rel_forms (hX.indep3 (h1.sub a1.1) (h1.sub a1.2.1) (h1.sub a1.2.2) hxy hxz hyz)
    ⟨((q1 _).mp a1.1).2, ((q1 _).mp a1.2.1).2, ((q1 _).mp a1.2.2).2⟩ ⟨((q2 _).mp a2.1).2, ((q2 _).mp a2.2.1).2, ((q2 _).mp a2.2.2).2⟩
    ⟨((q3 _).mp a3.1).2, ((q3 _).mp a3.2.1).2, ((q3 _).mp a3.2.2).2⟩
  have w1 := hX.sum_pos p1 (ne0 q1 r1)
  have w2 := hX.sum_pos p2 (ne0 q2 r2)
  have w3 := hX.sum_pos p3 (ne0 q3 r3)
  refine hne (sign_cases (P := fun a b c => a • y₁ + b • y₂ + c • y₃ = 0) ?_ ?_ ?_ ?_ ?_ hrel)
  · intro a b c h
    have : (-a) • y₁ + (-b) • y₂ + (-c) • y₃ = -(a • y₁ + b • y₂ + c • y₃) := by module
    show (-a) • y₁ + (-b) • y₂ + (-c) • y₃ = 0
    rw [this, h, neg_zero]
  · exact fun a b c h => comb_facet hX h1 h2 h3 h12 h13 p2 p3 q1 q2 q3 w1 h
  · exact fun a b c h => comb_facet hX h2 h1 h3 h12.symm h23 p1 p3 q2 q1 q3 w2 (by rw [← h]; module)
  · exact fun a b c h => comb_facet hX h3 h1 h2 h13.symm h23.symm p1 p2 q3 q1 q2 w3 (by rw [← h]; module)
  · intro a b c h
    have := congrArg (fun l : Fm => l (∑ x ∈ X, x)) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
    exact no_zero_comb w1 w2 w3 this

/-- a pair of corners in three different facets is an edge of each facet that contains it -/
lemma edge_of_three (hX : Pol X) {Q₁ Q₂ Q₃ : Finset V5} (h1 : Fac X Q₁) (h2 : Fac X Q₂) (h3 : Fac X Q₃)
    (h12 : Q₁ ≠ Q₂) (h13 : Q₁ ≠ Q₃) (h23 : Q₂ ≠ Q₃) {x y : V5} (hxy : x ≠ y)
    (a1 : x ∈ Q₁ ∧ y ∈ Q₁) (a2 : x ∈ Q₂ ∧ y ∈ Q₂) (a3 : x ∈ Q₃ ∧ y ∈ Q₃) {Q : Finset V5} (hQ : Q ⊆ X)
    (hx : x ∈ Q) (hy : y ∈ Q) : Ed Q x y := by
  obtain ⟨y₁, p1, q1, _⟩ := id h1
  obtain ⟨y₂, p2, q2, _⟩ := id h2
  obtain ⟨y₃, p3, q3, _⟩ := id h3
  refine ⟨hx, hy, hxy, y₁ + y₂ + y₃, ?_, ?_, fun z hz hzx hzy => ?_⟩
  · simp [((q1 _).mp a1.1).2, ((q2 _).mp a2.1).2, ((q3 _).mp a3.1).2]
  · simp [((q1 _).mp a1.2).2, ((q2 _).mp a2.2).2, ((q3 _).mp a3.2).2]
  · have zX := hQ hz
    have t1 := p1 z zX; have t2 := p2 z zX; have t3 := p3 z zX
    simp only [LinearMap.add_apply]
    refine (by positivity : 0 ≤ y₁ z + y₂ z + y₃ z).lt_of_ne fun h => ?_
    exact three_facets hX h1 h2 h3 h12 h13 h23 hxy hzx.symm hzy.symm
      ⟨a1.1, a1.2, (q1 z).mpr ⟨zX, by linarith⟩⟩ ⟨a2.1, a2.2, (q2 z).mpr ⟨zX, by linarith⟩⟩ ⟨a3.1, a3.2, (q3 z).mpr ⟨zX, by linarith⟩⟩

/-- **The triple of a facet.**  `H` = a symmetric relation that holds only for edges of `Q`. -/
lemma exists_triple (hX : Pol X) {Q : Finset V5} (hQ : Q ⊆ X) (h5 : 5 ≤ Q.card) (H : V5 → V5 → Prop)
    (hs : ∀ x y, H x y → H y x) (hE : ∀ x ∈ Q, ∀ y ∈ Q, H x y → Ed Q x y) :
    ∃ v ∈ Q, ∃ x y, Ed Q x y ∧ v ≠ x ∧ v ≠ y ∧
      ((¬ H v x ∧ ¬ H v y ∧ ¬ H x y) ∨ (H v x ∧ H v y) ∨ (H v x ∧ H x y) ∨ (H v y ∧ H x y)) := by
  classical
  by_contra! hno
  have hno' : ∀ v ∈ Q, ∀ x y, Ed Q x y → v ≠ x → v ≠ y →
      (H v x ∨ H v y ∨ H x y) ∧ ¬ (H v x ∧ H v y) ∧ ¬ (H v x ∧ H x y) ∧ ¬ (H v y ∧ H x y) := by
    intro v hv x y h1 h2 h3
    have := hno v hv x y h1 h2 h3
    tauto
  -- every corner has at most one partner
  have one : ∀ x y y', x ∈ Q → y ∈ Q → y' ∈ Q → H x y → H x y' → y = y' := by
    intro x y y' hx hy hy' h1 h2
    by_contra hne
    have e := hE x hx y hy h1
    have e' := hE x hx y' hy' h2
    exact (hno' y' hy' x y e e'.2.2.1.symm (Ne.symm hne)).2.2.1 ⟨hs _ _ h2, h1⟩
  obtain ⟨u, hu⟩ : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, x', hxx, e, e'⟩ := two_edges hX hQ (by omega) hu
  -- one of the two edges is not in `H`
  obtain ⟨y, ey, hy⟩ : ∃ y, Ed Q u y ∧ ¬ H u y := by
    by_cases h : H u x
    · exact ⟨x', e', fun h' => hxx (one u x x' hu e.2.1 e'.2.1 h h')⟩
    · exact ⟨x, e, h⟩
  -- the other corners are partners of `u` or `y`
  have hc : 3 ≤ ((Q.erase u).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ey.2.2.1.symm, ey.2.1⟩), card_erase_of_mem hu]; omega
  have hm : ∀ v ∈ (Q.erase u).erase y, H u v ∨ H y v := fun v hv => by
    simp only [mem_erase] at hv
    rcases (hno' v hv.2.2 u y ey hv.2.1 hv.1).1 with h | h | h
    exacts [Or.inl (hs _ _ h), Or.inr (hs _ _ h), absurd h hy]
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp (by omega : 2 < ((Q.erase u).erase y).card)
  have Qm : ∀ v ∈ (Q.erase u).erase y, v ∈ Q := fun v hv => mem_of_mem_erase (mem_of_mem_erase hv)
  have yQ := ey.2.1
  rcases hm p hp with h1 | h1 <;> rcases hm q hq with h2 | h2 <;> rcases hm r hr with h3 | h3
  all_goals first
    | exact hpq (one u p q hu (Qm p hp) (Qm q hq) h1 h2)
    | exact hpr (one u p r hu (Qm p hp) (Qm r hr) h1 h3)
    | exact hqr (one u q r hu (Qm q hq) (Qm r hr) h2 h3)
    | exact hpq (one y p q yQ (Qm p hp) (Qm q hq) h1 h2)
    | exact hpr (one y p r yQ (Qm p hp) (Qm r hr) h1 h3)
    | exact hqr (one y q r yQ (Qm q hq) (Qm r hr) h2 h3)
end Shapes.Eri
