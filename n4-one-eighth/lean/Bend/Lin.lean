import Bend.Coord

/-!
# Theorem 4 of P1062 in good coordinates
-/
open Finset Filter Topology
namespace Shapes.Bend

variable {A B X : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq X]

/-- what a member `m = (i, j, l)` with the function `(s, τ, 1, σ; κ)` satisfies; `Y` = the hubs that are looked at -/
structure Mem (Y : Finset X) (a : A → V4) (b : B → V4) (x : X → V4) (m : A × B × X) (s τ σ κ : ℝ) : Prop where
  a0 : lo s σ (a m.1) + τ * (a m.1).2.1 + κ = 0
  b0 : lo s σ (b m.2.1) + τ * (b m.2.1).2.1 - κ = 0
  x0 : lo s σ (x m.2.2) + τ * (x m.2.2).2.1 = 0
  ap : ∀ i, i ≠ m.1 → 0 < lo s σ (a i) + τ * (a i).2.1 + κ
  bp : ∀ i, i ≠ m.2.1 → 0 < lo s σ (b i) + τ * (b i).2.1 - κ
  xY : m.2.2 ∈ Y
  xp : ∀ i ∈ Y, i ≠ m.2.2 → 0 < lo s σ (x i) + τ * (x i).2.1
  xs : (x m.2.2).2.1 < 0
  hs : 0 < (a m.1).2.1 + (b m.2.1).2.1
  xl : 0 < (x m.2.2).2.2.2
  hl : 0 < (a m.1).2.2.2 + (b m.2.1).2.2.2

namespace Mem
variable {Y : Finset X} {a : A → V4} {b : B → V4} {x : X → V4} {m m' m'' : A × B × X} {s τ σ κ s' τ' σ' κ' s'' τ'' σ'' κ'' : ℝ}
omit [Fintype A] [Fintype B] in
lemma a1 (h : Mem Y a b x m s τ σ κ) (i : A) : 0 ≤ lo s σ (a i) + τ * (a i).2.1 + κ := by
  by_cases e : i = m.1
  · rw [e, h.a0]
  · exact (h.ap i e).le
omit [Fintype A] [Fintype B] in
lemma b1 (h : Mem Y a b x m s τ σ κ) (i : B) : 0 ≤ lo s σ (b i) + τ * (b i).2.1 - κ := by
  by_cases e : i = m.2.1
  · rw [e, h.b0]
  · exact (h.bp i e).le
omit [Fintype A] [Fintype B] in
lemma x1 (h : Mem Y a b x m s τ σ κ) (i : X) (hi : i ∈ Y) : 0 ≤ lo s σ (x i) + τ * (x i).2.1 := by
  by_cases e : i = m.2.2
  · rw [e, h.x0]
  · exact (h.xp i hi e).le

omit [Fintype A] [Fintype B] in
/-- the point where the segment from the hub to the edge `ab` crosses the plane: a support point of the convex function `σ(s)` -/
lemma supp (h : Mem Y a b x m s τ σ κ) : ∃ e1 e3 e4 : ℝ, 0 < e4 ∧ s * e1 + e3 + σ * e4 = 0 ∧
    ∀ {m' : A × B × X} {s' τ' σ' κ' : ℝ}, Mem Y a b x m' s' τ' σ' κ' → 0 ≤ s' * e1 + e3 + σ' * e4 := by
  set v := (a m.1).2.1 + (b m.2.1).2.1 with hv
  set w := -(x m.2.2).2.1 with hw
  have v0 := h.hs
  have w0 : 0 < w := by have := h.xs; linarith
  refine ⟨v * (x m.2.2).1 + w * ((a m.1).1 + (b m.2.1).1), v * (x m.2.2).2.2.1 + w * ((a m.1).2.2.1 + (b m.2.1).2.2.1),
    v * (x m.2.2).2.2.2 + w * ((a m.1).2.2.2 + (b m.2.1).2.2.2), by have := mul_pos v0 h.xl; have := mul_pos w0 h.hl; linarith, ?_, ?_⟩
  · have e1 := h.a0; have e2 := h.b0; have e3 := h.x0
    unfold lo at e1 e2 e3
    have : v * (s * (x m.2.2).1 + (x m.2.2).2.2.1 + σ * (x m.2.2).2.2.2 + τ * (x m.2.2).2.1) +
      w * ((s * (a m.1).1 + (a m.1).2.2.1 + σ * (a m.1).2.2.2 + τ * (a m.1).2.1 + κ) + (s * (b m.2.1).1 + (b m.2.1).2.2.1 + σ * (b m.2.1).2.2.2 + τ * (b m.2.1).2.1 - κ)) = 0 := by
      rw [e1, e2, e3]; ring
    rw [← this, hw, hv]; ring
  · intro m' s' τ' σ' κ' h'
    have e1 := h'.a1 m.1; have e2 := h'.b1 m.2.1; have e3 := h'.x1 m.2.2 h.xY
    unfold lo at e1 e2 e3
    have := add_nonneg (mul_nonneg v0.le e3) (mul_nonneg w0.le (add_nonneg e1 e2))
    refine this.trans (le_of_eq ?_)
    rw [hw, hv]; ring

omit [Fintype A] [Fintype B] in
lemma chord (h : Mem Y a b x m s τ σ κ) (h' : Mem Y a b x m' s' τ' σ' κ') (h'' : Mem Y a b x m'' s'' τ'' σ'' κ'') (l : s < s') (l' : s' < s'') :
    σ' * (s'' - s) ≤ σ * (s'' - s') + σ'' * (s' - s) := by
  obtain ⟨e1, e3, e4, p, z, f⟩ := h'.supp
  have f1 := mul_nonneg (sub_pos.mpr l').le (f h)
  have f2 := mul_nonneg (sub_pos.mpr l).le (f h'')
  refine le_of_mul_le_mul_right ?_ p
  have z' : σ' * e4 = -(s' * e1 + e3) := by linarith
  have : σ' * (s'' - s) * e4 = -(s' * e1 + e3) * (s'' - s) := by rw [← z']; ring
  rw [this]; nlinarith

omit [Fintype A] [Fintype B] in
/-- two members with the same `s` are equal -/
lemma inj (h : Mem Y a b x m s τ σ κ) (h' : Mem Y a b x m' s τ' σ' κ') : m = m' := by
  have e : σ = σ' := by
    obtain ⟨e1, e3, e4, p, z, f⟩ := h.supp
    obtain ⟨e1', e3', e4', p', z', f'⟩ := h'.supp
    have q := f h'; have q' := f' h
    have r : 0 ≤ (σ' - σ) * e4 := by linarith
    have r' : 0 ≤ (σ - σ') * e4' := by linarith
    have := nonneg_of_mul_nonneg_left r p
    have := nonneg_of_mul_nonneg_left r' p'
    linarith
  subst e
  have t : ∀ {m m' : A × B × X} {τ κ τ' κ' : ℝ}, Mem Y a b x m s τ σ κ → Mem Y a b x m' s τ' σ κ' → τ ≤ τ' := by
    intro m m' τ κ τ' κ' h h'
    have q1 := h'.a1 m.1; have q2 := h'.b1 m.2.1; have q3 := h.a0; have q4 := h.b0
    have : 0 ≤ (τ' - τ) * ((a m.1).2.1 + (b m.2.1).2.1) := by linarith
    have := nonneg_of_mul_nonneg_left this h.hs
    linarith
  have e := le_antisymm (t h h') (t h' h)
  subst e
  have q1 := h'.a1 m.1; have q2 := h'.b1 m.2.1; have q3 := h.a0; have q4 := h.b0
  have e : κ = κ' := by linarith
  subst e
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · by_contra hc; exact absurd h.a0 (h'.ap _ hc).ne'
  · by_contra hc; exact absurd h.b0 (h'.bp _ hc).ne'
  · by_contra hc; exact absurd h.x0 (h'.xp _ h.xY hc).ne'
end Mem

/-- the family in the order of the curve -/
theorem seq (Y : Finset X) (a : A → V4) (b : B → V4) (x : X → V4) (M : ℕ) (m : ℕ → A × B × X) (s τ σ κ : ℕ → ℝ) (h : ∀ k, k < M → Mem Y a b x (m k) (s k) (τ k) (σ k) (κ k))
    (mono : ∀ i j, i < j → j < M → s i < s j)
    (fa : ∀ i j, i < M → j < M → (m i).2.2 = (m j).2.2 → (m i).1 = (m j).1 → i = j)
    (fb : ∀ i j, i < M → j < M → (m i).2.2 = (m j).2.2 → (m i).2.1 = (m j).2.1 → i = j)
    (fx : ∀ i j, i < M → j < M → (m i).1 = (m j).1 → (m i).2.1 = (m j).2.1 → i = j) :
    (M : ℝ) ≤ 500 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt ((range M).image fun k => (m k).2.2).card := by
  classical
  have ch : ∀ i j k, i < j → j < k → k < M → σ j * (s k - s i) ≤ σ i * (s k - s j) + σ k * (s j - s i) := fun i j k h1 h2 h3 =>
    (h i (by omega)).chord (h j (by omega)) (h k h3) (mono i j h1 (by omega)) (mono j k h2 h3)
  -- the two extra corners
  obtain ⟨W, W0, Wa, Wb⟩ : ∃ W : ℝ, 0 < W ∧ (∀ i, 0 < W + (a i).2.1) ∧ ∀ i, 0 < W + (b i).2.1 := by
    have e : ∀ᶠ W : ℝ in atTop, 0 < W ∧ (∀ i, 0 < W + (a i).2.1) ∧ ∀ i, 0 < W + (b i).2.1 := by
      refine (eventually_gt_atTop 0).and ((eventually_all.mpr fun i => ?_).and (eventually_all.mpr fun i => ?_))
      · filter_upwards [eventually_gt_atTop (-(a i).2.1)] with W h; linarith
      · filter_upwards [eventually_gt_atTop (-(b i).2.1)] with W h; linarith
    exact e.exists
  obtain ⟨L, La, Lb⟩ : ∃ L : ℝ, (∀ k ∈ range M, 0 < L + τ k * W + κ k) ∧ ∀ k ∈ range M, 0 < L + τ k * W - κ k := by
    have e : ∀ᶠ L : ℝ in atTop, (∀ k ∈ range M, 0 < L + τ k * W + κ k) ∧ ∀ k ∈ range M, 0 < L + τ k * W - κ k := by
      refine ((eventually_all_finset _).mpr fun i _ => ?_).and ((eventually_all_finset _).mpr fun i _ => ?_)
      · filter_upwards [eventually_gt_atTop (-(τ i * W + κ i))] with W h; linarith
      · filter_upwards [eventually_gt_atTop (-(τ i * W - κ i))] with W h; linarith
    exact e.exists
  let α : Option A → V4 := fun o => o.elim (0, W, L, 0) a
  let β : Option B → V4 := fun o => o.elim (0, W, L, 0) b
  have αp : ∀ k, k < M → ∀ i, i ≠ some (m k).1 → 0 < lo (s k) (σ k) (α i) + τ k * (α i).2.1 + κ k := fun k hk i hi => by
    cases i with
    | none => have := La k (mem_range.mpr hk); simpa [α, lo] using this
    | some i => exact (h k hk).ap i fun e => hi (by rw [e])
  have βp : ∀ k, k < M → ∀ i, i ≠ some (m k).2.1 → 0 < lo (s k) (σ k) (β i) + τ k * (β i).2.1 - κ k := fun k hk i hi => by
    cases i with
    | none => have := Lb k (mem_range.mpr hk); simpa [β, lo] using this
    | some i => exact (h k hk).bp i fun e => hi (by rw [e])
  have α0 : ∀ k, k < M → lo (s k) (σ k) (α (some (m k).1)) + τ k * (α (some (m k).1)).2.1 + κ k = 0 := fun k hk => (h k hk).a0
  have β0 : ∀ k, k < M → lo (s k) (σ k) (β (some (m k).2.1)) + τ k * (β (some (m k).2.1)).2.1 - κ k = 0 := fun k hk => (h k hk).b0
  have α1 : ∀ k, k < M → ∀ i, 0 ≤ lo (s k) (σ k) (α i) + τ k * (α i).2.1 + κ k := fun k hk i => by
    by_cases e : i = some (m k).1
    · rw [e, α0 k hk]
    · exact (αp k hk i e).le
  have β1 : ∀ k, k < M → ∀ i, 0 ≤ lo (s k) (σ k) (β i) + τ k * (β i).2.1 - κ k := fun k hk i => by
    by_cases e : i = some (m k).2.1
    · rw [e, β0 k hk]
    · exact (βp k hk i e).le
  have mg : ∀ k, k < M → 0 < (α (some (m k).1)).2.1 + (β (some (m k).2.1)).2.1 := fun k hk => (h k hk).hs
  have top0 : ∀ k, k < M → ∀ i j, 0 < (α i).2.1 + (β j).2.1 → (i, j) ≠ (some (m k).1, some (m k).2.1) →
      TT s σ α β 0 0 0 k i j < TT s σ α β 0 0 0 k (some (m k).1) (some (m k).2.1) := by
    intro k hk i j g ne
    have e : TT s σ α β 0 0 0 k (some (m k).1) (some (m k).2.1) = τ k := by
      unfold TT
      rw [div_eq_iff (mg k hk).ne']
      have := α0 k hk; have := β0 k hk; linarith
    rw [e]; unfold TT
    rw [div_lt_iff₀ g]
    have q1 := α1 k hk i; have q2 := β1 k hk j
    have : 0 < (lo (s k) (σ k) (α i) + τ k * (α i).2.1 + κ k) + (lo (s k) (σ k) (β j) + τ k * (β j).2.1 - κ k) := by
      by_cases hi : i = some (m k).1
      · have : j ≠ some (m k).2.1 := fun h => ne (by rw [hi, h])
        have := βp k hk j this; linarith
      · have := αp k hk i hi; linarith
    simp only [Pi.zero_apply, mul_zero, add_zero]
    linarith
  obtain ⟨d, d', ε, ε0, dp, dp', ne, top⟩ := move M s σ α β (fun k => some (m k).1) (fun k => some (m k).2.1) top0
  let S : Run A B X M :=
    { good := fun i j => 0 < (α i).2.1 + (β j).2.1
      T := TT s σ α β d d' ε
      a := fun k => (m k).1
      b := fun k => (m k).2.1
      x := fun k => (m k).2.2
      gA := fun j => by cases j with
        | none => show 0 < W + W; linarith
        | some j => exact Wb j
      gB := fun i => by cases i with
        | none => show 0 < W + W; linarith
        | some i => show 0 < (a i).2.1 + W; have := Wa i; linarith
      ex := fun k hk i j i' j' g g' l => by
        have p1 := fun i => mul_pos ε0 (dp i)
        have p2 := fun i => mul_pos ε0 (dp' i)
        exact lp (t := τ k) (κ := κ k) g g' l (by have := α1 k hk i; have := p1 i; linarith) (by have := α1 k hk i'; have := p1 i'; linarith)
          (by have := β1 k hk j; have := p2 j; linarith) (by have := β1 k hk j'; have := p2 j'; linarith)
      ne := ne
      pA := fun j i i' g g' k1 k2 k3 k4 l1 l2 l3 l4 => by
        have := noalt mono ch (fun k => TT s σ α β d d' ε k i j - TT s σ α β d d' ε k i' j)
          (-((α i).1 + (β j).1) / ((α i).2.1 + (β j).2.1) + ((α i').1 + (β j).1) / ((α i').2.1 + (β j).2.1))
          (-((α i).2.2.2 + (β j).2.2.2) / ((α i).2.1 + (β j).2.1) + ((α i').2.2.2 + (β j).2.2.2) / ((α i').2.1 + (β j).2.1))
          (-((α i).2.2.1 + ε * d i + ((β j).2.2.1 + ε * d' j)) / ((α i).2.1 + (β j).2.1) + ((α i').2.2.1 + ε * d i' + ((β j).2.2.1 + ε * d' j)) / ((α i').2.1 + (β j).2.1))
          (fun k => by simp only [TT, lo]; ring) l1 l2 l3 l4
        simpa only [sub_pos, sub_neg] using this
      pB := fun i j j' g g' k1 k2 k3 k4 l1 l2 l3 l4 => by
        have := noalt mono ch (fun k => TT s σ α β d d' ε k i j - TT s σ α β d d' ε k i j')
          (-((α i).1 + (β j).1) / ((α i).2.1 + (β j).2.1) + ((α i).1 + (β j').1) / ((α i).2.1 + (β j').2.1))
          (-((α i).2.2.2 + (β j).2.2.2) / ((α i).2.1 + (β j).2.1) + ((α i).2.2.2 + (β j').2.2.2) / ((α i).2.1 + (β j').2.1))
          (-((α i).2.2.1 + ε * d i + ((β j).2.2.1 + ε * d' j)) / ((α i).2.1 + (β j).2.1) + ((α i).2.2.1 + ε * d i + ((β j').2.2.1 + ε * d' j')) / ((α i).2.1 + (β j').2.1))
          (fun k => by simp only [TT, lo]; ring) l1 l2 l3 l4
        simpa only [sub_pos, sub_neg] using this
      pX := fun k1 k2 k3 k4 l1 l2 l3 l4 e1 e2 => by
        by_contra hne
        have hx := (h k1 (by omega)).xs
        have hy := (h k2 (by omega)).xs
        have hpY := (h k1 (by omega)).xY
        have hqY := (h k2 (by omega)).xY
        set p := (m k1).2.2 with hp
        set q := (m k2).2.2 with hq
        have own : ∀ k, k < M → ∀ y z, (m k).2.2 = y → z ∈ Y → z ≠ y → (x y).2.1 < 0 → (x z).2.1 < 0 → lo (s k) (σ k) (x y) / -(x y).2.1 < lo (s k) (σ k) (x z) / -(x z).2.1 := by
          intro k hk y z e hY hz h1 h2
          have q1 := (h k hk).x0
          rw [e] at q1
          have q2 := (h k hk).xp z hY (by rw [e]; exact hz)
          have e1 : lo (s k) (σ k) (x y) / -(x y).2.1 = τ k := by rw [div_eq_iff (by linarith)]; linarith
          rw [e1, lt_div_iff₀ (by linarith)]; linarith
        have := noalt mono ch (fun k => lo (s k) (σ k) (x q) / -(x q).2.1 - lo (s k) (σ k) (x p) / -(x p).2.1)
          ((x q).1 / -(x q).2.1 - (x p).1 / -(x p).2.1) ((x q).2.2.2 / -(x q).2.1 - (x p).2.2.2 / -(x p).2.1) ((x q).2.2.1 / -(x q).2.1 - (x p).2.2.1 / -(x p).2.1)
          (fun k => by simp only [lo]; ring) l1 l2 l3 l4
        exact this ⟨sub_pos.mpr (own k1 (by omega) p q rfl hqY (Ne.symm hne) hx hy), sub_neg.mpr (own k2 (by omega) q p rfl hpY hne hy hx),
          sub_pos.mpr (own k3 (by omega) p q e1.symm hqY (Ne.symm hne) hx hy), sub_neg.mpr (own k4 (by omega) q p e2.symm hpY hne hy hx)⟩
      top := fun k hk => ⟨mg k hk, fun i j g => by
        by_cases e : (i, j) = (some (m k).1, some (m k).2.1)
        · obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e; simp only at e1 e2; rw [e1, e2]
        · exact (top k hk i j g e).le⟩
      fa := fa
      fb := fb
      fx := fx }
  exact S.bound

/-- **Theorem 4 of P1062 in good coordinates** -/
theorem coord (Y : Finset X) (a : A → V4) (b : B → V4) (x : X → V4) (F : Finset (A × B × X)) (s τ σ κ : A × B × X → ℝ) (h : ∀ m ∈ F, Mem Y a b x m (s m) (τ m) (σ m) (κ m))
    (fam : ∀ m ∈ F, ∀ m' ∈ F, m ≠ m' → ¬ (m.1 = m'.1 ∧ m.2.1 = m'.2.1) ∧ ¬ (m.1 = m'.1 ∧ m.2.2 = m'.2.2) ∧ ¬ (m.2.1 = m'.2.1 ∧ m.2.2 = m'.2.2)) :
    (F.card : ℝ) ≤ 500 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) * Real.sqrt (F.image fun m => m.2.2).card := by
  classical
  have inj : Set.InjOn s F := fun m hm m' hm' e => (h m hm).inj (by rw [e]; exact h m' hm')
  have ci : (F.image s).card = F.card := card_image_of_injOn inj
  let r := (F.image s).orderEmbOfFin ci
  have hr : ∀ k, ∃ m ∈ F, s m = r k := fun k => mem_image.mp (orderEmbOfFin_mem _ ci k)
  choose g gF gr using hr
  by_cases F0 : F.card = 0
  · rw [F0]; push_cast; positivity
  have F0 : 0 < F.card := Nat.pos_of_ne_zero F0
  let m : ℕ → A × B × X := fun k => if hk : k < F.card then g ⟨k, hk⟩ else g ⟨0, F0⟩
  have me : ∀ k (hk : k < F.card), m k = g ⟨k, hk⟩ := fun k hk => dif_pos hk
  have mF : ∀ k, k < F.card → m k ∈ F := fun k hk => by rw [me k hk]; exact gF _
  have mono : ∀ i j, i < j → j < F.card → s (m i) < s (m j) := fun i j h1 h2 => by
    rw [me i (by omega), me j h2, gr, gr]; exact r.strictMono h1
  have mi : ∀ i j, i < F.card → j < F.card → m i = m j → i = j := fun i j h1 h2 e => by
    rcases lt_trichotomy i j with h | h | h
    · have := mono i j h h2; rw [e] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := mono j i h h1; rw [e] at this; exact absurd this (lt_irrefl _)
  have := seq Y a b x F.card m (fun k => s (m k)) (fun k => τ (m k)) (fun k => σ (m k)) (fun k => κ (m k)) (fun k hk => h _ (mF k hk)) mono
    (fun i j h1 h2 e1 e2 => mi i j h1 h2 (by by_contra hne; exact (fam _ (mF i h1) _ (mF j h2) hne).2.1 ⟨e2, e1⟩))
    (fun i j h1 h2 e1 e2 => mi i j h1 h2 (by by_contra hne; exact (fam _ (mF i h1) _ (mF j h2) hne).2.2 ⟨e2, e1⟩))
    (fun i j h1 h2 e1 e2 => mi i j h1 h2 (by by_contra hne; exact (fam _ (mF i h1) _ (mF j h2) hne).1 ⟨e1, e2⟩))
  refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  exact_mod_cast card_le_card fun y hy => by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mF k (mem_range.mp hk))
end Shapes.Bend
#print axioms Shapes.Bend.coord
