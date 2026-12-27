import Bend.Two

/-!
# P1088, P1099: the plane of cuts; one member against a countable field of numbers
-/
open Filter Topology MeasureTheory Finset
open scoped ENNReal
namespace Shapes.Loeb

/-! ### pure inequalities -/
section pure
variable {A B X T a2 b1 τ ε k l σ : K}

/-- the cut at the point `(k', l')` -/
def CutAt (A B X T a2 b1 : K) (k' l' : K) : Prop := ∀ σ : K, σ = 1 ∨ σ = -1 → 0 < σ * (A - l' - k' * a2) → 0 < σ * (B - k' - l' * b1) → 0 ≤ σ * (X - l' - k' * T)

lemma te_small (T0 : 0 < T) (h1 : 1000 * τ ≤ T) (h2 : 1000 * (ε * T) ≤ 1) (ε0 : 0 < ε) : 1000 * (τ * ε) ≤ 1 := by nlinarith

/-- `a` large, `b` small or of the same sign: not possible -/
lemma z1 (T0 : 0 < T) (h1 : 1000 * τ ≤ T) (h2 : 1000 * (ε * T) ≤ 1) (τ0 : 0 < τ) (ε0 : 0 < ε) (ha : |a2| ≤ τ) (hb : |b1| ≤ ε) (hσ : σ = 1 ∨ σ = -1)
    (l0 : 0 < l) (k0 : 0 ≤ k) (hA : 2 * l ≤ σ * A) (hB : -k ≤ σ * B) (hk : 8 * (k * T) ≤ l) (hX : 4 * |X| < l)
    (cut : CutAt A B X T a2 b1 (-(σ * (2 * k + 2 * (ε * l)))) (σ * l)) : False := by
  have e2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 := te_small T0 h1 h2 ε0
  obtain ⟨a1, a3⟩ := abs_le.mp ha
  obtain ⟨b2, b3⟩ := abs_le.mp hb
  have el : 0 < ε * l := mul_pos ε0 l0
  set r := 2 * k + 2 * (ε * l) with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r * T ≤ l / 4 + l / 500 := by
    have : r * T = 2 * (k * T) + 2 * (ε * T) * l := by rw [hr]; ring
    nlinarith
  have r2 : r * τ ≤ l / 100 := by nlinarith
  have p1 := cut σ hσ
    (by have : σ * (A - σ * l - -(σ * r) * a2) = σ * A - (σ * σ) * l + (σ * σ) * (r * a2) := by ring
        rw [this, e2]; nlinarith)
    (by have : σ * (B - -(σ * r) - σ * l * b1) = σ * B + (σ * σ) * r - (σ * σ) * (l * b1) := by ring
        rw [this, e2]; nlinarith)
  have : σ * (X - σ * l - -(σ * r) * T) = σ * X - (σ * σ) * l + (σ * σ) * (r * T) := by ring
  rw [this, e2] at p1
  have : σ * X ≤ |X| := by rcases hσ with rfl | rfl; · rw [one_mul]; exact le_abs_self X
                           · rw [neg_one_mul]; exact neg_le_abs X
  linarith

/-- the hub is not farther than the member -/
lemma f1 {η : K} (T0 : 0 < T) (h1 : 1000 * τ ≤ T) (h2 : 1000 * (ε * T) ≤ 1) (τ0 : 0 < τ) (ε0 : 0 < ε) (ha : |a2| ≤ τ) (hb : |b1| ≤ ε)
    (hA : |A| ≤ l) (hB : |B| ≤ k) (η0 : 0 < η)
    (cut : ∀ ρ : K, ρ = 1 ∨ ρ = -1 → CutAt A B X T a2 b1 (ρ * (2 * k + 2 * (ε * l) + 2 * (ε * η))) (ρ * (2 * l + 2 * (τ * k) + η))) :
    |X| ≤ 3 * l + 3 * (k * T) + 3 * η := by
  have h3 := te_small T0 h1 h2 ε0
  obtain ⟨a1, a3⟩ := abs_le.mp ha
  obtain ⟨b2, b3⟩ := abs_le.mp hb
  have l0 := (abs_nonneg A).trans hA
  have k0 := (abs_nonneg B).trans hB
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * l + 2 * (τ * k) + η := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * k + 2 * (ε * l) + 2 * (ε * η) := ⟨_, rfl⟩
  rw [← hu, ← hr] at cut
  have tk : 0 ≤ τ * k := by positivity
  have el : 0 ≤ ε * l := by positivity
  have en : 0 < ε * η := by positivity
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have r2 : r * τ ≤ 2 * (τ * k) + l / 500 + η / 500 := by
    have : r * τ = 2 * (τ * k) + 2 * (τ * ε) * l + 2 * (τ * ε) * η := by rw [hr]; ring
    nlinarith
  have u2 : u * ε ≤ 2 * (ε * l) + k / 500 + ε * η := by
    have : u * ε = 2 * (ε * l) + 2 * (τ * ε) * k + ε * η := by rw [hu]; ring
    nlinarith
  have r3 : r * T ≤ 2 * (k * T) + l / 500 + η / 500 := by
    have : r * T = 2 * (k * T) + 2 * (ε * T) * l + 2 * (ε * T) * η := by rw [hr]; ring
    nlinarith
  have u3 : u ≤ 2 * l + (k * T) / 500 + η := by nlinarith
  have kT : 0 ≤ k * T := by positivity
  obtain ⟨A1, A2⟩ := abs_le.mp hA
  obtain ⟨B1, B2⟩ := abs_le.mp hB
  have q1 : |r * a2| ≤ r * τ := by rw [abs_mul, abs_of_nonneg r0]; exact mul_le_mul_of_nonneg_left ha r0
  have q2 : |u * b1| ≤ u * ε := by rw [abs_mul, abs_of_nonneg u0]; exact mul_le_mul_of_nonneg_left hb u0
  obtain ⟨q3, q4⟩ := abs_le.mp q1
  obtain ⟨q5, q6⟩ := abs_le.mp q2
  have key : ∀ σ : K, σ = 1 ∨ σ = -1 → 0 ≤ σ * X + u + r * T := fun σ hσ => by
    have e2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have sA : -l ≤ σ * A := by rcases hσ with rfl | rfl <;> linarith
    have sB : -k ≤ σ * B := by rcases hσ with rfl | rfl <;> linarith
    have p := cut (-σ) (by rcases hσ with rfl | rfl <;> simp) σ hσ
      (by have : σ * (A - -σ * u - -σ * r * a2) = σ * A + (σ * σ) * u + (σ * σ) * (r * a2) := by ring
          rw [this, e2, hu]; linarith)
      (by have : σ * (B - -σ * r - -σ * u * b1) = σ * B + (σ * σ) * r + (σ * σ) * (u * b1) := by ring
          rw [this, e2, hr]; linarith)
    have : σ * (X - -σ * u - -σ * r * T) = σ * X + (σ * σ) * u + (σ * σ) * (r * T) := by ring
    rw [this, e2] at p; linarith
  have p1 := key 1 (Or.inl rfl)
  have p2 := key (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> linarith
end pure

/-! ### a countable field of numbers -/
/-- a countable field that is closed under countably many operations -/
lemma closure (C : Set K) (hC : C.Countable) (φ : ℕ → K → K → K) : ∃ Λ : Subfield K, (Λ : Set K).Countable ∧ C ⊆ Λ ∧ ∀ i, ∀ k ∈ Λ, ∀ l ∈ Λ, φ i k l ∈ Λ := by
  classical
  have cf : ∀ S : Set K, S.Countable → (Subfield.closure S : Set K).Countable := fun S hS => by
    haveI := hS.to_subtype
    exact Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max S).trans (max_le (Cardinal.mk_le_aleph0) le_rfl)))
  let S : ℕ → Set K := fun n => Nat.rec C (fun _ T => (Subfield.closure T : Set K) ∪ ⋃ i, Function.uncurry (φ i) '' ((Subfield.closure T : Set K) ×ˢ (Subfield.closure T : Set K))) n
  have S1 : ∀ n, S (n + 1) = (Subfield.closure (S n) : Set K) ∪ ⋃ i, Function.uncurry (φ i) '' ((Subfield.closure (S n) : Set K) ×ˢ (Subfield.closure (S n) : Set K)) := fun n => rfl
  have cS : ∀ n, (S n).Countable := fun n => by
    induction n with
    | zero => exact hC
    | succ n ih => rw [S1]; exact (cf _ ih).union (Set.countable_iUnion fun i => ((cf _ ih).prod (cf _ ih)).image _)
  have st : ∀ n, (Subfield.closure (S n) : Set K) ⊆ S (n + 1) := fun n => by rw [S1]; exact Set.subset_union_left
  have mo : Monotone fun n => Subfield.closure (S n) := monotone_nat_of_le_succ fun n => Subfield.closure_mono ((Subfield.subset_closure).trans (st n))
  have mem : ∀ z, z ∈ (⨆ n, Subfield.closure (S n)) ↔ ∃ n, z ∈ Subfield.closure (S n) := fun z => Subfield.mem_iSup_of_directed mo.directed_le
  refine ⟨⨆ n, Subfield.closure (S n), ?_, fun z hz => (mem z).mpr ⟨0, Subfield.subset_closure hz⟩, fun i k hk l hl => ?_⟩
  · have : ((⨆ n, Subfield.closure (S n) : Subfield K) : Set K) = ⋃ n, (Subfield.closure (S n) : Set K) := by ext z; simp only [SetLike.mem_coe, mem, Set.mem_iUnion]
    rw [this]; exact Set.countable_iUnion fun n => cf _ (cS n)
  · obtain ⟨n, hn⟩ := (mem k).mp hk
    obtain ⟨n', hn'⟩ := (mem l).mp hl
    have h1 := mo (le_max_left n n') hn
    have h2 := mo (le_max_right n n') hn'
    refine (mem _).mpr ⟨max n n' + 1, Subfield.subset_closure ?_⟩
    rw [S1]; exact Or.inr (Set.mem_iUnion.mpr ⟨i, (k, l), ⟨h1, h2⟩, rfl⟩)

namespace Two
variable (Y : Two)
/-- the values of `v - l z1 - k z2` -/
noncomputable def eA (v : Fin 5 → K) (k l : K) (y : Pt Y.A) : K := Y.fa v y - l - k * Y.a2 y
noncomputable def eB (v : Fin 5 → K) (k l : K) (y : Pt Y.B) : K := Y.fb v y - k - l * Y.b1 y
noncomputable def eX (v : Fin 5 → K) (k l : K) (y : Pt Y.X) : K := Y.fx v y - l - k * Y.t y
/-- the form itself -/
noncomputable def sh (v : Fin 5 → K) (k l : K) : Fin 5 → K := v + (-l) • Y.z1 + (-k) • Y.z2
lemma fa_sh (v k l y) : Y.fa (Y.sh v k l) y = Y.eA v k l y := by unfold sh eA a2; rw [Y.la, Y.la, Y.a1]; ring
lemma fb_sh (v k l y) : Y.fb (Y.sh v k l) y = Y.eB v k l y := by unfold sh eB b1; rw [Y.lb, Y.lb, Y.b2]; ring
lemma fx_sh (v k l y) : Y.fx (Y.sh v k l) y = Y.eX v k l y := by unfold sh eX t; rw [Y.lx, Y.lx, Y.x1]; ring
lemma iA (v k l) : Int (Y.eA v k l) := ((Y.ia v).sub (Int.const _)).sub ((Int.const _).mul (Y.ia _))
lemma iB (v k l) : Int (Y.eB v k l) := ((Y.ib v).sub (Int.const _)).sub ((Int.const _).mul (Y.ib _))
lemma iX (v k l) : Int (Y.eX v k l) := ((Y.ix v).sub (Int.const _)).sub ((Int.const _).mul (Y.ix _))
lemma swA (v k l y) : Y.swap.eA v l k y = Y.eB v k l y := rfl
lemma swB (v k l y) : Y.swap.eB v l k y = Y.eA v k l y := rfl
lemma swX (v k l) (y : Pt Y.X) : Y.swap.eX v l k y = Y.eX v k l y / Y.t y := by
  have := (Y.tp y).ne'
  show Y.fx v y / Y.fx Y.z2 y - k - l * (Y.fx Y.z1 y / Y.fx Y.z2 y) = (Y.fx v y - l - k * Y.fx Y.z2 y) / Y.fx Y.z2 y
  rw [Y.x1]; field_simp; ring

/-- **the numbers used for the form `v`**: a countable field with the quantiles of all `v - l z1 - k z2` -/
structure Nums (v : Fin 5 → K) (Λ : Subfield K) : Prop where
  ct : (Λ : Set K).Countable
  τ : Y.τ ∈ Λ
  ε : Y.ε ∈ Λ
  qA : ∀ k ∈ Λ, ∀ l ∈ Λ, ∃ c : ℕ → K, (∀ i, c i ∈ Λ) ∧ Qu Y.mA (fun y => |Y.eA v k l y|) c
  qB : ∀ k ∈ Λ, ∀ l ∈ Λ, ∃ c : ℕ → K, (∀ i, c i ∈ Λ) ∧ Qu Y.mB (fun y => |Y.eB v k l y|) c
  ti : ∀ k ∈ Λ, ∀ l ∈ Λ, ∃ η ∈ Λ, 0 < η ∧ ∀ y, Y.eX v k l y ≠ 0 → s (Y.eX v k l y) < s η
  ti' : ∀ k ∈ Λ, ∀ l ∈ Λ, ∃ η ∈ Λ, 0 < η ∧ ∀ y, Y.eX v k l y ≠ 0 → s (Y.eX v k l y / Y.t y) < s η

lemma Nums.swap {v Λ} (h : Y.Nums v Λ) : Y.swap.Nums v Λ where
  ct := h.ct
  τ := h.ε
  ε := h.τ
  qA := fun k hk l hl => h.qB l hl k hk
  qB := fun k hk l hl => h.qA l hl k hk
  ti := fun k hk l hl => by
    obtain ⟨η, h1, h2, h3⟩ := h.ti' l hl k hk
    refine ⟨η, h1, h2, fun y hy => ?_⟩
    have e : Y.swap.eX v k l y = Y.eX v l k y / Y.t y := Y.swX v l k y
    rw [e] at hy ⊢; exact h3 y fun e => hy (by rw [e, zero_div])
  ti' := fun k hk l hl => by
    obtain ⟨η, h1, h2, h3⟩ := h.ti l hl k hk
    refine ⟨η, h1, h2, fun y hy => ?_⟩
    have t0 : Y.t y ≠ 0 := (Y.tp y).ne'
    have e : Y.swap.eX v k l y = Y.eX v l k y / Y.t y := Y.swX v l k y
    have e' : Y.swap.t y = 1 / Y.t y := Y.swap_t y
    rw [e] at hy ⊢; rw [e', div_div, mul_one_div_cancel t0, div_one]
    exact h3 y fun e => hy (by rw [e, zero_div])

lemma nums (v : Fin 5 → K) (C : Set K) (hC : C.Countable) : ∃ Λ, Y.Nums v Λ ∧ C ⊆ Λ := by
  classical
  choose qa hqa using fun k l => quant (uni Y.Z Y.cA) (Y.iA v k l).abs
  choose qb hqb using fun k l => quant (uni Y.Z Y.cB) (Y.iB v k l).abs
  choose e1 h1 using fun k l => tiny (Y.iX v k l)
  choose e2 h2 using fun k l => tiny ((Y.iX v k l).div (Y.ix Y.z2))
  obtain ⟨Λ, ct, sub, cl⟩ := closure (C ∪ {Y.τ, Y.ε}) (hC.union ((Set.countable_singleton _).insert _))
    fun i k l => if i % 4 = 0 then qa k l (i / 4) else if i % 4 = 1 then qb k l (i / 4) else if i % 4 = 2 then e1 k l else e2 k l
  refine ⟨Λ, ⟨ct, sub (Or.inr (Or.inl rfl)), sub (Or.inr (Or.inr rfl)), fun k hk l hl => ⟨qa k l, fun i => ?_, hqa k l⟩, fun k hk l hl => ⟨qb k l, fun i => ?_, hqb k l⟩,
    fun k hk l hl => ⟨e1 k l, ?_, h1 k l⟩, fun k hk l hl => ⟨e2 k l, ?_, (h2 k l).1, fun y hy => (h2 k l).2 y (div_ne_zero hy (Y.tp y).ne')⟩⟩, fun z hz => sub (Or.inl hz)⟩
  · have := cl (4 * i) k hk l hl
    rwa [if_pos (by omega), show 4 * i / 4 = i by omega] at this
  · have := cl (4 * i + 1) k hk l hl
    rwa [if_neg (by omega), if_pos (by omega), show (4 * i + 1) / 4 = i by omega] at this
  · have := cl 2 k hk l hl
    simpa using this
  · have := cl 3 k hk l hl
    simpa using this
end Two
end Shapes.Loeb
