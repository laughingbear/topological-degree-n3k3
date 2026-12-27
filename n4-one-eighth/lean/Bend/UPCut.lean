import Bend.UPOne

/-!
# P1104: Theorem 1 and the Cut Lemma without convex position
-/
open Finset Filter Topology
namespace Shapes.CP
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 1 of P1104** (three groups with (SEP); no convex position, no general position) -/
theorem theorem1U {z : ι → Pl} {A X B : Finset ι} {fA fX fB : Aff} (T : SepP z A X B fA fX fB) (s d : ι → ℝ) (F : Finset (ι × ι × ι)) (τ : ι × ι × ι → ℝ)
    (mem : ∀ f ∈ F, f.1 ∈ A ∧ f.2.1 ∈ X ∧ f.2.2 ∈ B ∧ Low z (ht s d (τ f)) (A ∪ X ∪ B) f.1 f.2.1 f.2.2)
    (sax : ∀ f ∈ F, ∀ f' ∈ F, f.1 = f'.1 → f.2.1 = f'.2.1 → f = f') (sxb : ∀ f ∈ F, ∀ f' ∈ F, f.2.1 = f'.2.1 → f.2.2 = f'.2.2 → f = f')
    (sab : ∀ f ∈ F, ∀ f' ∈ F, f.1 = f'.1 → f.2.2 = f'.2.2 → f = f') (G : ℕ) (ρ : ι × ι × ι → ℕ) (hG : ∀ f ∈ F, ρ f < G)
    (hm : ∀ f ∈ F, ∀ f' ∈ F, τ f ≤ τ f' → ρ f ≤ ρ f') (hx : ∀ f ∈ F, ∀ f' ∈ F, ρ f = ρ f' → f.2.1 = f'.2.1) :
    (F.card : ℝ) ≤ 300 * (Real.sqrt (A.card * B.card * G) + A.card + B.card + X.card) := by
  classical
  obtain ⟨pos, inj⟩ : ∃ pos : ι → ℕ, Function.Injective pos := ⟨fun c => Fintype.equivFin ι c, fun a b h => (Fintype.equivFin ι).injective (Fin.ext h)⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨f0, hf0⟩
  · simp; positivity
  obtain ⟨ma, mx, mb, _⟩ := mem f0 hf0
  set F' := F.filter fun f => f.1 ≠ f0.1 ∧ f.2.2 ≠ f0.2.2 with hF'
  have sF : ∀ f ∈ F', f ∈ F := fun f h => (mem_filter.mp h).1
  have G1 : 1 ≤ G := by have := hG f0 hf0; omega
  -- members through the two extra corners
  have few : F.card ≤ F'.card + 2 * X.card := by
    have h1 : (F.filter fun f => f.1 = f0.1).card ≤ X.card := card_le_card_of_injOn (fun f => f.2.1) (fun f hf => (mem f (mem_filter.mp hf).1).2.1)
      fun f hf f' hf' e => sax f (mem_filter.mp hf).1 f' (mem_filter.mp hf').1 ((mem_filter.mp hf).2.trans (mem_filter.mp hf').2.symm) e
    have h2 : (F.filter fun f => f.2.2 = f0.2.2).card ≤ X.card := card_le_card_of_injOn (fun f => f.2.1) (fun f hf => (mem f (mem_filter.mp hf).1).2.1)
      fun f hf f' hf' e => sxb f (mem_filter.mp hf).1 f' (mem_filter.mp hf').1 e ((mem_filter.mp hf).2.trans (mem_filter.mp hf').2.symm)
    have h3 : F ⊆ F' ∪ ((F.filter fun f => f.1 = f0.1) ∪ (F.filter fun f => f.2.2 = f0.2.2)) := fun f hf => by
      by_cases a : f.1 = f0.1
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hf, a⟩))
      by_cases b : f.2.2 = f0.2.2
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hf, b⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨hf, a, b⟩)
    have := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  have few' : (F.card : ℝ) ≤ F'.card + 2 * X.card := by exact_mod_cast few
  suffices h : (F'.card : ℝ) ≤ 300 * (Real.sqrt (A.card * B.card * G) + A.card + B.card) by
    have : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    linarith
  rcases F'.eq_empty_or_nonempty with e | ne
  · rw [e]; simp; positivity
  have Mpos : 0 < F'.card := card_pos.mpr ne
  -- general position at the member times
  obtain ⟨s', l', g'⟩ : ∃ s' : ι → ℝ, (∀ f ∈ F, Low z (ht s' d (τ f)) (A ∪ X ∪ B) f.1 f.2.1 f.2.2) ∧ ∀ f ∈ F, GenN z (ht s' d (τ f)) := by
    have e1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ f ∈ F, Low z (ht (mv pos s ε) d (τ f)) (A ∪ X ∪ B) f.1 f.2.1 f.2.2 := by
      rw [Filter.eventually_all_finset]
      intro f hf
      obtain ⟨h1, h2, h3, h4⟩ := mem f hf
      exact (low_stable (T.pos _ h1 _ h2 _ h3).ne' h4).filter_mono nhdsWithin_le_nhds
    have e2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ f ∈ F, GenN z (ht (mv pos s ε) d (τ f)) := by
      rw [Filter.eventually_all_finset]
      exact fun f _ => genN_ev inj z s d (τ f)
    obtain ⟨ε, h1, h2⟩ := (e1.and e2).exists
    exact ⟨_, h1, h2⟩
  -- the members in order of time
  let e0 : Fin F'.card ≃ F' := F'.equivFin.symm
  let σ := Tuple.sort fun i => τ (e0 i).1
  have srt : Monotone fun i => τ (e0 (σ i)).1 := Tuple.monotone_sort fun i => τ (e0 i).1
  let φ : ℕ → ι × ι × ι := fun k => (e0 (σ (if h : k < F'.card then ⟨k, h⟩ else ⟨0, Mpos⟩))).1
  have φm : ∀ k, φ k ∈ F' := fun k => (e0 (σ _)).2
  have φF : ∀ k, φ k ∈ F := fun k => sF _ (φm k)
  have φi : ∀ i j, i < F'.card → j < F'.card → φ i = φ j → i = j := fun i j hi hj e => by
    have := σ.injective (e0.injective (Subtype.ext e))
    rw [dif_pos hi, dif_pos hj] at this
    exact congrArg Fin.val this
  have φs : ∀ i j, i ≤ j → j < F'.card → τ (φ i) ≤ τ (φ j) := fun i j h hj => by
    have := srt (show (⟨i, by omega⟩ : Fin F'.card) ≤ ⟨j, hj⟩ from h)
    simp only [φ, dif_pos hj, dif_pos (show i < F'.card by omega)]
    exact this
  let S : UMem ι F'.card G :=
    { z := z, fA := fA, fX := fX, fB := fB, A := A, X := X, B := B, T := T, s := s', d := d
      t := fun k => τ (φ k)
      mono := φs
      gen := fun k _ => g' _ (φF k)
      a0 := f0.1, b0 := f0.2.2, ha0 := ma, hb0 := mb
      a := fun k => ⟨(φ k).1, (mem _ (φF k)).1, (mem_filter.mp (φm k)).2.1⟩
      x := fun k => (φ k).2.1
      b := fun k => ⟨(φ k).2.2, (mem _ (φF k)).2.2.1, (mem_filter.mp (φm k)).2.2⟩
      hx := fun k => (mem _ (φF k)).2.1
      low := fun k _ => l' _ (φF k)
      r := fun k => ρ (φ k)
      rm := fun i j h hj => hm _ (φF i) _ (φF j) (φs i j h hj)
      rG := fun k _ => hG _ (φF k)
      rx := fun i j _ _ h => hx _ (φF i) _ (φF j) h
      fa := fun i j hi hj h h' => φi i j hi hj (sax _ (φF i) _ (φF j) (Subtype.ext_iff.mp h') h)
      fb := fun i j hi hj h h' => φi i j hi hj (sxb _ (φF i) _ (φF j) h (Subtype.ext_iff.mp h'))
      fx := fun i j hi hj h h' => φi i j hi hj (sab _ (φF i) _ (φF j) (Subtype.ext_iff.mp h) (Subtype.ext_iff.mp h')) }
  exact S.bound G1
/-- a family of transversal members, three groups with (SEP) -/
structure FamU (ι : Type) [Fintype ι] [DecidableEq ι] where
  z : ι → Pl
  A : Finset ι
  X : Finset ι
  B : Finset ι
  fA : Aff
  fX : Aff
  fB : Aff
  T : SepP z A X B fA fX fB
  s : ι → ℝ
  d : ι → ℝ
  F : Finset (ι × ι × ι)
  τ : ι × ι × ι → ℝ
  mem : ∀ f ∈ F, f.1 ∈ A ∧ f.2.1 ∈ X ∧ f.2.2 ∈ B ∧ Low z (ht s d (τ f)) (A ∪ X ∪ B) f.1 f.2.1 f.2.2
  sax : ∀ f ∈ F, ∀ f' ∈ F, f.1 = f'.1 → f.2.1 = f'.2.1 → f = f'
  sxb : ∀ f ∈ F, ∀ f' ∈ F, f.2.1 = f'.2.1 → f.2.2 = f'.2.2 → f = f'
  sab : ∀ f ∈ F, ∀ f' ∈ F, f.1 = f'.1 → f.2.2 = f'.2.2 → f = f'

namespace FamU
/-- a smaller family -/
def sub (S : FamU ι) (F' : Finset (ι × ι × ι)) (h : F' ⊆ S.F)   : FamU ι :=
  { S with F := F', mem := fun f hf => S.mem f (h hf), sax := fun f hf f' hf' => S.sax f (h hf) f' (h hf'),
           sxb := fun f hf f' hf' => S.sxb f (h hf) f' (h hf'), sab := fun f hf f' hf' => S.sab f (h hf) f' (h hf') }

/-- the same family, the arcs named `B, A, X` -/
def turn (S : FamU ι) : FamU ι where
  z := S.z
  A := S.B
  X := S.A
  B := S.X
  fA := S.fB
  fX := S.fA
  fB := S.fX
  T := S.T.rot
  s := S.s
  d := S.d
  F := S.F.image fun f => (f.2.2, f.1, f.2.1)
  τ := fun f => S.τ (f.2.1, f.2.2, f.1)
  mem := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    obtain ⟨m1, m2, m3, m4⟩ := S.mem g hg
    exact ⟨m3, m1, m2, m4.rotl (by intro c; simp only [mem_union]; tauto)⟩
  sax := fun f hf f' hf' e1 e2 => by
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'
    rw [S.sab g hg g' hg' e2 e1]
  sxb := fun f hf f' hf' e1 e2 => by
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'
    rw [S.sax g hg g' hg' e1 e2]
  sab := fun f hf f' hf' e1 e2 => by
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'
    rw [S.sxb g hg g' hg' e2 e1]

/-- Theorem 1, common corners in the arc `X` -/
theorem thm1X (S : FamU ι) (G : ℕ) (ρ : ι × ι × ι → ℕ) (hG : ∀ f ∈ S.F, ρ f < G) (hm : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f ≤ S.τ f' → ρ f ≤ ρ f')
    (hx : ∀ f ∈ S.F, ∀ f' ∈ S.F, ρ f = ρ f' → f.2.1 = f'.2.1) :
    (S.F.card : ℝ) ≤ 300 * (Real.sqrt (S.A.card * S.B.card * G) + S.A.card + S.B.card + S.X.card) :=
  theorem1U S.T S.s S.d S.F S.τ S.mem S.sax S.sxb S.sab G ρ hG hm hx

lemma cardF (S : FamU ι) : S.turn.F.card = S.F.card :=
  card_image_of_injective _ fun f g e => by
    simp only [Prod.mk.injEq] at e; exact Prod.ext e.2.1 (Prod.ext e.2.2 e.1)

/-- Theorem 1, common corners in the arc `A` -/
theorem thm1A (S : FamU ι) (G : ℕ) (ρ : ι × ι × ι → ℕ) (hG : ∀ f ∈ S.F, ρ f < G) (hm : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f ≤ S.τ f' → ρ f ≤ ρ f')
    (hx : ∀ f ∈ S.F, ∀ f' ∈ S.F, ρ f = ρ f' → f.1 = f'.1) :
    (S.F.card : ℝ) ≤ 300 * (Real.sqrt (S.B.card * S.X.card * G) + S.B.card + S.X.card + S.A.card) := by
  have := S.turn.thm1X G (fun f => ρ (f.2.1, f.2.2, f.1))
    (fun f hf => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; exact hG g hg)
    (fun f hf f' hf' h => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'; exact hm g hg g' hg' h)
    (fun f hf f' hf' h => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'; exact hx g hg g' hg' h)
  rw [cardF] at this
  exact this

/-- Theorem 1, common corners in the arc `B` -/
theorem thm1B (S : FamU ι) (G : ℕ) (ρ : ι × ι × ι → ℕ) (hG : ∀ f ∈ S.F, ρ f < G) (hm : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f ≤ S.τ f' → ρ f ≤ ρ f')
    (hx : ∀ f ∈ S.F, ∀ f' ∈ S.F, ρ f = ρ f' → f.2.2 = f'.2.2) :
    (S.F.card : ℝ) ≤ 300 * (Real.sqrt (S.X.card * S.A.card * G) + S.X.card + S.A.card + S.B.card) := by
  have := S.turn.thm1A G (fun f => ρ (f.2.1, f.2.2, f.1))
    (fun f hf => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; exact hG g hg)
    (fun f hf f' hf' h => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'; exact hm g hg g' hg' h)
    (fun f hf f' hf' h => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'; exact hx g hg g' hg' h)
  rw [cardF] at this
  exact this
end FamU

open Classical in
/-- **Cut Lemma (P1103), for three groups with (SEP).**  With arcs of at most `m` corners, the members, in order of time, are cut into `N` sets; in each set every
corner has at most `D` members; and `N ≤ 1 + (3600 m / D)²`. -/
theorem cut_lemmaU (S : FamU ι) (hτ : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f = S.τ f' → f = f') (m D : ℕ) (hD : 1 ≤ D) (mA : S.A.card ≤ m) (mX : S.X.card ≤ m) (mB : S.B.card ≤ m) :
    ∃ (N : ℕ) (ρ : ι × ι × ι → ℕ), (∀ f ∈ S.F, ρ f < N) ∧ (∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f ≤ S.τ f' → ρ f ≤ ρ f') ∧
      (∀ c l, (S.F.filter fun f => ρ f = l ∧ on f c).card ≤ D) ∧ (N : ℝ) ≤ 1 + (3600 * m / D) ^ 2 := by
  rcases S.F.eq_empty_or_nonempty with e | ne
  · refine ⟨0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · rw [e]; simp
    · rw [e]; simp
    · rw [e]; simp
    · push_cast; positivity
  obtain ⟨φ, φF, φi, φs, φe⟩ := enum S.F S.τ ne
  choose! ψ ψ1 ψ2 using φe
  obtain ⟨N, r, r1, r2, r3, r4⟩ := greedy (fun k c => on (φ k) c) S.F.card D hD S.F.card 0 (by omega) (Nat.zero_le _)
  have ψφ : ∀ k, k < S.F.card → ψ (φ k) = k := fun k hk => φi _ _ (ψ1 _ (φF k)) hk (ψ2 _ (φF k))
  -- the sets as sets of members
  have cardeq : ∀ c l, (S.F.filter fun f => r (ψ f) = l ∧ on f c).card = ((Ico 0 S.F.card).filter fun k => r k = l ∧ on (φ k) c).card := by
    intro c l
    refine card_bij (fun f _ => ψ f) (fun f hf => ?_) (fun f hf f' hf' e => ?_) (fun k hk => ?_)
    · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, ψ1 f h1⟩, h2, by rw [ψ2 f h1]; exact h3⟩
    · rw [← ψ2 f (mem_filter.mp hf).1, ← ψ2 f' (mem_filter.mp hf').1, e]
    · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hk
      have hk' := (mem_Ico.mp h1).2
      exact ⟨φ k, mem_filter.mpr ⟨φF k, by rw [ψφ k hk']; exact h2, h3⟩, ψφ k hk'⟩
  have mono : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f ≤ S.τ f' → r (ψ f) ≤ r (ψ f') := by
    intro f hf f' hf' h
    refine r2 _ _ (Nat.zero_le _) ?_ (ψ1 f' hf')
    by_contra hc
    push Not at hc
    have := φs _ _ hc.le (ψ1 f hf)
    rw [ψ2 f hf, ψ2 f' hf'] at this
    have := hτ f hf f' hf' (le_antisymm h this)
    rw [this] at hc; exact lt_irrefl _ hc
  refine ⟨N, fun f => r (ψ f), fun f hf => r1 _ (Nat.zero_le _) (ψ1 f hf), mono, fun c l => by rw [cardeq]; exact r3 c l, ?_⟩
  -- (S): the number of sets
  by_cases N1 : N ≤ 1
  · have : (N : ℝ) ≤ 1 := by exact_mod_cast N1
    linarith [sq_nonneg (3600 * (m : ℝ) / D)]
  push Not at N1
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  haveI : Nonempty ι := ⟨(φ 0).1⟩
  choose! q hq using r4
  have hq' : ∀ l < K, D ≤ (S.F.filter fun f => r (ψ f) = l ∧ on f (q l)).card := fun l hl => by rw [cardeq]; exact hq l (by omega)
  -- the members through the heavy corners, by arcs
  have dD : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have rA : (S.A.card : ℝ) ≤ m := by exact_mod_cast mA
  have rX : (S.X.card : ℝ) ≤ m := by exact_mod_cast mX
  have rB : (S.B.card : ℝ) ≤ m := by exact_mod_cast mB
  let W := S.F.filter fun f => r (ψ f) < K ∧ on f (q (r (ψ f)))
  have big : D * K ≤ W.card := by
    have : W.card = ∑ l ∈ range K, (S.F.filter fun f => r (ψ f) = l ∧ on f (q l)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun f => r (ψ f)) (t := range K) fun f hf => mem_coe.mpr (mem_range.mpr (mem_filter.mp hf).2.1)]
      refine sum_congr rfl fun l hl => ?_
      congr 1
      ext f
      simp only [W, mem_filter]
      constructor
      · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, d, by rw [← d]; exact c⟩
      · rintro ⟨a, b, c⟩; exact ⟨⟨a, by rw [b]; exact mem_range.mp hl, by rw [b]; exact c⟩, b⟩
    rw [this]
    calc D * K = ∑ l ∈ range K, D := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun l hl => hq' l (mem_range.mp hl)
  have sq1 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≤ m → v ≤ m → Real.sqrt (u * v * K) ≤ m * Real.sqrt K := fun u v hu hv h1 h2 => by
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    calc Real.sqrt (u * v * K) ≤ Real.sqrt ((m : ℝ) ^ 2 * K) := Real.sqrt_le_sqrt (by have : u * v ≤ m * m := mul_le_mul h1 h2 hv m0; nlinarith)
      _ = m * Real.sqrt K := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq m0]
  have s1 : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr K1
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  let WA := W.filter fun f => f.1 = q (r (ψ f))
  let WX := W.filter fun f => f.2.1 = q (r (ψ f))
  let WB := W.filter fun f => f.2.2 = q (r (ψ f))
  have sW : ∀ f ∈ W, f ∈ S.F := fun f h => (mem_filter.mp h).1
  have bA : (WA.card : ℝ) ≤ 300 * (m * Real.sqrt K + m + m + m) := by
    have := (S.sub WA fun f h => sW f (mem_filter.mp h).1).thm1A K (fun f => r (ψ f)) (fun f hf => (mem_filter.mp (mem_filter.mp hf).1).2.1)
      (fun f hf f' hf' h => mono f (sW f (mem_filter.mp hf).1) f' (sW f' (mem_filter.mp hf').1) h)
      fun f hf f' hf' h => by rw [(mem_filter.mp hf).2, (mem_filter.mp hf').2, h]
    refine this.trans ?_
    have := sq1 S.B.card S.X.card (Nat.cast_nonneg _) (Nat.cast_nonneg _) rB rX
    simp only [FamU.sub]
    linarith
  have bX : (WX.card : ℝ) ≤ 300 * (m * Real.sqrt K + m + m + m) := by
    have := (S.sub WX fun f h => sW f (mem_filter.mp h).1).thm1X K (fun f => r (ψ f)) (fun f hf => (mem_filter.mp (mem_filter.mp hf).1).2.1)
      (fun f hf f' hf' h => mono f (sW f (mem_filter.mp hf).1) f' (sW f' (mem_filter.mp hf').1) h)
      fun f hf f' hf' h => by rw [(mem_filter.mp hf).2, (mem_filter.mp hf').2, h]
    refine this.trans ?_
    have := sq1 S.A.card S.B.card (Nat.cast_nonneg _) (Nat.cast_nonneg _) rA rB
    simp only [FamU.sub]
    linarith
  have bB : (WB.card : ℝ) ≤ 300 * (m * Real.sqrt K + m + m + m) := by
    have := (S.sub WB fun f h => sW f (mem_filter.mp h).1).thm1B K (fun f => r (ψ f)) (fun f hf => (mem_filter.mp (mem_filter.mp hf).1).2.1)
      (fun f hf f' hf' h => mono f (sW f (mem_filter.mp hf).1) f' (sW f' (mem_filter.mp hf').1) h)
      fun f hf f' hf' h => by rw [(mem_filter.mp hf).2, (mem_filter.mp hf').2, h]
    refine this.trans ?_
    have := sq1 S.X.card S.A.card (Nat.cast_nonneg _) (Nat.cast_nonneg _) rX rA
    simp only [FamU.sub]
    linarith
  have cov : W.card ≤ WA.card + WX.card + WB.card := by
    have : W ⊆ WA ∪ WX ∪ WB := fun f hf => by
      rcases (mem_filter.mp hf).2.2 with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hf, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hf, h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hf, h⟩)
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have cov' : (D : ℝ) * K ≤ WA.card + WX.card + WB.card := by exact_mod_cast big.trans cov
  have ss : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (by linarith)
  have e1 : (D : ℝ) * Real.sqrt K * Real.sqrt K ≤ 3600 * m * Real.sqrt K := by
    rw [mul_assoc, ss]; nlinarith
  have e2 : (D : ℝ) * Real.sqrt K ≤ 3600 * m := le_of_mul_le_mul_right e1 (by linarith)
  have e3 : Real.sqrt K ≤ 3600 * m / D := by rw [le_div_iff₀ (by linarith)]; linarith
  have e4 : (K : ℝ) ≤ (3600 * m / D) ^ 2 := by rw [← ss, sq]; exact mul_self_le_mul_self (by linarith) e3
  push_cast
  linarith
end Shapes.CP
#print axioms Shapes.CP.cut_lemmaU
