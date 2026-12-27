import Bend.CPThm1

/-!
# The three forms of Theorem 1, and the Cut Lemma of P1103 (every polygon)
-/
open Finset
namespace Shapes.CP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- cut the cyclic order open at another place -/
def rot (pos : ι → ℕ) (θ : ℕ) (c : ι) : ℕ := if θ ≤ pos c then pos c else pos c + (univ.sup pos + 1)

lemma pos_sup (pos : ι → ℕ) (c : ι) : pos c ≤ univ.sup pos := Finset.le_sup (f := pos) (Finset.mem_univ c)

lemma rot_inj {pos : ι → ℕ} (h : Function.Injective pos) (θ : ℕ) : Function.Injective (rot pos θ) := fun a b e => by
  have := pos_sup pos a
  have := pos_sup pos b
  apply h
  unfold rot at e
  split_ifs at e <;> omega

lemma rot_conv {pos : ι → ℕ} {z : ι → Pl} (hz : Conv pos z) (θ : ℕ) : Conv (rot pos θ) z := fun i j k h1 h2 => by
  have := pos_sup pos i
  have := pos_sup pos j
  have := pos_sup pos k
  have c1 : ∀ p q r : Pl, orient p q r = orient q r p := fun p q r => by unfold orient; ring
  unfold rot at h1 h2
  by_cases a : θ ≤ pos i <;> by_cases b : θ ≤ pos j <;> by_cases c : θ ≤ pos k <;> simp only [a, b, c, if_true, if_false] at h1 h2
  · exact hz i j k h1 h2
  · rw [c1, c1]; exact hz k i j (by omega) h1
  · omega
  · rw [c1]; exact hz j k i (by omega) (by omega)
  · omega
  · omega
  · omega
  · exact hz i j k (by omega) (by omega)

lemma Low.rotl {z : ι → Pl} {H : ι → ℝ} {S S' : Finset ι} {a x b : ι} (h : Low z H S a x b) (e : S' ⊆ S) : Low z H S' b a x := by
  obtain ⟨g, g1, g2, g3, g4⟩ := h
  exact ⟨g, g3, g1, g2, fun c hc h1 h2 h3 => g4 c (e hc) h2 h3 h1⟩

/-- a family of transversal members in three arcs -/
structure Fam (ι : Type) [Fintype ι] [DecidableEq ι] where
  pos : ι → ℕ
  inj : Function.Injective pos
  z : ι → Pl
  conv : Conv pos z
  A : Finset ι
  X : Finset ι
  B : Finset ι
  hAX : ∀ a ∈ A, ∀ x ∈ X, pos a < pos x
  hXB : ∀ x ∈ X, ∀ b ∈ B, pos x < pos b
  hAB : ∀ a ∈ A, ∀ b ∈ B, pos a < pos b
  s : ι → ℝ
  d : ι → ℝ
  F : Finset (ι × ι × ι)
  τ : ι × ι × ι → ℝ
  mem : ∀ f ∈ F, f.1 ∈ A ∧ f.2.1 ∈ X ∧ f.2.2 ∈ B ∧ Low z (ht s d (τ f)) (A ∪ X ∪ B) f.1 f.2.1 f.2.2
  sax : ∀ f ∈ F, ∀ f' ∈ F, f.1 = f'.1 → f.2.1 = f'.2.1 → f = f'
  sxb : ∀ f ∈ F, ∀ f' ∈ F, f.2.1 = f'.2.1 → f.2.2 = f'.2.2 → f = f'
  sab : ∀ f ∈ F, ∀ f' ∈ F, f.1 = f'.1 → f.2.2 = f'.2.2 → f = f'

namespace Fam
/-- a smaller family -/
def sub (S : Fam ι) (F' : Finset (ι × ι × ι)) (h : F' ⊆ S.F) : Fam ι :=
  { S with F := F', mem := fun f hf => S.mem f (h hf), sax := fun f hf f' hf' => S.sax f (h hf) f' (h hf'),
           sxb := fun f hf f' hf' => S.sxb f (h hf) f' (h hf'), sab := fun f hf f' hf' => S.sab f (h hf) f' (h hf') }

/-- the same family, the arcs named `B, A, X` -/
def turn (S : Fam ι) (θ : ℕ) (h1 : ∀ x ∈ S.X, S.pos x < θ) (h2 : ∀ a ∈ S.A, S.pos a < θ) (h3 : ∀ b ∈ S.B, θ ≤ S.pos b) : Fam ι where
  pos := rot S.pos θ
  inj := rot_inj S.inj θ
  z := S.z
  conv := rot_conv S.conv θ
  A := S.B
  X := S.A
  B := S.X
  hAX := fun b hb a ha => by
    have := pos_sup S.pos b
    unfold rot; rw [if_pos (h3 b hb), if_neg (not_le.mpr (h2 a ha))]; omega
  hXB := fun a ha x hx => by
    unfold rot; rw [if_neg (not_le.mpr (h1 x hx)), if_neg (not_le.mpr (h2 a ha))]; have := S.hAX a ha x hx; omega
  hAB := fun b hb x hx => by
    have := pos_sup S.pos b
    unfold rot; rw [if_pos (h3 b hb), if_neg (not_le.mpr (h1 x hx))]; omega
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
theorem thm1X (S : Fam ι) (G : ℕ) (ρ : ι × ι × ι → ℕ) (hG : ∀ f ∈ S.F, ρ f < G) (hm : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f ≤ S.τ f' → ρ f ≤ ρ f')
    (hx : ∀ f ∈ S.F, ∀ f' ∈ S.F, ρ f = ρ f' → f.2.1 = f'.2.1) :
    (S.F.card : ℝ) ≤ 300 * (Real.sqrt (S.A.card * S.B.card * G) + S.A.card + S.B.card + S.X.card) :=
  theorem1 S.inj S.conv S.hAX (fun b hb x hx => S.hXB x hx b hb) S.s S.d S.F S.τ S.mem S.sax S.sxb S.sab G ρ hG hm hx

lemma cardF (S : Fam ι) (θ h1 h2 h3) : (S.turn θ h1 h2 h3).F.card = S.F.card :=
  card_image_of_injective _ fun f g e => by
    simp only [Prod.mk.injEq] at e; exact Prod.ext e.2.1 (Prod.ext e.2.2 e.1)

lemma exθ (S : Fam ι) : ∃ θ, (∀ x ∈ S.X, S.pos x < θ) ∧ (∀ a ∈ S.A, S.pos a < θ) ∧ ∀ b ∈ S.B, θ ≤ S.pos b := by
  rcases S.B.eq_empty_or_nonempty with h | h
  · exact ⟨univ.sup S.pos + 1, fun x _ => Nat.lt_succ_of_le (pos_sup _ x), fun x _ => Nat.lt_succ_of_le (pos_sup _ x), by rw [h]; simp⟩
  · obtain ⟨b, hb, m⟩ := exists_min_image S.B S.pos h
    exact ⟨S.pos b, fun x hx => S.hXB x hx b hb, fun a ha => S.hAB a ha b hb, m⟩

/-- Theorem 1, common corners in the arc `A` -/
theorem thm1A (S : Fam ι) (G : ℕ) (ρ : ι × ι × ι → ℕ) (hG : ∀ f ∈ S.F, ρ f < G) (hm : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f ≤ S.τ f' → ρ f ≤ ρ f')
    (hx : ∀ f ∈ S.F, ∀ f' ∈ S.F, ρ f = ρ f' → f.1 = f'.1) :
    (S.F.card : ℝ) ≤ 300 * (Real.sqrt (S.B.card * S.X.card * G) + S.B.card + S.X.card + S.A.card) := by
  obtain ⟨θ, h1, h2, h3⟩ := S.exθ
  have := (S.turn θ h1 h2 h3).thm1X G (fun f => ρ (f.2.1, f.2.2, f.1))
    (fun f hf => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; exact hG g hg)
    (fun f hf f' hf' h => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'; exact hm g hg g' hg' h)
    (fun f hf f' hf' h => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'; exact hx g hg g' hg' h)
  rw [cardF] at this
  exact this

/-- Theorem 1, common corners in the arc `B` -/
theorem thm1B (S : Fam ι) (G : ℕ) (ρ : ι × ι × ι → ℕ) (hG : ∀ f ∈ S.F, ρ f < G) (hm : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f ≤ S.τ f' → ρ f ≤ ρ f')
    (hx : ∀ f ∈ S.F, ∀ f' ∈ S.F, ρ f = ρ f' → f.2.2 = f'.2.2) :
    (S.F.card : ℝ) ≤ 300 * (Real.sqrt (S.X.card * S.A.card * G) + S.X.card + S.A.card + S.B.card) := by
  obtain ⟨θ, h1, h2, h3⟩ := S.exθ
  have := (S.turn θ h1 h2 h3).thm1A G (fun f => ρ (f.2.1, f.2.2, f.1))
    (fun f hf => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; exact hG g hg)
    (fun f hf f' hf' h => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'; exact hm g hg g' hg' h)
    (fun f hf f' hf' h => by obtain ⟨g, hg, rfl⟩ := mem_image.mp hf; obtain ⟨g', hg', rfl⟩ := mem_image.mp hf'; exact hx g hg g' hg' h)
  rw [cardF] at this
  exact this
end Fam

open Classical in
/-- cut a finite sequence greedily -/
lemma greedy {Q : Type} (inc : ℕ → Q → Prop) (M D : ℕ) (hD : 1 ≤ D) : ∀ n i, M - i ≤ n → i ≤ M → ∃ (N : ℕ) (ρ : ℕ → ℕ), (∀ k, i ≤ k → k < M → ρ k < N) ∧
    (∀ k l, i ≤ k → k ≤ l → l < M → ρ k ≤ ρ l) ∧ (∀ q l, ((Ico i M).filter fun k => ρ k = l ∧ inc k q).card ≤ D) ∧
    ∀ l, l + 1 < N → ∃ q, D ≤ ((Ico i M).filter fun k => ρ k = l ∧ inc k q).card := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    have : i = M := by omega
    subst this
    exact ⟨0, fun _ => 0, fun k _ _ => by omega, fun _ _ _ _ _ => le_rfl, by simp, fun l h => by omega⟩
  | succ n ih =>
    intro i h1 h2
    let hv : ℕ → Prop := fun j => j < M ∧ ∃ q, D < ((Icc i j).filter fun k => inc k q).card
    by_cases h : ∃ j, hv j
    · obtain ⟨jM, q, hq⟩ := Nat.find_spec h
      have mn := fun j' => Nat.find_min h (m := j')
      set j := Nat.find h
      have ij : i < j := by
        by_contra hc
        have : (Icc i j).card ≤ 1 := by rw [Nat.card_Icc]; omega
        have := card_filter_le (Icc i j) fun k => inc k q
        omega
      obtain ⟨N, ρ, r1, r2, r3, r4⟩ := ih j (by omega) jM.le
      let ρ' : ℕ → ℕ := fun k => if k < j then 0 else ρ k + 1
      have e0 : ∀ q, (Ico i M).filter (fun k => ρ' k = 0 ∧ inc k q) = (Ico i j).filter fun k => inc k q := fun q => by
        ext k
        simp only [mem_filter, mem_Ico, ρ']
        by_cases kj : k < j
        · simp [kj]; omega
        · simp [kj]
      have e1 : ∀ q l, (Ico i M).filter (fun k => ρ' k = l + 1 ∧ inc k q) = (Ico j M).filter fun k => ρ k = l ∧ inc k q := fun q l => by
        ext k
        simp only [mem_filter, mem_Ico, ρ']
        by_cases kj : k < j
        · simp [kj]
        · simp [kj]; omega
      refine ⟨N + 1, ρ', fun k a b => ?_, fun k l a b c => ?_, fun q l => ?_, fun l hl => ?_⟩
      · by_cases kj : k < j
        · simp [ρ', kj]
        · simp only [ρ', kj, if_false]; have := r1 k (by omega) b; omega
      · by_cases kj : k < j
        · simp [ρ', kj]
        · simp only [ρ', kj, if_false, show ¬ l < j by omega]; have := r2 k l (by omega) b c; omega
      · cases l with
        | zero =>
          rw [e0]
          by_contra hc
          push Not at hc
          refine mn (j - 1) (by omega) ⟨by omega, q, ?_⟩
          have : Icc i (j - 1) = Ico i j := by ext k; simp only [mem_Icc, mem_Ico]; omega
          rw [this]; exact hc
        | succ l => rw [e1]; exact r3 q l
      · cases l with
        | zero =>
          refine ⟨q, ?_⟩
          rw [e0]
          have : (Icc i j).filter (fun k => inc k q) ⊆ insert j ((Ico i j).filter fun k => inc k q) := by
            intro k hk
            obtain ⟨a, b⟩ := mem_filter.mp hk
            by_cases kj : k = j
            · rw [kj]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_filter.mpr ⟨by rw [mem_Icc] at a; rw [mem_Ico]; omega, b⟩)
          have := (card_le_card this).trans (card_insert_le _ _)
          omega
        | succ l =>
          obtain ⟨q', h'⟩ := r4 l (by omega)
          exact ⟨q', by rw [e1]; exact h'⟩
    · push Not at h
      refine ⟨1, fun _ => 0, fun _ _ _ => Nat.one_pos, fun _ _ _ _ _ => le_rfl, fun q l => ?_, fun l h => by omega⟩
      rcases i.lt_or_ge M with iM | iM
      · have := h (M - 1)
        simp only [hv, not_and, not_exists, not_lt] at this
        refine (card_le_card ?_).trans (this (by omega) q)
        intro k hk
        obtain ⟨a, _, b⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨by rw [mem_Ico] at a; rw [mem_Icc]; omega, b⟩
      · rw [Ico_eq_empty (by omega)]; simp

/-- members in order of time -/
lemma enum {T : Type} [DecidableEq T] (F : Finset T) (τ : T → ℝ) (ne : F.Nonempty) : ∃ φ : ℕ → T, (∀ k, φ k ∈ F) ∧
    (∀ i j, i < F.card → j < F.card → φ i = φ j → i = j) ∧ (∀ i j, i ≤ j → j < F.card → τ (φ i) ≤ τ (φ j)) ∧ ∀ f ∈ F, ∃ k, k < F.card ∧ φ k = f := by
  have Mpos : 0 < F.card := card_pos.mpr ne
  let e0 : Fin F.card ≃ F := F.equivFin.symm
  let σ := Tuple.sort fun i => τ (e0 i).1
  have srt : Monotone fun i => τ (e0 (σ i)).1 := Tuple.monotone_sort fun i => τ (e0 i).1
  refine ⟨fun k => (e0 (σ (if h : k < F.card then ⟨k, h⟩ else ⟨0, Mpos⟩))).1, fun k => (e0 (σ _)).2, fun i j hi hj e => ?_, fun i j h hj => ?_, fun f hf => ?_⟩
  · have := σ.injective (e0.injective (Subtype.ext e))
    rw [dif_pos hi, dif_pos hj] at this
    exact congrArg Fin.val this
  · have := srt (show (⟨i, by omega⟩ : Fin F.card) ≤ ⟨j, hj⟩ from h)
    simp only [dif_pos hj, dif_pos (show i < F.card by omega)]
    exact this
  · obtain ⟨i, hi⟩ := (σ.trans e0).surjective ⟨f, hf⟩
    refine ⟨i.1, i.2, ?_⟩
    simp only [dif_pos i.2]
    exact congrArg Subtype.val hi

/-- `c` is a corner of the triangle `f` -/
def on (f : ι × ι × ι) (c : ι) : Prop := f.1 = c ∨ f.2.1 = c ∨ f.2.2 = c

open Classical in
/-- **Cut Lemma (P1103), for every strictly convex polygon.**  With arcs of at most `m` corners, the members, in order of time, are cut into `N` sets; in each set every
corner has at most `D` members; and `N ≤ 1 + (3600 m / D)²`. -/
theorem cut_lemma (S : Fam ι) (hτ : ∀ f ∈ S.F, ∀ f' ∈ S.F, S.τ f = S.τ f' → f = f') (m D : ℕ) (hD : 1 ≤ D) (mA : S.A.card ≤ m) (mX : S.X.card ≤ m) (mB : S.B.card ≤ m) :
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
    simp only [Fam.sub]
    linarith
  have bX : (WX.card : ℝ) ≤ 300 * (m * Real.sqrt K + m + m + m) := by
    have := (S.sub WX fun f h => sW f (mem_filter.mp h).1).thm1X K (fun f => r (ψ f)) (fun f hf => (mem_filter.mp (mem_filter.mp hf).1).2.1)
      (fun f hf f' hf' h => mono f (sW f (mem_filter.mp hf).1) f' (sW f' (mem_filter.mp hf').1) h)
      fun f hf f' hf' h => by rw [(mem_filter.mp hf).2, (mem_filter.mp hf').2, h]
    refine this.trans ?_
    have := sq1 S.A.card S.B.card (Nat.cast_nonneg _) (Nat.cast_nonneg _) rA rB
    simp only [Fam.sub]
    linarith
  have bB : (WB.card : ℝ) ≤ 300 * (m * Real.sqrt K + m + m + m) := by
    have := (S.sub WB fun f h => sW f (mem_filter.mp h).1).thm1B K (fun f => r (ψ f)) (fun f hf => (mem_filter.mp (mem_filter.mp hf).1).2.1)
      (fun f hf f' hf' h => mono f (sW f (mem_filter.mp hf).1) f' (sW f' (mem_filter.mp hf').1) h)
      fun f hf f' hf' h => by rw [(mem_filter.mp hf).2, (mem_filter.mp hf').2, h]
    refine this.trans ?_
    have := sq1 S.X.card S.A.card (Nat.cast_nonneg _) (Nat.cast_nonneg _) rX rA
    simp only [Fam.sub]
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
#print axioms Shapes.CP.cut_lemma
