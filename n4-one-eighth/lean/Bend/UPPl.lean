import Bend.UPCut
import Bend.UPCnt
import Bend.UPTabG

/-!
# P1128, Theorem B in the plane: Cut Lemma + Theorem A + the impossible Z table
-/
open Finset
open Shapes.UP
namespace Shapes.CP
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- a corner with its two heights as a vector of `R^5` -/
def lft (p : Pl) (s d : ℝ) : Grid.V5 := ![1, p.1, p.2, s, d]
/-- the form `height at time T minus plane` -/
def frm (g : Aff) (T : ℝ) : Grid.V5 := ![- g.2.2, - g.1, - g.2.1, 1, T]
lemma frm_lft (g : Aff) (T : ℝ) (p : Pl) (s d : ℝ) : ph5 (frm g T) (lft p s d) = s + T * d - ev g p := by
  simp [ph5, frm, lft, Fin.sum_univ_five, ev]; ring
lemma frm_e1 (g : Aff) (T : ℝ) : ph5 (frm g T) UP.e1 = 1 := by simp [ph5, frm, UP.e1, Fin.sum_univ_five]
lemma frm_e2 (g : Aff) (T : ℝ) : ph5 (frm g T) UP.e2 = T := by simp [ph5, frm, UP.e2, Fin.sum_univ_five]
lemma lft_det (p q r : Pl) (s d s' d' s'' d'' : ℝ) : Grid.E5 (lft p s d) (lft q s' d') (lft r s'' d'') UP.e1 UP.e2 = orient p q r := by
  simp only [Grid.E5_eq, Grid.m3, lft, UP.e1, UP.e2, orient]; simp; ring

/-- the two binary digits -/
def b1 (i : ℕ) : Bool := Nat.beq (i / 2) 1
def b0 (i : ℕ) : Bool := Nat.beq (i % 2) 1

lemma digits {i j : ℕ} (hi : i < 4) (hj : j < 4) (h : i ≠ j) : b1 i ≠ b1 j ∨ b0 i ≠ b0 j := by
  interval_cases i <;> interval_cases j <;> first | exact absurd rfl h | decide

lemma v4_ne {x y x' y' : Bool} (h : x ≠ x' ∨ y ≠ y') : v4 true x y false false ≠ v4 true x' y' false false ∧ v4 true false false x y ≠ v4 true false false x' y' := by
  revert h; cases x <;> cases y <;> cases x' <;> cases y' <;> decide

/-- **no regular Z table** in the plane picture -/
theorem noZ {z : ι → Pl} {s d : ι → ℝ} {S : Finset ι} {a b : Bool → Bool → ι} {h : Bool → Bool → Bool → Bool → ι} {T : Bool → Bool → Bool → Bool → ℝ}
    (low : ∀ x y w v, Low z (ht s d (T x y w v)) S (a x y) (h x y w v) (b w v)) (aS : ∀ x y, a x y ∈ S) (bS : ∀ x y, b x y ∈ S) (hS : ∀ x y w v, h x y w v ∈ S)
    (nab : ∀ x y w v, a x y ≠ b w v) (nah : ∀ x y x' y' w v, a x y ≠ h x' y' w v) (nbh : ∀ w v x' y' w' v', b w v ≠ h x' y' w' v')
    (dir : ∀ x y w v x' y' w' v', 0 < orient (z (a x y)) (z (h x' y' w' v')) (z (b w v)))
    (ord : ∀ x y w v x' y' w' v', v4 true x y w v < v4 true x' y' w' v' → T x y w v < T x' y' w' v')
    (same : ∀ x y w v x' y' w' v', a x y = a x' y' → b w v = b w' v' → T x y w v = T x' y' w' v') : False := by
  choose g g1 g2 g3 g4 using low
  have Tne : ∀ x y w v x' y' w' v', v4 true x y w v ≠ v4 true x' y' w' v' → T x y w v ≠ T x' y' w' v' := fun x y w v x' y' w' v' n e => by
    rcases lt_or_gt_of_ne n with l | l
    · exact absurd (ord _ _ _ _ _ _ _ _ l) (by rw [e]; exact lt_irrefl _)
    · exact absurd (ord _ _ _ _ _ _ _ _ l) (by rw [e]; exact lt_irrefl _)
  let H := fun x y w v c => ht s d (T x y w v) c
  have pos : ∀ x y w v, ∀ c ∈ S, c ≠ a x y → c ≠ h x y w v → c ≠ b w v → 0 < ph5 (frm (g x y w v) (T x y w v)) (lft (z c) (s c) (d c)) := fun x y w v c hc n1 n2 n3 => by
    rw [frm_lft]; have := g4 x y w v c hc n1 n2 n3; unfold ht at this; linarith
  have own : ∀ x y w v c, ev (g x y w v) (z c) = ht s d (T x y w v) c → ph5 (frm (g x y w v) (T x y w v)) (lft (z c) (s c) (d c)) = 0 := fun x y w v c e => by
    rw [frm_lft, e]; unfold ht; ring
  let L : ι → Grid.V5 := fun c => lft (z c) (s c) (d c)
  refine z_table (a := fun i => L (a (b1 i) (b0 i))) (b := fun i => L (b (b1 i) (b0 i))) (x := fun U => L (h (b1 (ia U)) (b0 (ia U)) (b1 (ib U)) (b0 (ib U))))
    (y := fun U => frm (g (b1 (ia U)) (b0 (ia U)) (b1 (ib U)) (b0 (ib U))) (T (b1 (ia U)) (b0 (ia U)) (b1 (ib U)) (b0 (ib U))))
    (t := fun U => T (b1 (ia U)) (b0 (ia U)) (b1 (ib U)) (b0 (ib U))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun U _ => own _ _ _ _ _ (g1 _ _ _ _)
  · exact fun U _ => own _ _ _ _ _ (g3 _ _ _ _)
  · exact fun U _ => own _ _ _ _ _ (g2 _ _ _ _)
  · intro U hU i hi n
    refine pos _ _ _ _ _ (aS _ _) (fun e => ?_) (nah _ _ _ _ _ _) (nab _ _ _ _)
    exact Tne _ _ _ _ _ _ _ _ (v4_ne (digits hi (mm_eq hU).2.1 n)).1 (same _ _ false false _ _ false false e rfl)
  · intro U hU i hi n
    refine pos _ _ _ _ _ (bS _ _) (fun e => nab _ _ _ _ e.symm) (nbh _ _ _ _ _ _) (fun e => ?_)
    exact Tne _ _ _ _ _ _ _ _ (v4_ne (digits hi (mm_eq hU).2.2 n)).2 (same false false _ _ false false _ _ rfl e)
  · intro U hU V hV n
    exact pos _ _ _ _ _ (hS _ _ _ _) (fun e => nah _ _ _ _ _ _ e.symm) (fun e => n (congrArg L e)) (fun e => nbh _ _ _ _ _ _ e.symm)
  · exact fun U _ => frm_e1 _ _
  · exact fun U _ => frm_e2 _ _
  · intro i j hij hj
    refine ord _ _ _ _ _ _ _ _ ?_
    have : ∀ i j : Fin 12, i < j → v4 true (b1 (ia i)) (b0 (ia i)) (b1 (ib i)) (b0 (ib i)) < v4 true (b1 (ia j)) (b0 (ia j)) (b1 (ib j)) (b0 (ib j)) := by decide
    exact this ⟨i, by omega⟩ ⟨j, hj⟩ hij
  · intro i _ U _ j _
    simp only [L]; rw [lft_det]; exact dir _ _ _ _ _ _ _ _

/-- the mirror image of a plane point -/
def mir (p : Pl) : Pl := (p.2, p.1)
lemma Low.mir {z : ι → Pl} {H : ι → ℝ} {S : Finset ι} {a x b : ι} (h : Low z H S a x b) : Low (fun c => mir (z c)) H S b x a := by
  obtain ⟨g, g1, g2, g3, g4⟩ := h
  have e : ∀ p : Pl, ev (g.2.1, g.1, g.2.2) (CP.mir p) = ev g p := fun p => by simp only [ev, CP.mir]; ring
  exact ⟨(g.2.1, g.1, g.2.2), by rw [e, g3], by rw [e, g2], by rw [e, g1], fun c hc h1 h2 h3 => by rw [e]; exact g4 c hc h3 h2 h1⟩

lemma v4_mir (x y w v : Bool) : v4 false x y w v = v4 true w v x y := by cases x <;> cases y <;> cases w <;> cases v <;> rfl

/-- two members of a family at one time are equal -/
lemma FamU.inj (S : FamU ι) {f f' : ι × ι × ι} (hf : f ∈ S.F) (hf' : f' ∈ S.F) (e : S.τ f = S.τ f') : f = f' := by
  obtain ⟨m1, m2, m3, g, g1, g2, g3, g4⟩ := S.mem f hf
  obtain ⟨n1, n2, n3, g', h1, h2, h3, h4⟩ := S.mem f' hf'
  rw [← e] at h1 h2 h3 h4
  have sA : ∀ a ∈ S.A, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_left _ (mem_union_left _ h)
  have sX : ∀ a ∈ S.X, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_left _ (mem_union_right _ h)
  have sB : ∀ a ∈ S.B, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_right _ h
  have l : ∀ c ∈ S.A ∪ S.X ∪ S.B, ev g (S.z c) ≤ ht S.s S.d (S.τ f) c := fun c hc => by
    by_cases a1 : c = f.1
    · rw [a1, g1]
    by_cases a2 : c = f.2.1
    · rw [a2, g2]
    by_cases a3 : c = f.2.2
    · rw [a3, g3]
    exact (g4 c hc a1 a2 a3).le
  have l' : ∀ c ∈ S.A ∪ S.X ∪ S.B, ev g' (S.z c) ≤ ht S.s S.d (S.τ f) c := fun c hc => by
    by_cases a1 : c = f'.1
    · rw [a1, h1]
    by_cases a2 : c = f'.2.1
    · rw [a2, h2]
    by_cases a3 : c = f'.2.2
    · rw [a3, h3]
    exact (h4 c hc a1 a2 a3).le
  have k := S.T.star (l := g' - g) m1 n1 m2 n2 m3 n3 (by rw [ev_sub, g1]; linarith [l' _ (sA _ m1)]) (by rw [ev_sub, h1]; linarith [l _ (sA _ n1)])
    (by rw [ev_sub, g2]; linarith [l' _ (sX _ m2)]) (by rw [ev_sub, h2]; linarith [l _ (sX _ n2)])
    (by rw [ev_sub, g3]; linarith [l' _ (sB _ m3)]) (by rw [ev_sub, h3]; linarith [l _ (sB _ n3)])
  have q1 : f.1 = f'.1 := by
    by_contra n
    have := h4 f.1 (sA _ m1) n (S.T.nax m1 n2) (S.T.nba n3 m1).symm
    have := k (S.z f.1); rw [ev_sub, g1] at this; linarith
  have q2 : f.2.1 = f'.2.1 := by
    by_contra n
    have := h4 f.2.1 (sX _ m2) (S.T.nax n1 m2).symm n (S.T.nxb m2 n3)
    have := k (S.z f.2.1); rw [ev_sub, g2] at this; linarith
  exact S.sax f hf f' hf' q1 q2

/-- **Theorem B in the plane** -/
theorem planeB (δ : ℝ) (hδ : 0 < δ) : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : FamU ι), S.A.card ≤ n → S.X.card ≤ n → S.B.card ≤ n →
    (S.F.card : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨n0, h0⟩ := theoremA δ hδ fun d => ⌈1 + (3600 / d) ^ 2⌉₊ + 1
  refine ⟨n0, fun n hn ι _ _ S cA cX cB => ?_⟩
  by_contra hc
  push Not at hc
  let R : {a // a ∈ S.A} → {b // b ∈ S.B} → Prop := fun a b => ∃ x, (a.1, x, b.1) ∈ S.F
  let hb : {a // a ∈ S.A} → {b // b ∈ S.B} → ι := fun a b => if h : R a b then h.choose else a.1
  have hbs : ∀ a b, R a b → (a.1, hb a b, b.1) ∈ S.F := fun a b h => by simp only [hb, dif_pos h]; exact h.choose_spec
  have hbu : ∀ f (hf : f ∈ S.F), f = (f.1, hb ⟨f.1, (S.mem f hf).1⟩ ⟨f.2.2, (S.mem f hf).2.2.1⟩, f.2.2) := fun f hf =>
    S.sab f hf _ (hbs ⟨f.1, (S.mem f hf).1⟩ ⟨f.2.2, (S.mem f hf).2.2.1⟩ ⟨f.2.1, hf⟩) rfl rfl
  let t : {a // a ∈ S.A} → {b // b ∈ S.B} → ℝ := fun a b => S.τ (a.1, hb a b, b.1)
  have cut : CutP R t n fun d => ⌈1 + (3600 / d) ^ 2⌉₊ + 1 := by
    intro d d0 _ d2
    have D1 : 1 ≤ ⌈d * n⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    obtain ⟨N, ρ, r1, r2, r3, r4⟩ := cut_lemmaU S (fun f hf f' hf' e => S.inj hf hf' e) n ⌈d * n⌉₊ D1 cA cX cB
    have up : ((⌈d * n⌉₊ : ℕ) : ℝ) ≤ d * n + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have lo : d * n ≤ ((⌈d * n⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    refine ⟨fun a b => ρ (a.1, hb a b, b.1), fun a b h => ?_, fun a b a' b' h h' e => r2 _ (hbs a b h) _ (hbs a' b' h') e, fun a l => ?_, fun b l => ?_⟩
    · refine (r1 _ (hbs a b h)).trans (Nat.lt_succ_of_le ?_)
      have : (N : ℝ) ≤ 1 + (3600 / d) ^ 2 := by
        refine r4.trans ?_
        have : 3600 * (n : ℝ) / (⌈d * n⌉₊ : ℕ) ≤ 3600 / d := by
          rw [div_le_div_iff₀ (by linarith) d0]; nlinarith
        have : (0 : ℝ) ≤ 3600 * (n : ℝ) / (⌈d * n⌉₊ : ℕ) := by positivity
        gcongr
      exact_mod_cast this.trans (Nat.le_ceil _)
    · refine le_trans (Nat.cast_le.mpr ((card_le_card_of_injOn (fun b => (a.1, hb a b, b.1)) (fun b h => ?_) fun b _ b' _ e => ?_).trans (r3 a.1 l))) up
      · obtain ⟨h1, h2⟩ := mem_pick.mp (mem_coe.mp h)
        exact mem_coe.mpr (mem_filter.mpr ⟨hbs a b h1, h2, Or.inl rfl⟩)
      · exact Subtype.ext (congrArg (fun f => f.2.2) e)
    · refine le_trans (Nat.cast_le.mpr ((card_le_card_of_injOn (fun a => (a.1, hb a b, b.1)) (fun a h => ?_) fun a _ a' _ e => ?_).trans (r3 b.1 l))) up
      · obtain ⟨h1, h2⟩ := mem_pick.mp (mem_coe.mp h)
        exact mem_coe.mpr (mem_filter.mpr ⟨hbs a b h1, h2, Or.inr (Or.inr rfl)⟩)
      · exact Subtype.ext (congrArg (fun f => f.1) e)
  have cnt : S.F.card ≤ nn R := by
    refine card_le_card_of_surjOn (fun x : {a // a ∈ S.A} × {b // b ∈ S.B} => (x.1.1, hb x.1 x.2, x.2.1)) fun f hf => ?_
    have hf := mem_coe.mp hf
    exact ⟨(⟨f.1, (S.mem f hf).1⟩, ⟨f.2.2, (S.mem f hf).2.2.1⟩), mem_coe.mpr (mem_pick.mpr ⟨f.2.1, hf⟩), (hbu f hf).symm⟩
  have cnt' : (S.F.card : ℝ) ≤ nn R := by exact_mod_cast cnt
  have sA : ∀ a ∈ S.A, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_left _ (mem_union_left _ h)
  have sX : ∀ a ∈ S.X, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_left _ (mem_union_right _ h)
  have sB : ∀ a ∈ S.B, a ∈ S.A ∪ S.X ∪ S.B := fun a h => mem_union_right _ h
  rcases h0 n hn _ _ R t (by simpa using cA) (by simpa using cB) cut (hc.le.trans cnt') with ⟨a, b, m, o⟩ | ⟨a, b, m, o⟩
  · have M : ∀ x y w v, _ := fun x y w v => S.mem _ (hbs _ _ (m x y w v))
    exact noZ (z := S.z) (s := S.s) (d := S.d) (S := S.A ∪ S.X ∪ S.B) (a := fun x y => (a x y).1) (b := fun x y => (b x y).1) (h := fun x y w v => hb (a x y) (b w v))
      (T := fun x y w v => t (a x y) (b w v)) (fun x y w v => (M x y w v).2.2.2) (fun x y => sA _ (a x y).2) (fun x y => sB _ (b x y).2) (fun x y w v => sX _ (M x y w v).2.1)
      (fun x y w v => (S.T.nba (b w v).2 (a x y).2).symm) (fun x y x' y' w v => S.T.nax (a x y).2 (M x' y' w v).2.1) (fun w v x' y' w' v' => (S.T.nxb (M x' y' w' v').2.1 (b w v).2).symm)
      (fun x y w v x' y' w' v' => S.T.pos _ (a x y).2 _ (M x' y' w' v').2.1 _ (b w v).2) o
      (fun x y w v x' y' w' v' e e' => by simp only [t]; rw [Subtype.ext e, Subtype.ext e'])
  · have M : ∀ x y w v, _ := fun x y w v => S.mem _ (hbs _ _ (m x y w v))
    exact noZ (z := fun c => mir (S.z c)) (s := S.s) (d := S.d) (S := S.A ∪ S.X ∪ S.B) (a := fun x y => (b x y).1) (b := fun x y => (a x y).1)
      (h := fun x y w v => hb (a w v) (b x y))
      (T := fun x y w v => t (a w v) (b x y)) (fun x y w v => (M w v x y).2.2.2.mir) (fun x y => sB _ (b x y).2) (fun x y => sA _ (a x y).2) (fun x y w v => sX _ (M w v x y).2.1)
      (fun x y w v => S.T.nba (b x y).2 (a w v).2) (fun x y x' y' w v => (S.T.nxb (M w v x' y').2.1 (b x y).2).symm) (fun w v x' y' w' v' => S.T.nax (a w v).2 (M w' v' x' y').2.1)
      (fun x y w v x' y' w' v' => by
        have := S.T.pos _ (a w v).2 _ (M w' v' x' y').2.1 _ (b x y).2
        unfold orient mir at *; linarith)
      (fun x y w v x' y' w' v' q => o _ _ _ _ _ _ _ _ (by rw [v4_mir, v4_mir]; exact q))
      (fun x y w v x' y' w' v' e e' => by simp only [t]; rw [Subtype.ext e, Subtype.ext e'])
end Shapes.CP
#print axioms Shapes.CP.planeB
