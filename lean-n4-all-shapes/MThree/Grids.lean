import MThree.Quoted

/-!
# P833, Theorem 10, step (6): complete grids in dense sets of pairs with few sums
-/
open Finset
open scoped Pointwise
namespace Shapes.MThree

/-- few sums of a sum set carry over to the union -/
lemma union_sums (A B : Finset ℤ) (C c n : ℝ) (hc : 0 < c) (hC : 0 < C) (hn : 0 < n) (h : ((A + B).card : ℝ) ≤ C * n) (hA : c * n ≤ A.card) (hB : c * n ≤ B.card) :
    (((A ∪ B) + (A ∪ B)).card : ℝ) ≤ (2 * C ^ 2 / c + C) / c * (A ∪ B).card := by
  have pA : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hA
  have pB : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hB
  have r1 : ((A + A).card : ℝ) * B.card ≤ (A + B).card * (A + B).card := by
    have := ruzsa_triangle_inequality_add_add_add A B A
    rw [add_comm B A] at this; exact_mod_cast this
  have r2 : ((B + B).card : ℝ) * A.card ≤ (A + B).card * (A + B).card := by
    have := ruzsa_triangle_inequality_add_add_add B A B
    rw [add_comm B A] at this; exact_mod_cast this
  have sq : ((A + B).card : ℝ) * (A + B).card ≤ (C * n) * (C * n) := by gcongr
  have b1 : ((A + A).card : ℝ) ≤ C ^ 2 / c * n := by
    have : ((A + A).card : ℝ) * (c * n) ≤ (C ^ 2 / c * n) * (c * n) := by
      refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans (r1.trans (sq.trans (le_of_eq ?_))); field_simp
    exact le_of_mul_le_mul_right this (by positivity)
  have b2 : ((B + B).card : ℝ) ≤ C ^ 2 / c * n := by
    have : ((B + B).card : ℝ) * (c * n) ≤ (C ^ 2 / c * n) * (c * n) := by
      refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans (r2.trans (sq.trans (le_of_eq ?_))); field_simp
    exact le_of_mul_le_mul_right this (by positivity)
  have sub : (A ∪ B) + (A ∪ B) ⊆ ((A + A) ∪ (B + B)) ∪ (A + B) := fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact mem_union_left _ (mem_union_left _ (add_mem_add ha hb))
    · exact mem_union_right _ (add_mem_add ha hb)
    · exact mem_union_right _ (by rw [add_comm a b]; exact add_mem_add hb ha)
    · exact mem_union_left _ (mem_union_right _ (add_mem_add ha hb))
  have c1 : (((A ∪ B) + (A ∪ B)).card : ℝ) ≤ (A + A).card + (B + B).card + (A + B).card := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have c2 : (((A ∪ B) + (A ∪ B)).card : ℝ) ≤ (2 * C ^ 2 / c + C) * n := by
    refine c1.trans (le_trans (add_le_add (add_le_add b1 b2) h) (le_of_eq (by ring)))
  have c3 : c * n ≤ (A ∪ B).card := hA.trans (by exact_mod_cast card_le_card subset_union_left)
  refine c2.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **step (6)**: a dense set `S` of pairs of whole numbers with sums in a small set contains a complete grid -/
theorem grid_ints (hF : FreimanZ) (hFK : FurstenbergKatznelson) (c : ℝ) (hc : 0 < c) (M : ℕ) : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (A B E : Finset ℤ) (S : Finset (ℤ × ℤ)), A.card ≤ n →
    B.card ≤ n → E.card ≤ n → S ⊆ A ×ˢ B → (∀ z ∈ S, z.1 + z.2 ∈ E) → c * n ^ 2 ≤ S.card →
    ∃ (f g e : ℕ → ℤ), (∀ i < M, ∀ j < M, (f i, g j) ∈ S) ∧ (∀ i j, f i + g j = e (i + j)) ∧ (∀ i < M, ∀ i' < M, f i = f i' → i = i') ∧ ∀ i < M, ∀ i' < M, g i = g i' → i = i' := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | Mpos
  · exact ⟨0, fun n _ A B E S _ _ _ _ _ _ => ⟨0, 0, 0, by simp, by simp, by simp, by simp⟩⟩
  obtain ⟨C, c5, C0, c50, hb⟩ := bsg c hc
  obtain ⟨D, C2, hF⟩ := hF ((2 * C ^ 2 / c5 + C) / c5)
  set C3 := max C2 1 with hC3
  have C30 : 0 < C3 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ := c5 / (2 * C3) ^ 2 with hδ
  have δ0 : 0 < δ := by positivity
  -- the shape `{(i, j) : i, j < M}`
  let vv : Fin (M * M) → Fin 2 → ℤ := fun k => ![((finProdFinEquiv.symm k).1 : ℕ), ((finProdFinEquiv.symm k).2 : ℕ)]
  obtain ⟨N0, hN0⟩ := hFK 2 (M * M) vv δ δ0
  obtain ⟨n1, hn1⟩ := exists_nat_gt (((N0 + 1 : ℕ) : ℝ) ^ D / c5)
  refine ⟨n1 + 1, fun n hn A B E S hA hB hE hS hsum hcard => ?_⟩
  have npos : 0 < n := by omega
  have np : (0 : ℝ) < n := by exact_mod_cast npos
  obtain ⟨A1, hA1, B1, hB1, h1, h2⟩ := hb n npos A B E S hA hB hE hS hsum hcard
  set S1 := S.filter fun z => z.1 ∈ A1 ∧ z.2 ∈ B1 with hS1
  have sub1 : S1 ⊆ A1 ×ˢ B1 := fun z hz => mem_product.mpr (mem_filter.mp hz).2
  have prod : c5 * n ^ 2 ≤ (A1.card : ℝ) * B1.card := h2.trans (by exact_mod_cast (card_le_card sub1).trans (card_product _ _).le)
  have a1n : (A1.card : ℝ) ≤ n := by exact_mod_cast (card_le_card hA1).trans hA
  have b1n : (B1.card : ℝ) ≤ n := by exact_mod_cast (card_le_card hB1).trans hB
  have a1c : c5 * n ≤ A1.card := by
    have : c5 * n * n ≤ A1.card * n := by
      calc c5 * n * n = c5 * n ^ 2 := by ring
        _ ≤ _ := prod
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right this np
  have b1c : c5 * n ≤ B1.card := by
    have : n * (c5 * n) ≤ n * B1.card := by
      calc (n : ℝ) * (c5 * n) = c5 * n ^ 2 := by ring
        _ ≤ _ := prod
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_left this np
  set W := A1 ∪ B1 with hW
  have Wc : c5 * n ≤ W.card := a1c.trans (by exact_mod_cast card_le_card subset_union_left)
  have Wp : (0 : ℝ) < W.card := lt_of_lt_of_le (by positivity) Wc
  have Wu : (W.card : ℝ) ≤ 2 * n := by
    have : (W.card : ℝ) ≤ A1.card + B1.card := by exact_mod_cast card_union_le _ _
    linarith
  obtain ⟨d, hd, x0, v, N, hv, hV⟩ := hF W (card_pos.mp (by exact_mod_cast Wp)) (union_sums A1 B1 C c5 n c50 C0 np h1 a1c b1c)
  -- one point of the box for each element
  choose! pt pt1 pt2 using hv
  let Box : Finset (Fin d → ℕ) := Fintype.piFinset fun i => range (N i)
  have cBox : Box.card = ∏ i, N i := by simp [Box]
  have ptB : ∀ a ∈ W, pt a ∈ Box := fun a ha => Fintype.mem_piFinset.mpr fun i => mem_range.mpr (pt1 a ha i)
  have ptI : ∀ a ∈ W, ∀ b ∈ W, pt a = pt b → a = b := fun a ha b hb e => by rw [pt2 a ha, pt2 b hb, e]
  have cW : W.card ≤ Box.card := card_le_card_of_injOn pt ptB fun a ha b hb e => ptI a ha b hb e
  have cV : (Box.card : ℝ) ≤ 2 * C3 * n := by
    rw [cBox]
    refine hV.trans ?_
    calc C2 * (W.card : ℝ) ≤ C3 * W.card := by gcongr; exact le_max_left _ _
      _ ≤ C3 * (2 * n) := by gcongr
      _ = _ := by ring
  -- the box is large, so one side is long
  have big : (N0 + 1) ^ D < Box.card := by
    have h3 : ((N0 + 1 : ℕ) : ℝ) ^ D < c5 * n := by
      have := (div_lt_iff₀ c50).mp hn1
      have : (n1 : ℝ) ≤ n := by exact_mod_cast (by omega : n1 ≤ n)
      nlinarith
    have : ((N0 + 1 : ℕ) : ℝ) ^ D < Box.card := h3.trans_le (Wc.trans (by exact_mod_cast cW))
    exact_mod_cast this
  obtain ⟨i0, hi0⟩ : ∃ i0, N0 < N i0 := by
    by_contra hh; push Not at hh
    have : Box.card ≤ (N0 + 1) ^ D := by
      rw [cBox]
      calc ∏ i, N i ≤ ∏ _i : Fin d, (N0 + 1) := prod_le_prod' fun i _ => (hh i).trans (Nat.le_succ _)
        _ = (N0 + 1) ^ d := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hd
    omega
  let Bx0 : Finset (Fin d → ℕ) := Fintype.piFinset fun i => if i = i0 then {0} else range (N i)
  have cB0 : Bx0.card * N i0 = Box.card := by
    rw [cBox, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i0), ← mul_prod_erase univ (fun i => N i) (mem_univ i0)]
    have : ∏ i ∈ univ.erase i0, (if i = i0 then ({0} : Finset ℕ) else range (N i)).card = ∏ i ∈ univ.erase i0, N i :=
      prod_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi), card_range]
    rw [this]; simp [mul_comm]
  -- the most popular slice
  let key : ℤ × ℤ → (Fin d → ℕ) × (Fin d → ℕ) := fun z => (Function.update (pt z.1) i0 0, Function.update (pt z.2) i0 0)
  have sW : ∀ z ∈ S1, z.1 ∈ W ∧ z.2 ∈ W := fun z hz => ⟨mem_union_left _ (mem_product.mp (sub1 hz)).1, mem_union_right _ (mem_product.mp (sub1 hz)).2⟩
  have up : ∀ a ∈ W, Function.update (pt a) i0 0 ∈ Bx0 := fun a ha => Fintype.mem_piFinset.mpr fun i => by
    by_cases h : i = i0
    · subst h; simp
    · rw [Function.update_of_ne h, if_neg h]; exact mem_range.mpr (pt1 a ha i)
  have maps : ∀ z ∈ S1, key z ∈ Bx0 ×ˢ Bx0 := fun z hz => mem_product.mpr ⟨up _ (sW z hz).1, up _ (sW z hz).2⟩
  have B0p : 0 < Bx0.card := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at cB0; omega
  obtain ⟨y, _, hy⟩ : ∃ y ∈ Bx0 ×ˢ Bx0, S1.card ≤ (Bx0 ×ˢ Bx0).card * (S1.filter fun z => key z = y).card := by
    by_contra hh; push Not at hh
    have := card_eq_sum_card_fiberwise (f := key) (s := S1) (t := Bx0 ×ˢ Bx0) maps
    have ne : (Bx0 ×ˢ Bx0).Nonempty := by rw [← card_pos, card_product]; positivity
    have l : ∑ y ∈ Bx0 ×ˢ Bx0, (Bx0 ×ˢ Bx0).card * (S1.filter fun z => key z = y).card < ∑ y ∈ Bx0 ×ˢ Bx0, S1.card := sum_lt_sum_of_nonempty ne hh
    rw [← mul_sum, ← this, sum_const, smul_eq_mul] at l
    exact lt_irrefl _ l
  set T := S1.filter fun z => key z = y with hT
  let pl : ℤ × ℤ → Fin 2 → ℤ := fun z => ![(pt z.1 i0 : ℤ) + 1, (pt z.2 i0 : ℤ) + 1]
  have plI : Set.InjOn pl T := fun z hz z' hz' e => by
    obtain ⟨h3, h4⟩ := mem_filter.mp hz
    obtain ⟨h3', h4'⟩ := mem_filter.mp hz'
    have k := h4.trans h4'.symm
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [pl, Matrix.cons_val_zero, Matrix.cons_val_one, add_left_inj, Nat.cast_inj] at e0 e1
    have same : ∀ {a b : ℤ}, a ∈ W → b ∈ W → Function.update (pt a) i0 0 = Function.update (pt b) i0 0 → pt a i0 = pt b i0 → a = b := fun {a b} ha hb h h' =>
      ptI a ha b hb (funext fun i => by
        by_cases hi : i = i0
        · rw [hi, h']
        · have := congrFun h i; rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this)
    exact Prod.ext (same (sW z h3).1 (sW z' h3').1 (Prod.mk.inj k).1 e0) (same (sW z h3).2 (sW z' h3').2 (Prod.mk.inj k).2 e1)
  have dens : δ * (N i0 : ℝ) ^ 2 ≤ (T.image pl).card := by
    rw [card_image_of_injOn plI]
    have h3 : (S1.card : ℝ) ≤ (Bx0.card : ℝ) ^ 2 * T.card := by
      rw [card_product] at hy
      have : (S1.card : ℝ) ≤ (Bx0.card * Bx0.card : ℝ) * T.card := by exact_mod_cast hy
      rwa [sq]
    have h4 : (Bx0.card : ℝ) * N i0 = Box.card := by exact_mod_cast cB0
    have p0 : (0 : ℝ) < Bx0.card := by exact_mod_cast B0p
    have h5 : δ * (Box.card : ℝ) ^ 2 ≤ S1.card := by
      refine le_trans ?_ h2
      rw [hδ]
      calc c5 / (2 * C3) ^ 2 * (Box.card : ℝ) ^ 2 ≤ c5 / (2 * C3) ^ 2 * (2 * C3 * n) ^ 2 := by gcongr
        _ = c5 * n ^ 2 := by field_simp
    have h6 : (Bx0.card : ℝ) ^ 2 * (δ * (N i0 : ℝ) ^ 2) ≤ (Bx0.card : ℝ) ^ 2 * T.card := by
      refine le_trans (le_of_eq ?_) (h5.trans h3); rw [← h4]; ring
    exact le_of_mul_le_mul_left h6 (by positivity)
  obtain ⟨a, t, t0, hat⟩ := hN0 (N i0) hi0.le (T.image pl) (fun x hx i => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have w := sW z (mem_filter.mp hz).1
    have l1 := pt1 _ w.1 i0; have l2 := pt1 _ w.2 i0
    fin_cases i
    · show (1 : ℤ) ≤ (pt z.1 i0 : ℤ) + 1 ∧ (pt z.1 i0 : ℤ) + 1 ≤ N i0; omega
    · show (1 : ℤ) ≤ (pt z.2 i0 : ℤ) + 1 ∧ (pt z.2 i0 : ℤ) + 1 ≤ N i0; omega) dens
  -- the elements of the grid
  have el : ∀ w ∈ W, ∀ u : Fin d → ℕ, Function.update (pt w) i0 0 = u → w = x0 + (pt w i0 : ℤ) * v i0 + ∑ i ∈ univ.erase i0, (u i : ℤ) * v i := fun w hw u hu => by
    conv_lhs => rw [pt2 w hw, ← add_sum_erase univ _ (mem_univ i0)]
    rw [← add_assoc]; congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [← hu, Function.update_of_ne (ne_of_mem_erase hi)]
  let α : ℤ := x0 + (a 0 - 1) * v i0 + ∑ i ∈ univ.erase i0, (y.1 i : ℤ) * v i
  let β : ℤ := x0 + (a 1 - 1) * v i0 + ∑ i ∈ univ.erase i0, (y.2 i : ℤ) * v i
  let f : ℕ → ℤ := fun i => α + t * i * v i0
  let g : ℕ → ℤ := fun j => β + t * j * v i0
  have mem : ∀ i < M, ∀ j < M, (f i, g j) ∈ S1 ∧ (pt (f i) i0 : ℤ) + 1 = a 0 + t * i ∧ (pt (g j) i0 : ℤ) + 1 = a 1 + t * j := by
    intro i hi j hj
    have h3 := hat (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩))
    obtain ⟨z, hz, e⟩ := mem_image.mp h3
    obtain ⟨z1, z2⟩ := mem_filter.mp hz
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [pl, vv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have w := sW z z1
    have f1 := el _ w.1 _ (congrArg Prod.fst z2)
    have g1 := el _ w.2 _ (congrArg Prod.snd z2)
    have f2 : z.1 = f i := by
      rw [f1]; simp only [f, α]; rw [show (pt z.1 i0 : ℤ) = a 0 + t * i - 1 by linarith]; ring
    have g2 : z.2 = g j := by
      rw [g1]; simp only [g, β]; rw [show (pt z.2 i0 : ℤ) = a 1 + t * j - 1 by linarith]; ring
    rw [← f2, ← g2]
    exact ⟨z1, e0, e1⟩
  refine ⟨f, g, fun k => α + β + t * k * v i0, fun i hi j hj => (mem_filter.mp (mem i hi j hj).1).1, fun i j => ?_, fun i hi i' hi' e => ?_, fun i hi i' hi' e => ?_⟩
  · simp only [f, g]; push_cast; ring
  · have h3 := (mem i hi 0 Mpos).2.1
    have h4 := (mem i' hi' 0 Mpos).2.1
    rw [e, h4] at h3
    have : t * (i' : ℤ) = t * i := by linarith
    exact_mod_cast (mul_left_cancel₀ t0.ne' this).symm
  · have h3 := (mem 0 Mpos i hi).2.2
    have h4 := (mem 0 Mpos i' hi').2.2
    rw [e, h4] at h3
    have : t * (i' : ℤ) = t * i := by linarith
    exact_mod_cast (mul_left_cancel₀ t0.ne' this).symm

namespace Sys

/-- a complete grid of members: `(p_i, q_j, x_(i+j))` -/
def HasGrid {P Q X : Type} (M : Finset (P × Q × X)) (N : ℕ) : Prop := ∃ (p : ℕ → P) (q : ℕ → Q) (x : ℕ → X), (∀ i < N, ∀ j < N, (p i, q j, x (i + j)) ∈ M) ∧
  (∀ i < N, ∀ i' < N, p i = p i' → i = i') ∧ ∀ j < N, ∀ j' < N, q j = q j' → j = j'

/-- **Theorem 10 of P833 for the abstract systems, from the two named assumptions** -/
theorem thm10 (hF : FreimanZ) (hFK : FurstenbergKatznelson) (c : ℝ) (hc : 0 < c) (N : ℕ) : ∃ n0 : ℕ, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (S : Sys P Q X) (n : ℕ),
    Fintype.card P ≤ n → Fintype.card Q ≤ n → Fintype.card X ≤ n → n0 ≤ n → c * n ^ 2 ≤ S.M.card → HasGrid S.M N := by
  classical
  obtain ⟨L, hL⟩ := near (c / 2) (by linarith)
  obtain ⟨c', c'0, n1, hI⟩ := ints (c / 2) (by linarith) L
  obtain ⟨n2, hG⟩ := grid_ints hF hFK c' c'0 N
  refine ⟨n1 + n2 + 1, fun P Q X _ _ _ S n cp cq cx nn hcard => ?_⟩
  have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := hL P Q X S n cp cq cx (S.M.filter fun m => L ≤ S.Dp m ∨ L ≤ S.Dq m ∨ L ≤ S.Dx m) (filter_subset _ _) fun m hm => (mem_filter.mp hm).2
  have h2 : (S.M.card : ℝ) = (S.M.filter fun m => L ≤ S.Dp m ∨ L ≤ S.Dq m ∨ L ≤ S.Dx m).card + (S.M.filter fun m => ¬ (L ≤ S.Dp m ∨ L ≤ S.Dq m ∨ L ≤ S.Dx m)).card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S.M) _).symm
  obtain ⟨f, g, h, M4, s4, c4, sm, inj⟩ := hI P Q X S n cp cq cx (by omega) (S.M.filter fun m => ¬ (L ≤ S.Dp m ∨ L ≤ S.Dq m ∨ L ≤ S.Dx m)) (filter_subset _ _)
    (fun m hm => by have := (mem_filter.mp hm).2; push Not at this; exact this) (by linarith)
  have s4' : M4 ⊆ S.M := s4.trans (filter_subset _ _)
  let T := M4.image fun m => (f m.1, g m.2.1)
  have cT : T.card = M4.card := card_image_of_injOn fun m hm m' hm' e => by
    by_contra hne
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact (S.dis m (s4' hm) m' (s4' hm') hne).1 ⟨(inj m hm m' hm').1 e1, (inj m hm m' hm').2.1 e2⟩
  have ci : ∀ {R : Type} [Fintype R] (r : R → ℤ), (univ.image r).card ≤ Fintype.card R := fun r => card_image_le.trans card_univ.le
  obtain ⟨F, G, e, g1, g2, g3, g4⟩ := hG n (by omega) (univ.image f) (univ.image g) (univ.image h) T ((ci f).trans cp) ((ci g).trans cq) ((ci h).trans cx)
    (fun z hz => by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩)
    (fun z hz => by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
      rw [sm m hm]; exact mem_image_of_mem _ (mem_univ _)) (by rw [cT]; exact c4)
  have ex : ∀ i j, ∃ m, i < N → j < N → m ∈ M4 ∧ f m.1 = F i ∧ g m.2.1 = G j := fun i j => by
    have ne : M4.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < M4.card := lt_of_lt_of_le (by positivity) c4
      exact_mod_cast this
    by_cases hi : i < N ∧ j < N
    · obtain ⟨m, hm, e⟩ := mem_image.mp (g1 i hi.1 j hi.2)
      exact ⟨m, fun _ _ => ⟨hm, Prod.mk.inj e⟩⟩
    · exact ⟨ne.choose, fun a b => absurd ⟨a, b⟩ hi⟩
  choose mm hmm using ex
  -- the hub of the sum `k`
  let xx : ℕ → X := fun k => if k < N then (mm k 0).2.2 else (mm (N - 1) (k + 1 - N)).2.2
  refine ⟨fun i => (mm i 0).1, fun j => (mm 0 j).2.1, xx, fun i hi j hj => ?_, fun i hi i' hi' h => ?_, fun j hj j' hj' h => ?_⟩
  · have N0 : 0 < N := by omega
    obtain ⟨a1, a2, a3⟩ := hmm i j hi hj
    obtain ⟨b1, b2, b3⟩ := hmm i 0 hi N0
    obtain ⟨d1, d2, d3⟩ := hmm 0 j N0 hj
    have e1 : (mm i 0).1 = (mm i j).1 := (inj _ b1 _ a1).1 (b2.trans a2.symm)
    have e2 : (mm 0 j).2.1 = (mm i j).2.1 := (inj _ d1 _ a1).2.1 (d3.trans a3.symm)
    have e3 : xx (i + j) = (mm i j).2.2 := by
      simp only [xx]
      split_ifs with hk
      · obtain ⟨r1, r2, r3⟩ := hmm (i + j) 0 hk N0
        refine (inj _ r1 _ a1).2.2 ?_
        rw [← sm _ r1, ← sm _ a1, r2, r3, a2, a3, g2, g2, add_zero]
      · obtain ⟨r1, r2, r3⟩ := hmm (N - 1) (i + j + 1 - N) (by omega) (by omega)
        refine (inj _ r1 _ a1).2.2 ?_
        rw [← sm _ r1, ← sm _ a1, r2, r3, a2, a3, g2, g2]
        congr 1; omega
    show ((mm i 0).1, (mm 0 j).2.1, xx (i + j)) ∈ S.M
    rw [e1, e2, e3]; exact s4' a1
  · have N0 : 0 < N := by omega
    exact g3 i hi i' hi' ((hmm i 0 hi N0).2.1.symm.trans ((congrArg f h).trans (hmm i' 0 hi' N0).2.1))
  · have N0 : 0 < N := by omega
    exact g4 j hj j' hj' ((hmm 0 j N0 hj).2.2.symm.trans ((congrArg g h).trans (hmm 0 j' N0 hj').2.2))
end Sys
end Shapes.MThree
#print axioms Shapes.MThree.Sys.thm10
