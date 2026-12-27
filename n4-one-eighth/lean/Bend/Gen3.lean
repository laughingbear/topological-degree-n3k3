import Bend.Norm2

/-!
# P1099: the general theorem for both sides bent: (UP) with `f = o(n²)` gives `o(n²)` without an uphill direction
-/
open Finset Filter Topology
namespace Shapes.Bend
open Shapes.Loeb
variable {A B X : Type}

/-- `t + α ≤ β - t` -/
def Half (l0 l1 : ℝ) (C : Vec A B X) (m : A × B × X) : Prop := d2 (C.a m.1) (C.x m.2.2) * lf2 l0 l1 (C.b m.2.1) ≤ d2 (C.x m.2.2) (C.b m.2.1) * lf2 l0 l1 (C.a m.1)

set_option maxHeartbeats 1000000 in
/-- **in general position and with `t + α ≤ β - t`** -/
theorem gen1 {f : ℕ → ℝ} (hf : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) {c : ℝ} (c0 : 0 < c) : ∃ n0 : ℕ, ∀ Q : Class, Q.Closed → Q.UP f → ∀ n ≥ n0,
    ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (F : Finset (A × B × X)) (l0 l1 : ℝ), AtMost n A B X → Q n A B X C → C.Both → Gnr C → Pos l0 l1 C →
    C.Family F → (∀ m ∈ F, Half l0 l1 C m) → (#F : ℝ) < c * (n : ℝ) ^ 2 := by
  classical
  -- Theorem 21 for every size
  have t21 : ∀ i : ℕ, ∃ N : ℕ, ∀ Q : Class, Q.Closed → Q.UP f → ∀ n ≥ N, ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (S : Finset (A × B × X)) (l0 l1 m0 m1 D : ℝ),
      1 ≤ i → AtMost n A B X → Q n A B X C → C.Family S → 0 < D → Pos l0 l1 C → 0 < l0 * m1 - l1 * m0 → (∀ i, lf2 m0 m1 (C.a i) < 0) → (∀ k, 0 < lf2 m0 m1 (C.x k)) → (∀ j, 0 < lf2 m0 m1 (C.b j)) →
      (∀ m ∈ S, lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) - lf2 m0 m1 (C.a m.1) / lf2 l0 l1 (C.a m.1) ≤ lf2 m0 m1 (C.b m.2.1) / lf2 l0 l1 (C.b m.2.1) - lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) ∧
        D ≤ i * (lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) - lf2 m0 m1 (C.a m.1) / lf2 l0 l1 (C.a m.1)) ∧
        lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) - lf2 m0 m1 (C.a m.1) / lf2 l0 l1 (C.a m.1) ≤ i * D) → (i : ℝ) * #S ≤ (n : ℝ) ^ 2 := fun i => by
    by_cases i1 : 1 ≤ i
    swap
    · exact ⟨0, fun Q _ _ n _ A B X _ _ _ C S l0 l1 m0 m1 D h => absurd h i1⟩
    obtain ⟨s0, p0, p1, hw⟩ := wide_of i i1
    have ip : (0 : ℝ) < i := by exact_mod_cast i1
    obtain ⟨N, hN⟩ := theorem21 f hf (1 / (i + 1)) s0 (by positivity) (by rw [div_lt_one (by positivity)]; linarith) p0 p1
    refine ⟨N, fun Q cl up n hn A B X _ _ _ C S l0 l1 m0 m1 D _ am hQ hS hD hl J ha hx hb h => ?_⟩
    obtain ⟨g, hg⟩ := hw A B X C l0 l1 m0 m1 D hD hl J ha hx hb S h
    have h1 := not_le.mp fun h2 => hN Q cl up n hn A B X C g S am hQ hS h2 hg
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h1
    have : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
    linarith
  choose N hN using t21
  by_contra hc; push Not at hc
  have ex : ∀ k : ℕ, Nonempty (Fn f c k) := fun k => by
    obtain ⟨Q, cl, up, n, hn, A, B, X, iA, iB, iX, C, F, l0, l1, am, hQ, hB, hG, hl, hF, hh, big⟩ := hc (k + 1 + ∑ i ∈ range (k + 1), N i)
    have np : 0 < n := by omega
    have npR : (0 : ℝ) < n := by exact_mod_cast np
    have Fp : 0 < #F := by have : (0 : ℝ) < #F := lt_of_lt_of_le (by positivity) big; exact_mod_cast this
    obtain ⟨m0', -⟩ := card_pos.mp Fp
    haveI : Nonempty A := ⟨m0'.1⟩
    haveI : Nonempty X := ⟨m0'.2.2⟩
    obtain ⟨m0, m1, J, ha, hx, hb⟩ := second2 hB hl
    have la : ∀ i, 0 < lf2 l0 l1 (C.a i) := fun i => hl (.inl i)
    have lb : ∀ i, 0 < lf2 l0 l1 (C.b i) := fun i => hl (.inr (.inl i))
    have lx : ∀ i, 0 < lf2 l0 l1 (C.x i) := fun i => hl (.inr (.inr i))
    -- the three numbers
    have hf3 : ∀ m ∈ F, lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) - lf2 m0 m1 (C.a m.1) / lf2 l0 l1 (C.a m.1) ≤ lf2 m0 m1 (C.b m.2.1) / lf2 l0 l1 (C.b m.2.1) - lf2 m0 m1 (C.x m.2.2) / lf2 l0 l1 (C.x m.2.2) := fun m hm => by
      have h := hh m hm
      unfold Half at h
      have e : ∀ u v : E5, 0 < lf2 l0 l1 u → 0 < lf2 l0 l1 v → lf2 m0 m1 v / lf2 l0 l1 v - lf2 m0 m1 u / lf2 l0 l1 u = (l0 * m1 - l1 * m0) * d2 u v / (lf2 l0 l1 v * lf2 l0 l1 u) := fun u v hu hv => by
        rw [div_sub_div _ _ hv.ne' hu.ne']; congr 1; unfold lf2 d2; ring
      rw [e _ _ (la _) (lx _), e _ _ (lx _) (lb _), div_le_div_iff₀ (mul_pos (lx _) (la _)) (mul_pos (lb _) (lx _))]
      have := mul_le_mul_of_nonneg_left h (mul_pos J (lx m.2.2)).le
      linarith
    -- normal vectors
    let na : A → Fin 5 → ℝ := fun i => (1 / lf2 l0 l1 (C.a i)) • Nn l0 l1 m0 m1 (C.a i)
    let nb : B → Fin 5 → ℝ := fun i => (1 / lf2 m0 m1 (C.b i)) • Nn l0 l1 m0 m1 (C.b i)
    let nx : X → Fin 5 → ℝ := fun i => (1 / lf2 l0 l1 (C.x i)) • Nn l0 l1 m0 m1 (C.x i)
    have na1 : ∀ i, na i 1 = lf2 m0 m1 (C.a i) / lf2 l0 l1 (C.a i) := fun i => by show 1 / lf2 l0 l1 (C.a i) * lf2 m0 m1 (C.a i) = _; ring
    have nx1 : ∀ i, nx i 1 = lf2 m0 m1 (C.x i) / lf2 l0 l1 (C.x i) := fun i => by show 1 / lf2 l0 l1 (C.x i) * lf2 m0 m1 (C.x i) = _; ring
    have nb0 : ∀ i, nb i 0 = lf2 l0 l1 (C.b i) / lf2 m0 m1 (C.b i) := fun i => by show 1 / lf2 m0 m1 (C.b i) * lf2 l0 l1 (C.b i) = _; ring
    have pa := fun i => one_div_pos.mpr (la i); have pb := fun i => one_div_pos.mpr (hb i); have px := fun i => one_div_pos.mpr (lx i)
    obtain ⟨G1, G2⟩ := hG
    have g1 : ∀ (i i' j : A ⊕ B ⊕ X) (r s t : ℝ), i ≠ i' → grp i = grp i' → grp j ≠ grp i → 0 < r → 0 < s → 0 < t →
        dd 2 (r • Nn l0 l1 m0 m1 (C.pt i)) (s • Nn l0 l1 m0 m1 (C.pt i')) (t • Nn l0 l1 m0 m1 (C.pt j)) ≠ 0 := fun i i' j r s t h1 h2 h3 hr hs ht => by
      rw [(dd_N _ _ _ _ _ _ _ _ _ _).1]
      exact mul_ne_zero (by positivity) (G1 i i' j h1 h2 h3)
    have g2 : ∀ (i i' j k k' m : A ⊕ B ⊕ X) (r s t r' s' t' : ℝ), i ≠ i' → grp i = grp i' → grp j ≠ grp i → k ≠ k' → grp k = grp k' → grp k = grp j → grp m = grp i → 0 < r → 0 < s → 0 < t → 0 < r' → 0 < s' → 0 < t' →
        dd 2 (r • Nn l0 l1 m0 m1 (C.pt i)) (s • Nn l0 l1 m0 m1 (C.pt i')) (t • Nn l0 l1 m0 m1 (C.pt j)) * dd 3 (r' • Nn l0 l1 m0 m1 (C.pt k)) (s' • Nn l0 l1 m0 m1 (C.pt k')) (t' • Nn l0 l1 m0 m1 (C.pt m)) ≠
        dd 3 (r • Nn l0 l1 m0 m1 (C.pt i)) (s • Nn l0 l1 m0 m1 (C.pt i')) (t • Nn l0 l1 m0 m1 (C.pt j)) * dd 2 (r' • Nn l0 l1 m0 m1 (C.pt k)) (s' • Nn l0 l1 m0 m1 (C.pt k')) (t' • Nn l0 l1 m0 m1 (C.pt m)) :=
      fun i i' j k k' m r s t r' s' t' h1 h2 h3 h4 h5 h6 h7 hr hs ht hr' hs' ht' h => by
        rw [(dd_N _ _ _ _ _ _ _ _ _ _).1, (dd_N _ _ _ _ _ _ _ _ _ _).2, (dd_N _ _ _ _ _ _ _ _ _ _).1, (dd_N _ _ _ _ _ _ _ _ _ _).2] at h
        refine G2 i i' j k k' m h1 h2 h3 h4 h5 h6 h7 ?_
        have p : r * s * t * (l0 * m1 - l1 * m0) * (r' * s' * t' * (l0 * m1 - l1 * m0)) ≠ 0 := by positivity
        refine mul_left_cancel₀ p ?_
        simp only [dq]; linear_combination h
    refine ⟨{ n := n
              A := A
              B := B
              X := X
              F := F
              cA := am.1
              cB := am.2.1
              cX := am.2.2
              ab := fun m hm m' hm' h h' => by_contra fun ne => (hF.2 m hm m' hm' ne).1 ⟨h, h'⟩
              ax := fun m hm m' hm' h h' => by_contra fun ne => (hF.2 m hm m' hm' ne).2.1 ⟨h, h'⟩
              bx := fun m hm m' hm' h h' => by_contra fun ne => (hF.2 m hm m' hm' ne).2.2 ⟨h, h'⟩
              na := na
              nb := nb
              nx := nx
              a0 := fun i => one_div_mul_cancel (la i).ne'
              a1 := fun i => by rw [na1]; exact div_neg_of_neg_of_pos (ha i) (la i)
              x0 := fun i => one_div_mul_cancel (lx i).ne'
              x1 := fun i => by rw [nx1]; exact div_pos (hx i) (lx i)
              b1 := fun i => one_div_mul_cancel (hb i).ne'
              b0 := fun i => by rw [nb0]; exact div_pos (lb i) (hb i)
              half := fun m hm => by rw [nx1, na1, nb0, one_div_div]; exact hf3 m hm
              cut := fun v S hS h => by
                refine le_trans ?_ (one_cut cl up hQ am hF (bk2 l0 l1 m0 m1 v))
                refine Nat.cast_le.mpr (card_le_card fun m hm => mem_filter.mpr ⟨hS hm, ?_⟩)
                obtain ⟨h1, h2, h3⟩ := h m hm
                simp only [na, nb, nx, bk_ap] at h1 h2 h3
                exact ⟨(pos_iff_pos_of_mul_pos h1).mp (pa _), (pos_iff_pos_of_mul_pos h2).mp (pb _), by by_contra hc'; push Not at hc'; have := mul_nonneg (px m.2.2).le hc'; linarith⟩
              big := big
              kn := by omega
              np := np
              sz := fun i i1 ik D hD S hS h => by
                have h0 : N i ≤ ∑ i ∈ range (k + 1), N i := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le ik))
                refine hN i Q cl up n (by omega) A B X C S l0 l1 m0 m1 D i1 am hQ (hF.mono hS) hD hl J ha hx hb fun m hm => ?_
                have := h m hm; rw [nx1, na1] at this
                exact ⟨hf3 m (hS hm), this⟩
              g1a := fun i i' j h => g1 (.inl i) (.inl i') (.inr (.inl j)) _ _ _ (fun e => h (Sum.inl.inj e)) rfl (by simp [grp]) (pa _) (pa _) (pb _)
              g2a := fun i i' j k k' m h h' => g2 (.inl i) (.inl i') (.inr (.inl j)) (.inr (.inl k)) (.inr (.inl k')) (.inl m) _ _ _ _ _ _ (fun e => h (Sum.inl.inj e)) rfl (by simp [grp]) (fun e => h' (Sum.inl.inj (Sum.inr.inj e))) rfl rfl rfl
                (pa _) (pa _) (pb _) (pb _) (pb _) (pa _)
              g1x := fun i i' j h => g1 (.inr (.inr i)) (.inr (.inr i')) (.inr (.inl j)) _ _ _ (fun e => h (Sum.inr.inj (Sum.inr.inj e))) rfl (by simp [grp]) (px _) (px _) (pb _)
              g2x := fun i i' j k k' m h h' => g2 (.inr (.inr i)) (.inr (.inr i')) (.inr (.inl j)) (.inr (.inl k)) (.inr (.inl k')) (.inr (.inr m)) _ _ _ _ _ _ (fun e => h (Sum.inr.inj (Sum.inr.inj e))) rfl (by simp [grp]) (fun e => h' (Sum.inl.inj (Sum.inr.inj e))) rfl rfl rfl
                (px _) (px _) (pb _) (pb _) (pb _) (px _) }⟩
  exact no_fn hf c0 fun k => (ex k).some

/-! ### `a` and `b` exchanged -/
/-- the coordinates 0 and 1 exchanged -/
noncomputable def xc : E5 →ₗ[ℝ] E5 where
  toFun v := WithLp.toLp 2 ![v 1, v 0, v 2, v 3, v 4]
  map_add' u v := by ext l; fin_cases l <;> rfl
  map_smul' r u := by ext l; fin_cases l <;> rfl
lemma xc_ap (v : E5) (l) : xc v l = ![v 1, v 0, v 2, v 3, v 4] l := rfl
lemma xc_xc (v : E5) : xc (xc v) = v := by ext l; fin_cases l <;> rfl
noncomputable def Vec.sw (C : Vec A B X) : Vec B A X := ⟨fun j => xc (C.b j), fun i => xc (C.a i), fun k => xc (C.x k)⟩
lemma sw_sw (C : Vec A B X) : C.sw.sw = C := by simp only [Vec.sw, xc_xc]
def e3 : A × B × X ↪ B × A × X := ⟨fun m => (m.2.1, m.1, m.2.2), fun m m' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)⟩

lemma Both.sw {C : Vec A B X} (h : C.Both) : C.sw.Both := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h1, fun i j => by have := h3 j i; show 0 < 1 - C.b i 0 * C.a j 1; linarith, fun i k => h5 i k, fun j k => h4 j k⟩
lemma Fam.sw {C : Vec A B X} {F : Finset (A × B × X)} (h : C.Family F) : C.sw.Family (F.map e3) := by
  refine ⟨fun m hm => ?_, fun m hm m' hm' ne => ?_⟩
  · obtain ⟨m', h1, rfl⟩ := mem_map.mp hm
    obtain ⟨y, y1, y2, y3, p1, p2, p3⟩ := h.1 m' h1
    refine ⟨y ∘ₗ xc, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> simp only [LinearMap.comp_apply, Vec.sw, xc_xc]
    exacts [y2, y1, y3, p2 i hi, p1 i hi, p3 i hi]
  · obtain ⟨u, h1, rfl⟩ := mem_map.mp hm; obtain ⟨v, h2, rfl⟩ := mem_map.mp hm'
    obtain ⟨q1, q2, q3⟩ := h.2 u h1 v h2 fun e => ne (by rw [e])
    exact ⟨fun h => q1 ⟨h.2, h.1⟩, q3, q2⟩

/-- the class with `a` and `b` exchanged -/
def Class.sw (Q : Class) : Class := fun n A B X C => Q n B A X C.sw
lemma Class.Closed.sw {Q : Class} (h : Q.Closed) : Q.sw.Closed := fun n A B X C hC p q r => h n B A X C.sw hC q p r
lemma Class.UP.sw {Q : Class} {f : ℕ → ℝ} (h : Q.UP f) : Q.sw.UP f := fun n A B X _ _ _ C hC hn ⟨E, e1, e2, e3'⟩ F hF => by
  have := h n B A X C.sw hC ⟨hn.2.1, hn.1, hn.2.2⟩ ⟨E ∘ₗ xc, fun i => by simpa only [LinearMap.comp_apply, Vec.sw, xc_xc] using e2 i, fun i => by simpa only [LinearMap.comp_apply, Vec.sw, xc_xc] using e1 i,
    fun i => by simpa only [LinearMap.comp_apply, Vec.sw, xc_xc] using e3' i⟩ _ (Fam.sw hF)
  rwa [card_map] at this

/-- the indices exchanged -/
def ix3 : B ⊕ A ⊕ X → A ⊕ B ⊕ X := Sum.elim (fun j => .inr (.inl j)) (Sum.elim (fun i => .inl i) fun k => .inr (.inr k))
lemma ix3_inj : Function.Injective (ix3 (A := A) (B := B) (X := X)) := by
  rintro (i | i | i) (j | j | j) h <;> simp_all [ix3]
lemma ix3_grp (i j : B ⊕ A ⊕ X) : grp (ix3 i) = grp (ix3 j) ↔ grp i = grp j := by
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [ix3, grp]
lemma sw_pt (C : Vec A B X) (i) : C.sw.pt i = xc (C.pt (ix3 i)) := by rcases i with i | i | i <;> rfl
lemma Gnr.sw {C : Vec A B X} (h : Gnr C) : Gnr C.sw := by
  obtain ⟨h1, h2⟩ := h
  have e2 : ∀ i j k, dq (fun i => C.sw.pt i 0) (fun i => C.sw.pt i 1) (fun i => C.sw.pt i 2) i j k = - dq (fun i => C.pt i 0) (fun i => C.pt i 1) (fun i => C.pt i 2) (ix3 i) (ix3 j) (ix3 k) := fun i j k => by
    simp only [dq, sw_pt, xc_ap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have e3 : ∀ i j k, dq (fun i => C.sw.pt i 0) (fun i => C.sw.pt i 1) (fun i => C.sw.pt i 3) i j k = - dq (fun i => C.pt i 0) (fun i => C.pt i 1) (fun i => C.pt i 3) (ix3 i) (ix3 j) (ix3 k) := fun i j k => by
    simp only [dq, sw_pt, xc_ap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  refine ⟨fun i i' j a b c => ?_, fun i i' j k k' m a b c d e f g => ?_⟩
  · rw [e2]; exact neg_ne_zero.mpr (h1 _ _ _ (fun h => a (ix3_inj h)) ((ix3_grp _ _).mpr b) fun h => c ((ix3_grp _ _).mp h))
  · rw [e2, e2, e3, e3, neg_mul_neg, neg_mul_neg]
    exact h2 _ _ _ _ _ _ (fun h => a (ix3_inj h)) ((ix3_grp _ _).mpr b) (fun h => c ((ix3_grp _ _).mp h)) (fun h => d (ix3_inj h)) ((ix3_grp _ _).mpr e) ((ix3_grp _ _).mpr f) ((ix3_grp _ _).mpr g)
lemma lf_xc (l0 l1 : ℝ) (v : E5) : lf2 l1 l0 (xc v) = lf2 l0 l1 v := by show l1 * v 1 + l0 * v 0 = _; unfold lf2; ring
lemma d2_xc (u v : E5) : d2 (xc u) (xc v) = d2 v u := by show u 1 * v 0 - u 0 * v 1 = _; unfold d2; ring

/-- a positive form -/
lemma posform [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {C : Vec A B X} (h : C.Both) : ∃ l0 l1 : ℝ, Pos l0 l1 C := by
  classical
  obtain ⟨i0, -, hi⟩ := exists_min_image (univ : Finset A) (fun i => C.a i 1) univ_nonempty
  obtain ⟨j0, -, hj⟩ := exists_min_image (univ : Finset B) (fun i => C.b i 0) univ_nonempty
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨1 - C.a i0 1, 1 - C.b j0 0, fun i => ?_⟩
  rcases i with i | i | i
  · have := hi i (mem_univ _); have := h3 i j0
    show 0 < (1 - C.a i0 1) * C.a i 0 + (1 - C.b j0 0) * C.a i 1
    rw [h1]; linarith
  · have := hj i (mem_univ _); have := h3 i0 i
    show 0 < (1 - C.a i0 1) * C.b i 0 + (1 - C.b j0 0) * C.b i 1
    rw [h2]; linarith
  · have := h4 i0 i; have := h5 j0 i
    show 0 < (1 - C.a i0 1) * C.x i 0 + (1 - C.b j0 0) * C.x i 1
    linarith

/-- **in general position** -/
theorem gen2 {f : ℕ → ℝ} (hf : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) {c : ℝ} (c0 : 0 < c) : ∃ n0 : ℕ, ∀ Q : Class, Q.Closed → Q.UP f → ∀ n ≥ n0,
    ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (F : Finset (A × B × X)), AtMost n A B X → Q n A B X C → C.Both → Gnr C → C.Family F → (#F : ℝ) ≤ c * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨n0, h0⟩ := gen1 hf (half_pos c0)
  refine ⟨n0, fun Q cl up n hn A B X _ _ _ C F am hQ hB hG hF => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨m0, -⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  haveI : Nonempty A := ⟨m0.1⟩
  haveI : Nonempty B := ⟨m0.2.1⟩
  obtain ⟨l0, l1, hl⟩ := posform hB
  have p1 := h0 Q cl up n hn A B X C (F.filter fun m => Half l0 l1 C m) l0 l1 am hQ hB hG hl (hF.mono (filter_subset _ _)) fun m hm => (mem_filter.mp hm).2
  have p2 := h0 Q.sw cl.sw up.sw n hn B A X C.sw ((F.filter fun m => ¬ Half l0 l1 C m).map e3) l1 l0 ⟨am.2.1, am.1, am.2.2⟩ (by show Q n A B X C.sw.sw; rwa [sw_sw]) (Both.sw hB) hG.sw
    (fun i => by rw [sw_pt, lf_xc]; exact hl _) (Fam.sw (hF.mono (filter_subset _ _))) fun m hm => by
      obtain ⟨m', h1, rfl⟩ := mem_map.mp hm
      have h2 := (mem_filter.mp h1).2
      show d2 (xc (C.b m'.2.1)) (xc (C.x m'.2.2)) * lf2 l1 l0 (xc (C.a m'.1)) ≤ d2 (xc (C.x m'.2.2)) (xc (C.a m'.1)) * lf2 l1 l0 (xc (C.b m'.2.1))
      rw [d2_xc, d2_xc, lf_xc, lf_xc]; exact (not_le.mp h2).le
  rw [card_map] at p2
  have := card_filter_add_card_filter_not (s := F) (fun m => Half l0 l1 C m)
  have : (#F : ℝ) = #(F.filter fun m => Half l0 l1 C m) + #(F.filter fun m => ¬ Half l0 l1 C m) := by exact_mod_cast this.symm
  rw [this]; linarith

/-- **THE GENERAL THEOREM**: a class with both sides bent, closed under deletion and under changes of the coordinates 2 and 3, with (UP) and `f n = o(n²)`: every
family has at most `ε n²` members for large `n`; `n0` depends on `f` and `ε` only -/
theorem gen {f : ℕ → ℝ} (hf : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, f n ≤ ε * (n : ℝ) ^ 2) {c : ℝ} (c0 : 0 < c) : ∃ n0 : ℕ, ∀ Q : Class, Q.Closed → Q.UP f →
    (∀ (n : ℕ) (A B X : Type) (C : Vec A B X), Q n A B X C → C.Both ∧ ∀ w, Q n A B X (C.mv w)) → ∀ n ≥ n0,
    ∀ (A B X : Type) [Fintype A] [Fintype B] [Fintype X] (C : Vec A B X) (F : Finset (A × B × X)), AtMost n A B X → Q n A B X C → C.Family F → (#F : ℝ) ≤ c * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨n0, h0⟩ := gen2 hf (half_pos c0)
  obtain ⟨n1, h1⟩ := exists_nat_gt (2 / c)
  refine ⟨max n0 n1, fun Q cl up inv n hn A B X _ _ _ C F am hQ hF => ?_⟩
  obtain ⟨hB, hmv⟩ := inv n A B X C hQ
  obtain ⟨F1, sF, cF, ind⟩ := dep_few hB hF
  have ev : ∀ᶠ w in 𝓝 (0 : (A ⊕ B ⊕ X → ℝ) × (A ⊕ B ⊕ X → ℝ)), ∀ m : {m // m ∈ F1}, (C.mv w).Member m.1 := eventually_all.mpr fun m => survive hB (hF.1 m.1 (sF m.2)) (ind m.1 m.2)
  obtain ⟨w, hw, hG⟩ := general hB ev
  have p := h0 Q cl up n ((le_max_left _ _).trans hn) A B X (C.mv w) F1 am (hmv w) (Both.mv hB w) hG ⟨fun m hm => hw ⟨m, hm⟩, (hF.mono sF).2⟩
  have q : (#F : ℝ) ≤ #F1 + n := by exact_mod_cast cF.trans (Nat.add_le_add_left am.2.2 _)
  have r : 2 / c < n := h1.trans_le (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [div_lt_iff₀ c0] at r
  have n0' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith
end Shapes.Bend
