import StraightSph.Cx2

/-!
# P822, section 6: the corners of the complex, the members, Theorem 1
-/
open Finset TwoPolygons

namespace Straight
namespace Par
variable (S : Par)

lemma A_inj {i i' : ℤ} (h : S.A i = S.A i') : i = i' := by
  have := congrFun h 3
  simp only [A] at this
  have := zpow_right_injective₀ S.q0 (by linarith [S.q16] : S.q ≠ 1) (by simpa using this)
  omega
lemma P_inj {j j' : ℕ} (h : S.P j = S.P j') : j = j' := by unfold P at h; exact_mod_cast (by linarith : (j : ℝ) = j')
lemma B_inj {j j' : ℕ} (h : S.B j = S.B j') : j = j' := S.P_inj (by simpa [B] using congrFun h 1)
lemma C_inj {j j' : ℕ} (h : S.C j = S.C j') : j = j' := S.P_inj (by simpa [C] using congrFun h 1)
lemma A_ne_B (i : ℤ) (j : ℕ) : S.A i ≠ S.B j := fun h => by simpa [A, B] using congrFun h 0
lemma A_ne_C (i : ℤ) (j : ℕ) : S.A i ≠ S.C j := fun h => by simpa [A, C] using congrFun h 0
lemma B_ne_C (j k : ℕ) : S.B j ≠ S.C k := fun h => by
  have := congrFun h 1; simp [B, C] at this; linarith [S.P2 j, S.P2 k]
lemma o_ne_A (i : ℤ) : S.o ≠ S.A i := fun h => by simpa [A, o] using congrFun h 0
lemma o_ne_B (j : ℕ) : S.o ≠ S.B j := fun h => by have := congrFun h 0; simp [B, o] at this; linarith
lemma o_ne_C (j : ℕ) : S.o ≠ S.C j := fun h => by have := congrFun h 0; simp [C, o] at this; linarith

/-- the corner set for a set `I` of stripe numbers -/
noncomputable def W (I : Finset ℤ) : Finset V4 := insert S.o (I.image S.A ∪ (range (S.n + 1)).image S.B ∪ (range (S.n + 1)).image S.C)

lemma card_W (I : Finset ℤ) : (S.W I).card = 1 + I.card + 2 * (S.n + 1) := by
  have d1 : Disjoint (I.image S.A) ((range (S.n + 1)).image S.B) := by
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; obtain ⟨j, _, e⟩ := mem_image.mp hx'; exact S.A_ne_B i j e.symm
  have d2 : Disjoint (I.image S.A ∪ (range (S.n + 1)).image S.B) ((range (S.n + 1)).image S.C) := by
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨j, _, e⟩ := mem_image.mp hx'
    rcases mem_union.mp hx with hx | hx <;> obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exacts [S.A_ne_C i j e.symm, S.B_ne_C i j e.symm]
  have d3 : S.o ∉ I.image S.A ∪ (range (S.n + 1)).image S.B ∪ (range (S.n + 1)).image S.C := by
    simp only [mem_union, mem_image, not_or, not_exists, not_and]
    exact ⟨⟨fun i _ e => S.o_ne_A i e.symm, fun i _ e => S.o_ne_B i e.symm⟩, fun i _ e => S.o_ne_C i e.symm⟩
  unfold W
  rw [card_insert_of_notMem d3, card_union_of_disjoint d2, card_union_of_disjoint d1, card_image_of_injective _ fun _ _ h => S.A_inj h,
    card_image_of_injective _ fun _ _ h => S.B_inj h, card_image_of_injective _ fun _ _ h => S.C_inj h, card_range]
  ring
end Par

namespace Rule
variable {S : Par} (R : Rule S)

lemma mem_cx {T : Finset V4} : T ∈ R.cx ↔ ∃ t ∈ R.K, T = t.cs := by
  classical
  unfold cx
  simp only [mem_image, Multiset.mem_toFinset, eq_comm]
lemma T_sub {t : T4} (h : t ∈ R.T) : t.cs ∈ R.cx := R.mem_cx.mpr ⟨t, Multiset.mem_add.mpr (Or.inl h), rfl⟩
lemma G_sub {g : T3} (h : g ∈ R.G) : (cap S g).cs ∈ R.cx := R.mem_cx.mpr ⟨_, Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h)), rfl⟩

lemma left_mem {j : ℕ} (hj : j < S.n) : (S.B (j + 1), S.B j, S.C 0) ∈ R.G := by
  unfold G; simp only [Multiset.mem_add]
  exact Or.inl (Or.inl (Or.inl (Multiset.mem_sum.mpr ⟨j, mem_range.mpr hj, by simp⟩)))
lemma bot_mem {k : ℕ} (hk : k < S.n) : (S.C k, S.B 0, S.C (k + 1)) ∈ R.G := by
  unfold G; simp only [Multiset.mem_add]
  exact Or.inl (Or.inl (Or.inr (Multiset.mem_sum.mpr ⟨k, mem_range.mpr hk, by simp⟩)))
lemma right_mem {j : ℕ} (hj : j < S.n) (h : R.nr j) (h' : ¬ R.pv j) : (S.A (R.st j (S.n - 1)), S.C S.n, S.B j) ∈ R.G := by
  unfold G; simp only [Multiset.mem_add]
  refine Or.inl (Or.inr (Multiset.mem_sum.mpr ⟨j, mem_range.mpr hj, ?_⟩))
  unfold gR; rw [ite_eq_left h, ite_eq_right h']
  exact Multiset.mem_add.mpr (Or.inr (by simp))

/-- **the corners of the complex** -/
theorem corners_eq (I : Finset ℤ) (h1 : ∀ j < S.n, ∀ k < S.n, R.st j k ∈ I) (h2 : ∀ i ∈ I, (∃ j < S.n, R.st j 0 = i) ∨ ∃ k < S.n, R.st 0 k = i) : corners R.cx = S.W I := by
  classical
  have hn := S.hn
  have mA : ∀ {i}, i ∈ I → S.A i ∈ S.W I := fun h => by simp only [Par.W, mem_insert, mem_union]; exact Or.inr (Or.inl (Or.inl (mem_image_of_mem _ h)))
  have mB : ∀ {j}, j ≤ S.n → S.B j ∈ S.W I := fun h => by simp only [Par.W, mem_insert, mem_union]; exact Or.inr (Or.inl (Or.inr (mem_image_of_mem _ (mem_range.mpr (by omega)))))
  have mC : ∀ {j}, j ≤ S.n → S.C j ∈ S.W I := fun h => by simp only [Par.W, mem_insert, mem_union]; exact Or.inr (Or.inr (mem_image_of_mem _ (mem_range.mpr (by omega))))
  have mo : S.o ∈ S.W I := mem_insert_self _ _
  have up : ∀ {T : Finset V4} {x : V4}, T ∈ R.cx → x ∈ T → x ∈ corners R.cx := fun h h' => mem_biUnion.mpr ⟨_, h, h'⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨T, hT, hx⟩ := mem_biUnion.mp hx
    obtain ⟨t, ht, rfl⟩ := R.mem_cx.mp hT
    change x ∈ t.cs at hx
    rcases Multiset.mem_add.mp ht with h | h
    · obtain ⟨j, hj, k, hk, h⟩ := R.mem_T.mp h
      have a := mA (h1 j hj k hk)
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [T4.cs, mem_insert, mem_singleton] at hx <;>
        rcases hx with rfl | rfl | rfl | rfl <;> first | exact a | exact mB (by omega) | exact mC (by omega)
    · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp h
      simp only [cap, T4.cs, mem_insert, mem_singleton] at hx
      rcases hx with rfl | hx
      · exact mo
      have a := fun j (hj : j < S.n) => mA (h1 j hj (S.n - 1) (by omega))
      have b := fun k (hk : k < S.n) => mA (h1 (S.n - 1) (by omega) k hk)
      rcases R.mem_G hg with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, _, rfl | rfl | ⟨_, rfl⟩⟩ | ⟨j, hj, _, rfl | rfl | rfl⟩ <;>
        rcases hx with rfl | rfl | rfl <;> first | exact mB (by omega) | exact mC (by omega) | exact a j hj | exact b j hj
  · intro x hx
    simp only [Par.W, mem_insert, mem_union] at hx
    rcases hx with rfl | (hx | hx) | hx
    · exact up (R.G_sub (R.left_mem (show 0 < S.n by omega))) (by simp [cap, T4.cs])
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rcases h2 i hi with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
      · exact up (R.T_sub (R.mem_T.mpr ⟨j, hj, 0, by omega, Or.inl ⟨Or.inl rfl, rfl⟩⟩)) (by simp [T4.cs])
      · exact up (R.T_sub (R.mem_T.mpr ⟨0, by omega, k, hk, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))⟩)) (by simp [T4.cs])
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hj := mem_range.mp hj
      rcases j with _ | j
      · exact up (R.G_sub (R.left_mem (show 0 < S.n by omega))) (by simp [cap, T4.cs])
      · exact up (R.G_sub (R.left_mem (show j < S.n by omega))) (by simp [cap, T4.cs])
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hj := mem_range.mp hj
      rcases j with _ | j
      · exact up (R.G_sub (R.bot_mem (show 0 < S.n by omega))) (by simp [cap, T4.cs])
      · exact up (R.G_sub (R.bot_mem (show j < S.n by omega))) (by simp [cap, T4.cs])
end Rule

/-! ## Rule 2 -/

/-- **Rule 2 of the page**: stripe number `2 ⌊e/2⌋`, `e = j - k` -/
def rule2 (S : Par) : Rule S where
  st j k := 2 * (((j : ℤ) - k) / 2)
  h1 j k _ _ := by push_cast; omega
  h2 j k _ _ := by push_cast; omega
  h3 j _ := by push_cast; omega
  h4 k _ := by push_cast; omega
  h5 j _ h := by have := S.hn; push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)] at h; omega
  h6 k _ := by have := S.hn; push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)]; omega
  h7 j k _ _ := by omega

/-- the stripe numbers that occur -/
def I2 (n : ℕ) : Finset ℤ := (Icc (-((n / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).image fun x => 2 * x

lemma card_I2 {n : ℕ} (hn : 1 ≤ n) : (I2 n).card = n := by
  unfold I2
  rw [card_image_of_injective _ fun a b h => by simpa using h, Int.card_Icc]
  omega

lemma corners2 (S : Par) : corners (rule2 S).cx = S.W (I2 S.n) := by
  have hn := S.hn
  refine (rule2 S).corners_eq _ ?_ ?_
  · intro j hj k hk
    exact mem_image.mpr ⟨((j : ℤ) - k) / 2, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨h1, h2⟩ := mem_Icc.mp hx
    by_cases h0 : 0 ≤ x
    · obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact Or.inl ⟨2 * y, by omega, by simp [rule2]⟩
    · right
      by_cases h : -(2 * x) < S.n
      · refine ⟨(-(2 * x)).toNat, by omega, ?_⟩
        change 2 * ((((0 : ℕ) : ℤ) - (((-(2 * x)).toNat : ℕ) : ℤ)) / 2) = 2 * x
        omega
      · refine ⟨S.n - 1, by omega, ?_⟩
        change 2 * ((((0 : ℕ) : ℤ) - ((S.n - 1 : ℕ) : ℤ)) / 2) = 2 * x
        omega

/-! ## The members -/

/-- the triangle `A_(j-k) B_j C_k` -/
noncomputable def mbr (S : Par) (x : ℕ × ℕ) : Finset V4 := {S.A ((x.1 : ℤ) - x.2), S.B x.1, S.C x.2}

/-- the labels: `j - k` even, without `(m, 1)` of the page if that is one of them -/
def lab (n : ℕ) : Finset (ℕ × ℕ) := ((range (n + 1) ×ˢ range (n + 1)).filter fun x => x.2 % 2 = x.1 % 2).erase (n, 0)

lemma mbr_card (S : Par) (x : ℕ × ℕ) : (mbr S x).card = 3 := by
  unfold mbr
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simpa using S.B_ne_C _ _
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨S.A_ne_B _ _, S.A_ne_C _ _⟩

/-- two members have at most one common corner -/
lemma mbr_inter (S : Par) {x y : ℕ × ℕ} (h : x ≠ y) : (mbr S x ∩ mbr S y).card ≤ 1 := by
  classical
  obtain ⟨j, k⟩ := x; obtain ⟨j', k'⟩ := y
  have key : ∀ v ∈ mbr S (j, k) ∩ mbr S (j', k'), (v = S.A ((j : ℤ) - k) ∧ (j : ℤ) - k = (j' : ℤ) - k') ∨ (v = S.B j ∧ j = j') ∨ (v = S.C k ∧ k = k') := by
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
    simp only [mbr, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with e | e | e
    · exact Or.inl ⟨rfl, S.A_inj e⟩
    · exact absurd e (S.A_ne_B _ _)
    · exact absurd e (S.A_ne_C _ _)
    · exact absurd e.symm (S.A_ne_B _ _)
    · exact Or.inr (Or.inl ⟨rfl, S.B_inj e⟩)
    · exact absurd e (S.B_ne_C _ _)
    · exact absurd e.symm (S.A_ne_C _ _)
    · exact absurd e.symm (S.B_ne_C _ _)
    · exact Or.inr (Or.inr ⟨rfl, S.C_inj e⟩)
  rw [card_le_one]
  intro u hu v hv
  rcases key u hu with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;> rcases key v hv with ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ <;>
    first | rfl | (exfalso; apply h; ext <;> dsimp only <;> omega)

lemma mbr_inj (S : Par) : Function.Injective (mbr S) := by
  intro x y h
  by_contra hne
  have := mbr_inter S hne
  rw [h, Finset.inter_self, mbr_card] at this; omega

lemma card_lab {n : ℕ} (hn : 2 ≤ n) : (lab n).card = (n + 1) ^ 2 / 2 := by
  have row : ∀ N j : ℕ, ((range N).filter fun k => k % 2 = j % 2).card = (N + 1 - j % 2) / 2 := by
    intro N j
    induction N with
    | zero => simp; omega
    | succ N ih =>
      rw [range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp), ih]; omega
      · rw [ih]; omega
  have all : ((range (n + 1) ×ˢ range (n + 1)).filter fun x : ℕ × ℕ => x.2 % 2 = x.1 % 2).card = ∑ j ∈ range (n + 1), (n + 1 + 1 - j % 2) / 2 := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun j _ => ?_
    rw [← row, card_filter]
  have tot : ∀ N : ℕ, ∑ j ∈ range N, (n + 1 + 1 - j % 2) / 2 = (N + 1) / 2 * ((n + 2) / 2) + N / 2 * ((n + 1) / 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      rcases Nat.even_or_odd' N with ⟨a, rfl | rfl⟩
      · have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
        have e2 : (2 * a + 1) / 2 = a := by omega
        have e3 : 2 * a / 2 = a := by omega
        have e4 : (n + 1 + 1 - 2 * a % 2) / 2 = (n + 2) / 2 := by omega
        rw [e1, e2, e3, e4]; ring
      · have e1 : (2 * a + 1 + 1 + 1) / 2 = a + 1 := by omega
        have e2 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
        have e3 : (2 * a + 1) / 2 = a := by omega
        have e4 : (n + 1 + 1 - (2 * a + 1) % 2) / 2 = (n + 1) / 2 := by omega
        rw [e1, e2, e3, e4]; ring
  unfold lab
  rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩
  · rw [card_erase_of_mem (by simp), all, tot]
    have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
    have e2 : (2 * a + 1) / 2 = a := by omega
    have e3 : (2 * a + 2) / 2 = a + 1 := by omega
    have e4 : (2 * a + 1) ^ 2 / 2 = 2 * a * a + 2 * a := by
      have : (2 * a + 1) ^ 2 = 2 * (2 * a * a + 2 * a) + 1 := by ring
      omega
    rw [e1, e2, e4]
    have : (a + 1) * (a + 1) + a * a = 2 * a * a + 2 * a + 1 := by ring
    omega
  · rw [erase_eq_of_notMem (by simp), all, tot]
    have e1 : (2 * a + 1 + 1 + 1) / 2 = a + 1 := by omega
    have e2 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
    have e3 : (2 * a + 1 + 2) / 2 = a + 1 := by omega
    have e4 : (2 * a + 1 + 1) ^ 2 / 2 = 2 * (a + 1) * (a + 1) := by
      have : (2 * a + 1 + 1) ^ 2 = 2 * (2 * (a + 1) * (a + 1)) := by ring
      omega
    rw [e1, e2, e4]; ring

/-- **the members are triangles of the complex** -/
lemma mbr_tri (S : Par) {x : ℕ × ℕ} (hx : x ∈ lab S.n) : ∃ T ∈ (rule2 S).cx, mbr S x ⊆ T := by
  classical
  have hn := S.hn
  obtain ⟨j, k⟩ := x
  obtain ⟨hne, hx⟩ := mem_erase.mp hx
  obtain ⟨hx, hp⟩ := mem_filter.mp hx
  obtain ⟨hj, hk⟩ := mem_product.mp hx
  have hj := mem_range.mp hj; have hk := mem_range.mp hk
  dsimp only at hj hk hp
  have stv : ∀ a b : ℕ, (rule2 S).st a b = 2 * (((a : ℤ) - b) / 2) := fun _ _ => rfl
  by_cases h1 : j < S.n ∧ k < S.n
  · -- lower side of the cell `(j, k)`
    refine ⟨_, (rule2 S).T_sub ((rule2 S).mem_T.mpr ⟨j, h1.1, k, h1.2, Or.inr (Or.inr (Or.inl ⟨?_, rfl⟩))⟩), ?_⟩
    · unfold Rule.cD; rw [stv, stv]
      rcases Nat.eq_zero_or_pos j with h | h
      · exact Or.inl h
      · right; push_cast [Nat.cast_sub h]; omega
    · have e : (rule2 S).st j k = (j : ℤ) - k := by rw [stv]; omega
      rw [e]; intro v hv; simp only [mbr, T4.cs, mem_insert, mem_singleton] at hv ⊢; tauto
  · by_cases h2 : 1 ≤ j ∧ 1 ≤ k
    · -- right side of the cell `(j-1, k-1)`
      obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
      refine ⟨_, (rule2 S).T_sub ((rule2 S).mem_T.mpr ⟨a, by omega, b, by omega, Or.inr (Or.inl ⟨?_, rfl⟩)⟩), ?_⟩
      · unfold Rule.cR
        rw [stv, stv]
        by_cases h : b + 1 < S.n
        · exact Or.inl ⟨h, by push_cast; omega⟩
        · refine Or.inr ⟨by omega, ?_⟩
          unfold Rule.nr; rw [stv]
          have : b = S.n - 1 := by omega
          subst this; push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)] at hp ⊢; omega
      · have e : (rule2 S).st a b = ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) := by rw [stv]; push_cast; omega
        rw [e]; intro v hv; simp only [mbr, T4.cs, mem_insert, mem_singleton] at hv ⊢; tauto
    · have hn0 : ¬ (j = S.n ∧ k = 0) := fun q => hne (by rw [q.1, q.2])
      have hj0 : j = 0 := by omega
      have hkn : k = S.n := by omega
      subst hj0; subst hkn
      have e : (rule2 S).st 0 (S.n - 1) = ((0 : ℕ) : ℤ) - (S.n : ℤ) := by rw [stv]; push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)]; omega
      refine ⟨_, (rule2 S).G_sub ((rule2 S).right_mem (j := 0) (by omega) ?_ ?_), ?_⟩
      · unfold Rule.nr; rw [e]; push_cast; omega
      · unfold Rule.pv; omega
      · rw [e]; intro v hv; simp only [mbr, Rule.cap, T4.cs, mem_insert, mem_singleton] at hv ⊢; tauto

/-- **Theorem 1 of P822** -/
theorem theorem1 : Theorem1 := by
  classical
  intro m hm
  let S : Par := ⟨1, m - 1, le_rfl, by omega⟩
  refine ⟨(rule2 S).cx, (lab S.n).image (mbr S), (rule2 S).straight, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [corners2, S.card_W, card_I2 (by change 1 ≤ m - 1; omega)]
    change 1 + (m - 1) + 2 * (m - 1 + 1) = 3 * m; omega
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact ⟨mbr_card S x, mbr_tri S hx⟩
  · intro t ht t' ht' hne
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    obtain ⟨y, _, rfl⟩ := mem_image.mp ht'
    exact mbr_inter S fun e => hne (by rw [e])
  · rw [card_image_of_injective _ (mbr_inj S), card_lab (by change 2 ≤ m - 1; omega)]
    change (m - 1 + 1) ^ 2 / 2 = _
    rw [Nat.sub_add_cancel (by omega)]

end Straight
#print axioms Straight.theorem1
