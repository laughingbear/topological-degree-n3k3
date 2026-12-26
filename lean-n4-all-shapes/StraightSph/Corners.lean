import StraightSph.Cx2

/-!
# The corners of the complex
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

end Straight
