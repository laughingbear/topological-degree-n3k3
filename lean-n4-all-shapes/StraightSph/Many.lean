import StraightSph.Pad

/-!
# The stripe rule with switches, and the count of Theorem 1
-/
open Finset TwoPolygons

namespace Straight

/-- the free switch cells: number `e ≡ 2 mod 3`, not in the outer rows and columns -/
def Free (n : ℕ) : Finset (ℕ × ℕ) := (Icc 1 (n - 2) ×ˢ Icc 1 (n - 2)).filter fun x => ((x.1 : ℤ) - x.2) % 3 = 2

lemma mem_Free {n j k : ℕ} : (j, k) ∈ Free n ↔ (1 ≤ j ∧ j ≤ n - 2) ∧ (1 ≤ k ∧ k ≤ n - 2) ∧ ((j : ℤ) - k) % 3 = 2 := by
  simp only [Free, mem_filter, mem_product, mem_Icc, and_assoc]

open Classical in
/-- **The stripe rule** with the set `s` of switched cells -/
noncomputable def st3 (s : Finset (ℕ × ℕ)) (j k : ℕ) : ℤ :=
  if ((j : ℤ) - k) % 3 = 2 then (if j = 0 ∨ (j, k) ∈ s then (j : ℤ) - k + 1 else (j : ℤ) - k - 2) else 3 * (((j : ℤ) - k) / 3)

lemma st3_a (s : Finset (ℕ × ℕ)) {j k : ℕ} (h : ((j : ℤ) - k) % 3 ≠ 2) : st3 s j k = 3 * (((j : ℤ) - k) / 3) := ite_eq_right h
lemma st3_b (s : Finset (ℕ × ℕ)) {j k : ℕ} (h : ((j : ℤ) - k) % 3 = 2) (h' : j = 0 ∨ (j, k) ∈ s) : st3 s j k = (j : ℤ) - k + 1 := by
  unfold st3; rw [ite_eq_left h, ite_eq_left h']
lemma st3_c (s : Finset (ℕ × ℕ)) {j k : ℕ} (h : ((j : ℤ) - k) % 3 = 2) (h' : ¬ (j = 0 ∨ (j, k) ∈ s)) : st3 s j k = (j : ℤ) - k - 2 := by
  unfold st3; rw [ite_eq_left h, ite_eq_right h']

/-- the three cases -/
lemma st3_cases (s : Finset (ℕ × ℕ)) (j k : ℕ) : (((j : ℤ) - k) % 3 ≠ 2 ∧ st3 s j k = 3 * (((j : ℤ) - k) / 3)) ∨
    (((j : ℤ) - k) % 3 = 2 ∧ (j = 0 ∨ (j, k) ∈ s) ∧ st3 s j k = (j : ℤ) - k + 1) ∨ (((j : ℤ) - k) % 3 = 2 ∧ j ≠ 0 ∧ (j, k) ∉ s ∧ st3 s j k = (j : ℤ) - k - 2) := by
  by_cases h : ((j : ℤ) - k) % 3 = 2
  · by_cases h' : j = 0 ∨ (j, k) ∈ s
    · exact Or.inr (Or.inl ⟨h, h', st3_b s h h'⟩)
    · have q := h'; rw [not_or] at q
      exact Or.inr (Or.inr ⟨h, q.1, q.2, st3_c s h h'⟩)
  · exact Or.inl ⟨h, st3_a s h⟩

noncomputable def rule3 (S : Par) (s : Finset (ℕ × ℕ)) (hs : s ⊆ Free S.n) : Rule S where
  st := st3 s
  h1 j k _ _ := by
    rcases st3_cases s j k with ⟨a, e⟩ | ⟨a, _, e⟩ | ⟨a, _, _, e⟩ <;> rcases st3_cases s j (k + 1) with ⟨b, f⟩ | ⟨b, _, f⟩ | ⟨b, _, _, f⟩ <;> rw [e, f] <;> push_cast at b ⊢ <;> omega
  h2 j k _ _ := by
    rcases st3_cases s j k with ⟨a, e⟩ | ⟨a, _, e⟩ | ⟨a, _, _, e⟩ <;> rcases st3_cases s (j + 1) k with ⟨b, f⟩ | ⟨b, _, f⟩ | ⟨b, _, _, f⟩ <;> rw [e, f] <;> push_cast at b ⊢ <;> omega
  h3 j _ := by
    rcases st3_cases s j 0 with ⟨a, e⟩ | ⟨a, h, e⟩ | ⟨a, _, _, e⟩ <;> rw [e]
    · push_cast; omega
    · rcases h with h | h
      · subst h; simp at a
      · have := (mem_Free.mp (hs h)).2.1; omega
    · push_cast; omega
  h4 k _ := by
    rcases st3_cases s 0 k with ⟨a, e⟩ | ⟨a, _, e⟩ | ⟨a, h, _, e⟩
    · rw [e]; push_cast at a ⊢; omega
    · rw [e]; push_cast; omega
    · exact absurd rfl h
  h5 j hj h := by
    have hn := S.hn
    rcases st3_cases s j (S.n - 1) with ⟨a, e⟩ | ⟨a, _, e⟩ | ⟨a, h0, _, e⟩ <;> rw [e] at h ⊢ <;> push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)] at a h ⊢
    · omega
    · omega
    · refine ⟨by omega, ?_⟩
      rw [st3_a s (by push_cast [Nat.cast_sub (show 1 ≤ S.n by omega), Nat.cast_sub (show 1 ≤ j by omega)]; omega)]
      push_cast [Nat.cast_sub (show 1 ≤ S.n by omega), Nat.cast_sub (show 1 ≤ j by omega)]; omega
  h6 k _ := by
    have hn := S.hn
    rcases st3_cases s (S.n - 1) k with ⟨a, e⟩ | ⟨a, h, e⟩ | ⟨a, _, _, e⟩ <;> rw [e] <;> push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)] at a ⊢
    · omega
    · rcases h with h | h
      · omega
      · have := (mem_Free.mp (hs h)).1; omega
    · omega
  h7 j k _ _ := by
    rcases st3_cases s j k with ⟨a, e⟩ | ⟨a, _, e⟩ | ⟨a, h, _, e⟩ <;> rw [e] <;> omega

/-- the stripe numbers that occur -/
def I3 (n : ℕ) : Finset ℤ := (Icc (-((n / 3 : ℕ) : ℤ)) (((n - 1) / 3 : ℕ) : ℤ)).image fun x => 3 * x

lemma card_I3 {n : ℕ} (hn : 1 ≤ n) : (I3 n).card = (n - 1) / 3 + n / 3 + 1 := by
  unfold I3
  rw [card_image_of_injective _ fun a b h => by simpa using h, Int.card_Icc]
  omega

/-- **the corners are the same for all choices of switches** -/
lemma corners3 (S : Par) (s : Finset (ℕ × ℕ)) (hs : s ⊆ Free S.n) : corners (rule3 S s hs).cx = S.W (I3 S.n) := by
  have hn := S.hn
  refine (rule3 S s hs).corners_eq _ ?_ ?_
  · intro j hj k hk
    refine mem_image.mpr ⟨st3 s j k / 3, ?_, ?_⟩
    · rw [mem_Icc]
      rcases st3_cases s j k with ⟨a, e⟩ | ⟨a, h, e⟩ | ⟨a, h, _, e⟩ <;> rw [e]
      · omega
      · rcases h with h | h
        · omega
        · have := mem_Free.mp (hs h); omega
      · omega
    · change 3 * (st3 s j k / 3) = st3 s j k
      rcases st3_cases s j k with ⟨a, e⟩ | ⟨a, _, e⟩ | ⟨a, _, _, e⟩ <;> rw [e] <;> omega
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨h1, h2⟩ := mem_Icc.mp hx
    by_cases h0 : 0 ≤ x
    · obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      refine Or.inl ⟨3 * y, by omega, ?_⟩
      change st3 s _ _ = _
      rw [st3_a s (by push_cast; omega)]; push_cast; omega
    · right
      by_cases h : -(3 * x) < S.n
      · refine ⟨(-(3 * x)).toNat, by omega, ?_⟩
        change st3 s _ _ = _
        rw [st3_a s (by push_cast; omega)]; push_cast; omega
      · refine ⟨S.n - 1, by omega, ?_⟩
        change st3 s _ _ = _
        rw [st3_a s (by push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)]; omega)]; push_cast [Nat.cast_sub (show 1 ≤ S.n by omega)]; omega

/-- a switched cell gives the edge `B_j C_(k+1)` -/
lemma edge_yes (S : Par) (s : Finset (ℕ × ℕ)) (hs : s ⊆ Free S.n) {j k : ℕ} (h : (j, k) ∈ s) : ∃ T ∈ (rule3 S s hs).cx, S.B j ∈ T ∧ S.C (k + 1) ∈ T := by
  have hf := mem_Free.mp (hs h)
  have hn := S.hn
  refine ⟨_, (rule3 S s hs).T_sub ((rule3 S s hs).mem_T.mpr ⟨j, by omega, k, by omega, Or.inr (Or.inl ⟨Or.inl ⟨by omega, ?_⟩, rfl⟩)⟩), by simp [T4.cs], by simp [T4.cs]⟩
  change st3 s j k ≠ st3 s j (k + 1)
  rw [st3_b s hf.2.2 (Or.inr h), st3_a s (by push_cast; omega)]; push_cast; omega

/-- a cell that is not switched does not -/
lemma edge_no (S : Par) (s : Finset (ℕ × ℕ)) (hs : s ⊆ Free S.n) {j k : ℕ} (hjk : (j, k) ∈ Free S.n) (h : (j, k) ∉ s) : ∀ T ∈ (rule3 S s hs).cx, ¬ (S.B j ∈ T ∧ S.C (k + 1) ∈ T) := by
  have hf := mem_Free.mp hjk
  have hn := S.hn
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  -- the four cells around the edge have the same number
  have v1 : st3 s (a + 1) k = ((a + 1 : ℕ) : ℤ) - k - 2 := st3_c s hf.2.2 (by rintro (q | q); exacts [by omega, h q])
  have v2 : st3 s (a + 1) (k + 1) = ((a + 1 : ℕ) : ℤ) - k - 2 := by rw [st3_a s (by push_cast at hf ⊢; omega)]; push_cast at hf ⊢; omega
  have v3 : st3 s a k = ((a + 1 : ℕ) : ℤ) - k - 2 := by rw [st3_a s (by push_cast at hf ⊢; omega)]; push_cast at hf ⊢; omega
  have v4 : st3 s a (k + 1) = ((a + 1 : ℕ) : ℤ) - k - 2 := by rw [st3_a s (by push_cast at hf ⊢; omega)]; push_cast at hf ⊢; omega
  have BA := fun i => (S.A_ne_B i (a + 1)).symm
  have CA := fun i => (S.A_ne_C i (k + 1)).symm
  have BC := fun l => S.B_ne_C (a + 1) l
  have CB := fun l => (S.B_ne_C l (k + 1)).symm
  rintro T hT ⟨hB, hC⟩
  obtain ⟨t, ht, rfl⟩ := (rule3 S s hs).mem_cx.mp hT
  rcases Multiset.mem_add.mp ht with ht | ht
  · obtain ⟨x, hx, y, hy, h⟩ := (rule3 S s hs).mem_T.mp ht
    rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp only [T4.cs, mem_insert, mem_singleton, BA, BC, CA, CB, false_or, or_false] at hB hC
    · have e2 := S.C_inj hC
      subst e2
      have c' : k + 1 = 0 ∨ st3 s x k ≠ st3 s x (k + 1) := c
      rcases hB with e | e <;> have e := S.B_inj e
      · obtain rfl : x = a := by omega
        rcases c' with c' | c'; exacts [by omega, c' (by rw [v3, v4])]
      · subst e
        rcases c' with c' | c'; exacts [by omega, c' (by rw [v1, v2])]
    · obtain rfl : y = k := by have := S.C_inj hC; omega
      have c' : (y + 1 < S.n ∧ st3 s x y ≠ st3 s x (y + 1)) ∨ (y + 1 = S.n ∧ _) := c
      rcases c' with c' | c'
      swap; · omega
      rcases hB with e | e <;> have e := S.B_inj e
      · subst e; exact c'.2 (by rw [v1, v2])
      · obtain rfl : x = a := by omega
        exact c'.2 (by rw [v3, v4])
    · have e := S.B_inj hB
      subst e
      have c' : a + 1 = 0 ∨ st3 s a y ≠ st3 s (a + 1) y := c
      rcases c' with c' | c'
      · omega
      rcases hC with e | e <;> have e := S.C_inj e
      · subst e; exact c' (by rw [v2, v4])
      · obtain rfl : y = k := by omega
        exact c' (by rw [v1, v3])
    · obtain rfl : x = a := by have := S.B_inj hB; omega
      have c' : (x + 1 < S.n ∧ st3 s x y ≠ st3 s (x + 1) y) ∨ (x + 1 = S.n ∧ _) := c
      rcases c' with c' | c'
      swap; · omega
      rcases hC with e | e <;> have e := S.C_inj e
      · subst e; exact c'.2 (by rw [v2, v4])
      · obtain rfl : y = k := by omega
        exact c'.2 (by rw [v1, v3])
  · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp ht
    have Bo := (S.o_ne_B (a + 1)).symm
    have Co := (S.o_ne_C (k + 1)).symm
    rcases (rule3 S s hs).mem_G hg with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, _, rfl | rfl | ⟨_, rfl⟩⟩ | ⟨x, hx, _, rfl | rfl | rfl⟩ <;>
      simp only [Rule.cap, T4.cs, mem_insert, mem_singleton, BA, BC, CA, CB, Bo, Co, false_or, or_false] at hB hC
    · have := S.C_inj hC; omega
    · have := S.B_inj hB; omega
    · have := S.C_inj hC; omega
    · have := S.B_inj hB; omega
    · have := S.C_inj hC; omega
    · have := S.C_inj hC; omega
    · have := S.B_inj hB; omega
    · have := S.B_inj hB; omega

/-- **different switches give different complexes** -/
lemma cx_inj (S : Par) {s s' : Finset (ℕ × ℕ)} (hs : s ⊆ Free S.n) (hs' : s' ⊆ Free S.n) (h : (rule3 S s hs).cx = (rule3 S s' hs').cx) : s = s' := by
  have key : ∀ {s s' : Finset (ℕ × ℕ)} (hs : s ⊆ Free S.n) (hs' : s' ⊆ Free S.n), (rule3 S s hs).cx = (rule3 S s' hs').cx → s ⊆ s' := by
    rintro s s' hs hs' h ⟨j, k⟩ hx
    by_contra hn
    obtain ⟨T, hT, h1⟩ := edge_yes S s hs hx
    exact edge_no S s' hs' (hs hx) hn T (h ▸ hT) h1
  exact Subset.antisymm (key hs hs' h) (key hs' hs h.symm)

/-- number of free switches -/
lemma card_Free (n : ℕ) : (n - 2) * ((n - 2) / 3) ≤ (Free n).card := by
  rw [← card_range (n - 2), ← card_range ((range (n - 2)).card / 3), ← card_product, card_range]
  refine card_le_card_of_injOn (fun x => (x.1 + 1, 3 * x.2 + 1 + (x.1 + 1) % 3)) ?_ ?_
  · rintro ⟨a, b⟩ h
    obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp h)
    have h1 := mem_range.mp h1; have h2 := mem_range.mp h2
    dsimp only at h1 h2
    refine mem_coe.mpr (mem_Free.mpr ⟨by omega, by omega, ?_⟩)
    push_cast; omega
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

/-! ## Names of the corners -/

/-- choose complexes that differ even without names -/
lemma pick {n : ℕ} (𝒜 : Finset (Finset (Finset (Fin n)))) : ∃ F ⊆ 𝒜, (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ SameType A B) ∧ 𝒜.card ≤ n.factorial * F.card := by
  classical
  obtain ⟨F, hF, hmax⟩ := exists_max_image (𝒜.powerset.filter fun F => ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ SameType A B) card ⟨∅, by simp⟩
  obtain ⟨h1, h2⟩ := mem_filter.mp hF
  have h1 := mem_powerset.mp h1
  refine ⟨F, h1, h2, ?_⟩
  have sym : ∀ {A B : Finset (Finset (Fin n))}, SameType A B → SameType B A := by
    rintro A B ⟨σ, rfl⟩
    refine ⟨σ.symm, ?_⟩
    rw [image_image]
    conv_lhs => rw [← image_id (s := A)]
    refine image_congr fun T _ => ?_
    simp [Function.comp, image_image]
  have cov : 𝒜 ⊆ F.biUnion fun A => univ.image fun σ : Equiv.Perm (Fin n) => A.image fun T => T.image σ := by
    intro B hB
    by_contra hn
    have no : ∀ A ∈ F, ¬ SameType A B := by
      rintro A hA ⟨σ, rfl⟩
      exact hn (mem_biUnion.mpr ⟨A, hA, mem_image_of_mem _ (mem_univ σ)⟩)
    have hBF : B ∉ F := fun h => no B h ⟨1, by simp⟩
    have := hmax (insert B F) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hB h1), ?_⟩)
    · rw [card_insert_of_notMem hBF] at this; omega
    · intro A hA C hC hne
      rcases mem_insert.mp hA with eA | hA' <;> rcases mem_insert.mp hC with eC | hC'
      · exact absurd (eA.trans eC.symm) hne
      · rw [eA]; exact fun h => no C hC' (sym h)
      · rw [eC]; exact no A hA'
      · exact h2 A hA' C hC' hne
  calc 𝒜.card ≤ _ := card_le_card cov
    _ ≤ ∑ A ∈ F, (univ.image fun σ : Equiv.Perm (Fin n) => A.image fun T => T.image σ).card := card_biUnion_le
    _ ≤ ∑ A ∈ F, n.factorial := sum_le_sum fun A _ => card_image_le.trans (by rw [card_univ, Fintype.card_perm, Fintype.card_fin])
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **many types** with exactly `N` corners -/
lemma many (n N : ℕ) (hn : 2 ≤ n) (hN : 1 + ((n - 1) / 3 + n / 3 + 1) + 2 * (n + 1) ≤ N) : ∃ F : Finset (Finset (Finset (Fin N))),
    (∀ A ∈ F, IsStraightType N A) ∧ (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ SameType A B) ∧ 2 ^ ((n - 2) * ((n - 2) / 3)) ≤ N.factorial * F.card := by
  classical
  let S : Par := ⟨1, n, le_rfl, hn⟩
  let T0 : Finset V4 := (Rule.t0 S).cs
  obtain ⟨P, X, hP⟩ := pad (N - (1 + ((n - 1) / 3 + n / 3 + 1) + 2 * (n + 1))) T0
  -- the padded sphere for a set of switches
  let 𝒮 := (Free n).powerset
  let Q : {s // s ∈ 𝒮} → Finset (Finset V4) := fun s => (rule3 S s.1 (mem_powerset.mp s.2)).cx.erase T0 ∪ P
  have m0 : ∀ s : {s // s ∈ 𝒮}, T0 ∈ (rule3 S s.1 (mem_powerset.mp s.2)).cx := fun s => by
    refine (Rule.mem_cx _).mpr ⟨Rule.t0 S, ?_, rfl⟩
    rw [Rule.K_eq]; exact Multiset.mem_cons_self _ _
  have H := fun s : {s // s ∈ 𝒮} => hP _ (rule3 S s.1 (mem_powerset.mp s.2)).straight (m0 s)
  let V : Finset V4 := S.W (I3 n) ∪ X
  have cQ : ∀ s, corners (Q s) = V := fun s => by rw [(H s).2.2.2.1, corners3]
  have cV : V.card = N := by
    have s0 : {s // s ∈ 𝒮} := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    have h := H s0
    have d := h.2.2.1
    rw [corners3] at d
    change (S.W (I3 n) ∪ X).card = N
    rw [card_union_of_disjoint d.symm, h.2.1, S.card_W, card_I3 (by change 1 ≤ n; omega)]
    change 1 + ((n - 1) / 3 + n / 3 + 1) + 2 * (n + 1) + _ = N
    omega
  have iQ : Function.Injective Q := by
    intro s s' h
    apply Subtype.ext
    refine cx_inj S (mem_powerset.mp s.2) (mem_powerset.mp s'.2) ?_
    have e : ∀ s, (rule3 S s.1 (mem_powerset.mp s.2)).cx = insert T0 (Q s \ P) := by
      intro s
      have : Q s \ P = (rule3 S s.1 (mem_powerset.mp s.2)).cx.erase T0 := by
        change (_ ∪ P) \ P = _
        rw [union_sdiff_right]
        exact sdiff_eq_self_of_disjoint (disjoint_right.mpr fun U hU => (H s).2.2.2.2.1 U hU)
      rw [this, insert_erase (m0 s)]
    rw [e, e, h]
  -- names
  let f : Fin N ≃ V := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, cV])).symm
  let x : Fin N → V4 := fun i => (f i : V4)
  have xi : Function.Injective x := fun a b h => f.injective (Subtype.ext h)
  have xV : ∀ v ∈ V, ∃ i, x i = v := fun v hv => ⟨f.symm ⟨v, hv⟩, by simp [x]⟩
  let nm : Finset V4 → Finset (Fin N) := fun T => univ.filter fun i => x i ∈ T
  have nx : ∀ T ⊆ V, (nm T).image x = T := by
    intro T hT
    ext v
    simp only [nm, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv
      obtain ⟨i, rfl⟩ := xV v (hT hv)
      exact ⟨i, hv, rfl⟩
  let A : {s // s ∈ 𝒮} → Finset (Finset (Fin N)) := fun s => (Q s).image nm
  have sub : ∀ s, ∀ T ∈ Q s, T ⊆ V := fun s T hT => by rw [← cQ s]; exact subset_biUnion_of_mem id hT
  have back : ∀ s, (A s).image (fun T => T.image x) = Q s := by
    intro s
    rw [image_image]
    conv_rhs => rw [← image_id (s := Q s)]
    exact image_congr fun T hT => nx T (sub s T hT)
  have iA : Function.Injective A := fun s s' h => iQ (by rw [← back s, ← back s', h])
  obtain ⟨F, h1, h2, h3⟩ := pick (univ.image A)
  refine ⟨F, fun B hB => ?_, h2, ?_⟩
  · obtain ⟨s, _, rfl⟩ := mem_image.mp (h1 hB)
    refine ⟨x, xi, ?_, ?_⟩
    · rw [back]; exact (H s).1
    · rw [eq_univ_iff_forall]
      intro i
      have : x i ∈ corners (Q s) := by rw [cQ]; exact (f i).2
      obtain ⟨T, hT, hi⟩ := mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨nm T, mem_image_of_mem _ hT, by simpa [nm] using hi⟩
  · refine le_trans ?_ h3
    rw [card_image_of_injective _ iA, card_univ, Fintype.card_coe, card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) (card_Free n)

/-- **Theorem 1 of Addendum 52** -/
theorem manySpheres : ManySpheres := by
  intro ε hε
  -- `log N` is small compared with `N`
  have lo : ∀ᶠ N : ℕ in Filter.atTop, Real.log N ≤ (ε / 2 * Real.log 2) * N := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Real.isLittleO_log_id_atTop.bound (show 0 < ε / 2 * Real.log 2 by have := Real.log_pos one_lt_two; positivity))
    filter_upwards [h] with N hN
    simp only [id, Real.norm_eq_abs, Nat.abs_cast] at hN
    exact (le_abs_self _).trans hN
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp lo
  obtain ⟨n2, hn2⟩ := exists_nat_gt (4 / ε)
  refine ⟨max (max n1 n2) 40, fun N hN => ?_⟩
  have a1 : n1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have a2 : n2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have a3 : 40 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨F, h1, h2, h3⟩ := many ((3 * N - 12) / 8) N (by omega) (by omega)
  refine ⟨F, h1, h2, ?_⟩
  set n := (3 * N - 12) / 8 with hn
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- the exponent
  have ex : 3 / 64 * (N : ℝ) ^ 2 - 2 * N ≤ (((n - 2) * ((n - 2) / 3) : ℕ) : ℝ) := by
    have g1 : (3 * (N : ℝ) - 19) / 8 ≤ n := by
      have : 3 * N ≤ 8 * n + 19 := by omega
      have : (3 * (N : ℝ)) ≤ 8 * n + 19 := by exact_mod_cast this
      linarith
    have g2 : ((n : ℝ) - 4) / 3 ≤ ((n - 2) / 3 : ℕ) := by
      have : n ≤ 3 * ((n - 2) / 3) + 4 := by omega
      have : (n : ℝ) ≤ 3 * ((n - 2) / 3 : ℕ) + 4 := by exact_mod_cast this
      linarith
    have g3 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have N40 : (40 : ℝ) ≤ N := by exact_mod_cast a3
    push_cast
    rw [g3]
    calc 3 / 64 * (N : ℝ) ^ 2 - 2 * N ≤ ((3 * (N : ℝ) - 19) / 8 - 2) * (((3 * (N : ℝ) - 19) / 8 - 4) / 3) := by nlinarith
      _ ≤ ((n : ℝ) - 2) * (((n : ℝ) - 4) / 3) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast g2) (by linarith)
  -- the factor `N!`
  have fa : (N.factorial : ℝ) ≤ (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ = Real.exp (Real.log N * N) := by rw [Real.exp_mul, Real.exp_log N0, Real.rpow_natCast]
      _ ≤ Real.exp (Real.log 2 * (ε / 2 * (N : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right (hn1 N a1) N0.le
        nlinarith
      _ = _ := by rw [Real.exp_mul, Real.exp_log two_pos]
  have e2 : 2 * (N : ℝ) ≤ ε / 2 * (N : ℝ) ^ 2 := by
    have : 4 / ε < N := lt_of_lt_of_le hn2 (by exact_mod_cast a2)
    have : 4 < N * ε := (div_lt_iff₀ hε).mp this
    nlinarith
  have h3' : (2 : ℝ) ^ (((n - 2) * ((n - 2) / 3) : ℕ) : ℝ) ≤ N.factorial * F.card := by rw [Real.rpow_natCast]; exact_mod_cast h3
  have p : (0 : ℝ) < (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) := by positivity
  have : (2 : ℝ) ^ ((3 / 64 - ε) * (N : ℝ) ^ 2) * (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) ≤ F.card * (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) := by
    rw [← Real.rpow_add two_pos]
    calc (2 : ℝ) ^ ((3 / 64 - ε) * (N : ℝ) ^ 2 + ε / 2 * (N : ℝ) ^ 2) ≤ (2 : ℝ) ^ (((n - 2) * ((n - 2) / 3) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      _ ≤ N.factorial * F.card := h3'
      _ ≤ (2 : ℝ) ^ (ε / 2 * (N : ℝ) ^ 2) * F.card := mul_le_mul_of_nonneg_right fa (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  exact le_of_mul_le_mul_right this p

end Straight
#print axioms Straight.manySpheres
