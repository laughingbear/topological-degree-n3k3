import MThree.Scale

/-!
# P833, Theorem 10, steps (4) and (5): one scale for many members, then whole numbers with exact sums
-/
open Finset
namespace Shapes.MThree
namespace Sys
variable {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X]

/-- the four transfers `K → k` at a member -/
structure All4 (S : Sys P Q X) (k K : ℕ) (m : P × Q × X) : Prop where
  px : ∀ r, Nr S.a K m.1 r → Nr S.d k m.2.2 (2 * r)
  xp : ∀ r, Nr S.d K m.2.2 r → Nr S.a k m.1 (2 * r)
  qx : ∀ r, Nr S.b K m.2.1 r → Nr S.d k m.2.2 (2 * r)
  xq : ∀ r, Nr S.d K m.2.2 r → Nr S.b k m.2.1 (2 * r)

lemma all4 (ε : ℝ) (hε : 0 < ε) (L k : ℕ) : ∃ K : ℕ, k ≤ K ∧ ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (S : Sys P Q X) (n : ℕ), Fintype.card P ≤ n → Fintype.card Q ≤ n →
    Fintype.card X ≤ n → K ≤ n → ∀ M1 ⊆ S.M, (∀ m ∈ M1, S.Dp m < L ∧ S.Dq m < L ∧ S.Dx m < L) → ∀ B ⊆ M1, (∀ m ∈ B, ¬ S.All4 k K m) → (B.card : ℝ) ≤ 4 * ε * n ^ 2 := by
  classical
  obtain ⟨K, h0, h⟩ := tr_most ε hε L k
  refine ⟨K, h0, fun P Q X _ _ _ S n cp cq cx Kn M1 hM hD B hB hb => ?_⟩
  let B1 := M1.filter fun m => ¬ S.Tr k K m
  let B2 := M1.filter fun m => ¬ S.dual.Tr k K (e2 P Q X m)
  let B3 := M1.filter fun m => ¬ S.swap.Tr k K (e1 P Q X m)
  let B4 := M1.filter fun m => ¬ S.swap.dual.Tr k K (e2 Q P X (e1 P Q X m))
  have sub : B ⊆ (B1 ∪ B2) ∪ (B3 ∪ B4) := fun m hm => by
    by_contra hh
    simp only [mem_union, B1, B2, B3, B4, mem_filter, hB hm, true_and, not_or, not_not] at hh
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hh
    exact hb m hm ⟨h1, fun r hr => Nr_neg.mp (h2 r (Nr_neg.mpr hr)), h3, fun r hr => Nr_neg.mp (h4 r (Nr_neg.mpr hr))⟩
  have c1 : (B1.card : ℝ) ≤ ε * n ^ 2 := h P Q X S n cp cq Kn M1 hM (fun m hm => (hD m hm).1) B1 (filter_subset _ _) fun m hm => (mem_filter.mp hm).2
  have c2 : (B2.card : ℝ) ≤ ε * n ^ 2 := by
    have := h X Q P S.dual n cx cq Kn (M1.map (e2 P Q X).toEmbedding) (map_subset_map.mpr hM) (fun m hm => by
      obtain ⟨m, hm', rfl⟩ := mem_map.mp hm
      show S.dual.Dp (e2 P Q X m) < L; rw [dual_Dp]; exact (hD m hm').2.2) (B2.map (e2 P Q X).toEmbedding) (map_subset_map.mpr (filter_subset _ _)) fun m hm => by
      obtain ⟨m, hm', rfl⟩ := mem_map.mp hm
      exact (mem_filter.mp hm').2
    rwa [card_map] at this
  have c3 : (B3.card : ℝ) ≤ ε * n ^ 2 := by
    have := h Q P X S.swap n cq cp Kn (M1.map (e1 P Q X).toEmbedding) (map_subset_map.mpr hM) (fun m hm => by
      obtain ⟨m, hm', rfl⟩ := mem_map.mp hm
      show S.swap.Dp (e1 P Q X m) < L; rw [swap_Dp]; exact (hD m hm').2.1) (B3.map (e1 P Q X).toEmbedding) (map_subset_map.mpr (filter_subset _ _)) fun m hm => by
      obtain ⟨m, hm', rfl⟩ := mem_map.mp hm
      exact (mem_filter.mp hm').2
    rwa [card_map] at this
  have c4 : (B4.card : ℝ) ≤ ε * n ^ 2 := by
    have := h X P Q S.swap.dual n cx cp Kn ((M1.map (e1 P Q X).toEmbedding).map (e2 Q P X).toEmbedding) (map_subset_map.mpr (map_subset_map.mpr hM)) (fun m hm => by
      obtain ⟨m, hm', rfl⟩ := mem_map.mp hm
      obtain ⟨m, hm'', rfl⟩ := mem_map.mp hm'
      show S.swap.dual.Dp (e2 Q P X (e1 P Q X m)) < L; rw [dual_Dp, swap_Dx]; exact (hD m hm'').2.2)
      ((B4.map (e1 P Q X).toEmbedding).map (e2 Q P X).toEmbedding) (map_subset_map.mpr (map_subset_map.mpr (filter_subset _ _))) fun m hm => by
      obtain ⟨m, hm', rfl⟩ := mem_map.mp hm
      obtain ⟨m, hm'', rfl⟩ := mem_map.mp hm'
      exact (mem_filter.mp hm'').2
    rwa [card_map, card_map] at this
  have d : (B.card : ℝ) ≤ (B1.card + B2.card) + (B3.card + B4.card) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  linarith

/-- a star: one `p0` such that many members have their `q` joined to `p0` -/
lemma star (M : Finset (P × Q × X)) (hd : ∀ m ∈ M, ∀ m' ∈ M, m.1 = m'.1 → m.2.1 = m'.2.1 → m = m') (n : ℕ) (cp : Fintype.card P ≤ n) (cq : Fintype.card Q ≤ n) (hn : 0 < n)
    (hM : M.Nonempty) : ∃ p0, ∃ N ⊆ M, (M.card : ℝ) ^ 2 ≤ n ^ 2 * N.card ∧ ∀ m ∈ N, ∃ m0 ∈ M, m0.1 = p0 ∧ m0.2.1 = m.2.1 := by
  classical
  let deg : Q → ℕ := fun q => (M.filter fun m => m.2.1 = q).card
  have h1 : M.card = ∑ q, deg q := card_eq_sum_card_fiberwise (f := fun m : P × Q × X => m.2.1) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)
  have h2 : ∑ m ∈ M, deg m.2.1 = ∑ q, deg q ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun m : P × Q × X => m.2.1) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_congr rfl fun m hm => show deg m.2.1 = deg q by rw [(mem_filter.mp hm).2], sum_const, smul_eq_mul, sq]
  have h3 : M.card ^ 2 ≤ n * ∑ m ∈ M, deg m.2.1 := by
    rw [h2, h1]
    refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_right _ ?_)
    rw [card_univ]; exact cq
  have h4 : ∑ m ∈ M, deg m.2.1 = ∑ p, ∑ m ∈ M.filter fun m => m.1 = p, deg m.2.1 :=
    (sum_fiberwise_of_maps_to (g := fun m : P × Q × X => m.1) (t := univ) (fun _ _ => mem_univ _) _).symm
  haveI : Nonempty P := ⟨hM.choose.1⟩
  obtain ⟨p0, _, hp0⟩ := (univ : Finset P).exists_max_image (fun p => ∑ m ∈ M.filter fun m => m.1 = p, deg m.2.1) univ_nonempty
  have h5 : ∑ m ∈ M, deg m.2.1 ≤ n * ∑ m ∈ M.filter fun m => m.1 = p0, deg m.2.1 := by
    rw [h4]
    refine (sum_le_card_nsmul _ _ _ fun p hp => hp0 p hp).trans ?_
    rw [card_univ, smul_eq_mul]; exact Nat.mul_le_mul_right _ cp
  let N := (M.filter fun m => m.1 = p0).biUnion fun m0 => M.filter fun m => m.2.1 = m0.2.1
  have hN : N.card = ∑ m ∈ M.filter fun m => m.1 = p0, deg m.2.1 := by
    refine card_biUnion fun m hm m' hm' hne => disjoint_left.mpr fun x hx hx' => hne ?_
    obtain ⟨a, b⟩ := mem_filter.mp hm; obtain ⟨a', b'⟩ := mem_filter.mp hm'
    exact hd m a m' a' (b.trans b'.symm) ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
  refine ⟨p0, N, fun m hm => ?_, ?_, fun m hm => ?_⟩
  · obtain ⟨_, _, h⟩ := mem_biUnion.mp hm; exact (mem_filter.mp h).1
  · have : M.card ^ 2 ≤ n ^ 2 * N.card := by
      rw [hN, sq n, mul_assoc]; exact h3.trans (Nat.mul_le_mul_left _ h5)
    exact_mod_cast this
  · obtain ⟨m0, a, b⟩ := mem_biUnion.mp hm
    exact ⟨m0, (mem_filter.mp a).1, (mem_filter.mp a).2, (mem_filter.mp b).2.symm⟩

/-- the ends of a group are few -/
lemma ends {T : Type} [Fintype T] (a : T → ℝ) (ia : Function.Injective a) (k : ℕ) (A : Finset T) (hA : ∀ p ∈ A, ¬ ∃ r, Nr a k p r) : A.card ≤ 2 * k := by
  classical
  have c1 := few (univ : Finset T) a ia.injOn k
  have c2 := few (univ : Finset T) (fun p => - a p) (fun x _ y _ h => ia (neg_injective h)) k
  refine ((card_le_card fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add c1 c2))).trans (by omega)
  by_contra hh
  rw [mem_union, not_or, mem_filter, mem_filter] at hh
  simp only [mem_univ, true_and, not_lt] at hh
  refine hA p hp ⟨∑ v, |a v - a p|, hh.1.trans (card_le_card fun v hv => ?_), hh.2.trans (card_le_card fun v hv => ?_)⟩
  · have := single_le_sum (f := fun v => |a v - a p|) (fun _ _ => abs_nonneg _) (mem_univ v)
    have := neg_abs_le (a v - a p)
    exact mem_filter.mpr ⟨mem_univ _, by linarith, (mem_filter.mp hv).2⟩
  · have := single_le_sum (f := fun v => |a v - a p|) (fun _ _ => abs_nonneg _) (mem_univ v)
    have := le_abs_self (a v - a p)
    exact mem_filter.mpr ⟨mem_univ _, by linarith [(mem_filter.mp hv).2], by linarith⟩

/-- a scale `r` at which `Nr` holds, while it fails at `r/2` -/
lemma scale_ex {T : Type} [Fintype T] (a : T → ℝ) (k : ℕ) (hk : 0 < k) (p : T) (h : ∃ r, Nr a k p r) : ∃ r, 0 < r ∧ Nr a k p r ∧ ¬ Nr a k p (r / 2) := by
  classical
  obtain ⟨R, hR⟩ := h
  have pos : ∀ r, Nr a k p r → ∃ v, a p - r ≤ a v ∧ a v < a p := fun r hr => by
    obtain ⟨v, hv⟩ := card_pos.mp (hk.trans_le hr.1)
    exact ⟨v, (mem_filter.mp hv).2⟩
  have ex : ∃ z : ℕ, ¬ Nr a k p (R / 2 ^ z) := by
    by_contra hn; push Not at hn
    obtain ⟨v0, h1, h2⟩ := pos _ (hn 0)
    obtain ⟨v, hv, hmax⟩ := (univ.filter fun v => a v < a p).exists_max_image a ⟨v0, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
    have hv := (mem_filter.mp hv).2
    obtain ⟨z, hz⟩ := pow_unbounded_of_one_lt (R / (a p - a v)) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨w, w1, w2⟩ := pos _ (hn z)
    have := hmax w (mem_filter.mpr ⟨mem_univ _, w2⟩)
    rw [div_lt_iff₀ (by linarith)] at hz
    have : R / 2 ^ z < a p - a v := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have h0 := Nat.find_spec ex
  have z0 : Nat.find ex ≠ 0 := fun h => by rw [h] at h0; simp at h0; exact h0 hR
  obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero z0
  have h1 : Nr a k p (R / 2 ^ z) := by have := Nat.find_min ex (m := z) (by omega); push Not at this; exact this
  refine ⟨R / 2 ^ z, ?_, h1, ?_⟩
  · obtain ⟨v, v1, v2⟩ := pos _ h1; linarith
  · rw [hz, Nat.succ_eq_add_one, pow_succ] at h0
    rwa [div_div]

/-- **steps (1) to (4): one scale** -/
theorem scale (c : ℝ) (hc : 0 < c) (L : ℕ) : ∃ H n0 : ℕ, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (S : Sys P Q X) (n : ℕ), Fintype.card P ≤ n → Fintype.card Q ≤ n →
    Fintype.card X ≤ n → n0 ≤ n → ∀ M1 ⊆ S.M, (∀ m ∈ M1, S.Dp m < L ∧ S.Dq m < L ∧ S.Dx m < L) → c * n ^ 2 ≤ M1.card →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ M3 ⊆ M1, c ^ 2 / 4 * n ^ 2 ≤ M3.card ∧ ∀ m ∈ M3, ¬ Nr S.a H m.1 ρ ∧ ¬ Nr S.b H m.2.1 ρ ∧ ¬ Nr S.d H m.2.2 ρ ∧ S.s m ≤ 256 * ρ := by
  classical
  have ε0 : 0 < c / 128 := by linarith
  choose G G1 G2 using fun k => all4 (c / 128) ε0 L k
  let kk : ℕ → ℕ := fun i => G^[i] (L + 1)
  have ks : ∀ i, kk (i + 1) = G (kk i) := fun i => Function.iterate_succ_apply' G i (L + 1)
  have km : ∀ i j, i ≤ j → kk i ≤ kk j := fun i j h => by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [ks]; exact ih.trans (G1 _)
  obtain ⟨n1, hn1⟩ := exists_nat_ge (16 * (kk 4 : ℝ) / c)
  refine ⟨kk 8, kk 8 + n1 + 1, fun P Q X _ _ _ S n cp cq cx nn M1 hM hD hcard => ?_⟩
  have npos : 0 < n := by omega
  have np : (0 : ℝ) < n := by exact_mod_cast npos
  let B : ℕ → Finset (P × Q × X) := fun i => M1.filter fun m => ¬ S.All4 (kk i) (kk (i + 1)) m
  let E := M1.filter fun m => ¬ ∃ r, Nr S.a (kk 4) m.1 r
  have cB : ∀ i ∈ range 8, ((B i).card : ℝ) ≤ c / 32 * n ^ 2 := fun i hi => by
    have := km (i + 1) 8 (by have := mem_range.mp hi; omega)
    rw [ks] at this
    refine (G2 (kk i) P Q X S n cp cq cx (by omega) M1 hM hD (B i) (filter_subset _ _) fun m hm => ?_).trans (le_of_eq (by ring))
    have := (mem_filter.mp hm).2; rwa [ks] at this
  have cE : (E.card : ℝ) ≤ c / 8 * n ^ 2 := by
    have h1 : E.card ≤ (E.image fun m => m.1).card * n := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ cq)
      rw [← card_univ, ← card_product]
      refine card_le_card_of_injOn (fun m => (m.1, m.2.1)) (fun m hm => mem_product.mpr ⟨mem_image_of_mem _ hm, mem_univ _⟩) fun m hm m' hm' e => ?_
      by_contra hne
      exact (S.dis m (hM (mem_filter.mp hm).1) m' (hM (mem_filter.mp hm').1) hne).1 (Prod.mk.inj e)
    have h2 : (E.image fun m => m.1).card ≤ 2 * kk 4 := ends S.a S.ia _ _ fun p hp => by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hp; exact (mem_filter.mp hm).2
    have h3 : (E.card : ℝ) ≤ 2 * kk 4 * n := by exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
    have h4 : 16 * (kk 4 : ℝ) ≤ c * n := by
      have := (div_le_iff₀ hc).mp hn1
      have : (n1 : ℝ) ≤ n := by exact_mod_cast (by omega : n1 ≤ n)
      nlinarith
    nlinarith
  let M2 := (M1 \ (range 8).biUnion B) \ E
  have s2 : M2 ⊆ M1 := sdiff_subset.trans sdiff_subset
  have c2 : c / 2 * n ^ 2 ≤ M2.card := by
    have a1 : M1.card ≤ M2.card + E.card + ((range 8).biUnion B).card := by
      have := le_card_sdiff ((range 8).biUnion B) M1; have := le_card_sdiff E (M1 \ (range 8).biUnion B)
      have e : M2.card = ((M1 \ (range 8).biUnion B) \ E).card := rfl
      omega
    have a2 : (((range 8).biUnion B).card : ℝ) ≤ c / 4 * n ^ 2 := by
      have : (((range 8).biUnion B).card : ℝ) ≤ ∑ i ∈ range 8, ((B i).card : ℝ) := by exact_mod_cast card_biUnion_le
      have := this.trans (sum_le_card_nsmul _ _ _ cB)
      rw [card_range, nsmul_eq_mul] at this; push_cast at this; linarith
    have a3 : (M1.card : ℝ) ≤ M2.card + E.card + ((range 8).biUnion B).card := by exact_mod_cast a1
    have : 0 ≤ c * n ^ 2 := by positivity
    linarith
  have g2 : ∀ m ∈ M2, (∀ i < 8, S.All4 (kk i) (kk (i + 1)) m) ∧ ∃ r, Nr S.a (kk 4) m.1 r := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hm
    obtain ⟨h0, h1⟩ := mem_sdiff.mp h1
    refine ⟨fun i hi => ?_, ?_⟩
    · by_contra hh; exact h1 (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨h0, hh⟩⟩)
    · by_contra hh; exact h2 (mem_filter.mpr ⟨h0, hh⟩)
  have ne2 : M2.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < M2.card := lt_of_lt_of_le (by positivity) c2
    exact_mod_cast this
  obtain ⟨p0, N, hN, cN, sN⟩ := star M2 (fun m hm m' hm' h h' => by
    by_contra hne; exact (S.dis m (hM (s2 hm)) m' (hM (s2 hm')) hne).1 ⟨h, h'⟩) n cp cq npos ne2
  have neN : N.Nonempty := by
    rw [← card_pos]
    by_contra hh
    have : N.card = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at cN
    have p : (0 : ℝ) < M2.card := by exact_mod_cast card_pos.mpr ne2
    linarith [pow_pos p 2]
  obtain ⟨mm, hmm⟩ := neN
  obtain ⟨m00, a0, a1, _⟩ := sN mm hmm
  have ex0 := (g2 m00 a0).2
  rw [a1] at ex0
  have k40 : 0 < kk 4 := lt_of_lt_of_le (by show 0 < kk 0; simp [kk]) (km 0 4 (by omega))
  obtain ⟨r, r0, r1, r2⟩ := scale_ex S.a (kk 4) k40 p0 ex0
  refine ⟨r / 32, by positivity, N, hN.trans s2, ?_, fun m hm => ?_⟩
  · have h1 : (c / 2 * n ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 * N.card := le_trans (by gcongr) cN
    have : (n : ℝ) ^ 2 * (c ^ 2 / 4 * n ^ 2) ≤ n ^ 2 * N.card := le_trans (le_of_eq (by ring)) h1
    exact le_of_mul_le_mul_left this (by positivity)
  · obtain ⟨m0, b0, b1, b2⟩ := sN m hm
    have A0 := (g2 m0 b0).1
    have A := (g2 m (hN hm)).1
    -- upwards: from `p0` to `x`
    have u1 := (A0 3 (by omega)).px r (by rw [b1]; exact r1)
    have u2 := (A0 2 (by omega)).xq _ u1
    rw [b2] at u2
    have u3 := (A 1 (by omega)).qx _ u2
    -- downwards: from `x`, `q` to `p0`
    have dq : ¬ Nr S.b (kk 6) m.2.1 (r / 8) := fun h => by
      have v1 := (A0 5 (by omega)).qx _ (by rw [b2]; exact h)
      have v2 := (A0 4 (by omega)).xp _ v1
      rw [b1] at v2
      exact r2 (by convert v2 using 1; ring)
    have dx : ¬ Nr S.d (kk 7) m.2.2 (r / 16) := fun h => dq (by have := (A 6 (by omega)).xq _ h; convert this using 1; ring)
    have dp : ¬ Nr S.a (kk 8) m.1 (r / 32) := fun h => dx (by have := (A 7 (by omega)).px _ h; convert this using 1; ring)
    refine ⟨dp, fun h => dq (h.mono (km 6 8 (by omega)) (by linarith)), fun h => dx (h.mono (km 7 8 (by omega)) (by linarith)), ?_⟩
    have l1 : S.dual.Dp (e2 P Q X m) < kk 1 := by
      rw [dual_Dp]
      have : L + 1 ≤ kk 1 := km 0 1 (by omega)
      have := (hD m (s2 (hN hm))).2.2; omega
    have := S.dual.s_le (m := e2 P Q X m) (k := kk 1) (Nr_neg.mpr u3) l1
    rw [dual_s] at this
    linarith

/-- elements of a cell of length `ρ` that are not crowded at the scale `ρ`: at most `2H` -/
lemma cell {T : Type} [Fintype T] (a : T → ℝ) (ia : Function.Injective a) (H : ℕ) (ρ : ℝ) (W : Finset T) (h1 : ∀ u ∈ W, ¬ Nr a H u ρ) (h2 : ∀ u ∈ W, ∀ v ∈ W, a v ≤ a u + ρ) :
    W.card ≤ 2 * H := by
  classical
  have c1 := few W a ia.injOn H
  have c2 := few W (fun p => - a p) (fun x _ y _ h => ia (neg_injective h)) H
  refine ((card_le_card fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add c1 c2))).trans (by omega)
  by_contra hh
  rw [mem_union, not_or, mem_filter, mem_filter] at hh
  simp only [hp, true_and, not_lt] at hh
  refine h1 p hp ⟨hh.1.trans (card_le_card fun v hv => ?_), hh.2.trans (card_le_card fun v hv => ?_)⟩ <;> obtain ⟨a1, a2⟩ := mem_filter.mp hv
  · exact mem_filter.mpr ⟨mem_univ _, by linarith [h2 v a1 p hp], a2⟩
  · exact mem_filter.mpr ⟨mem_univ _, by linarith, h2 p hp v a1⟩

open Classical in
/-- number of an element inside its cell, among the elements that are not crowded -/
noncomputable def col {T : Type} [Fintype T] (a : T → ℝ) (H : ℕ) (ρ : ℝ) (p : T) : ℕ :=
  (univ.filter fun v => (¬ Nr a H v ρ ∧ ⌊a v / ρ⌋ = ⌊a p / ρ⌋) ∧ a v < a p).card

lemma col_le {T : Type} [Fintype T] (a : T → ℝ) (ia : Function.Injective a) (H : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (p : T) : col a H ρ p ≤ 2 * H := by
  classical
  unfold col
  refine (card_le_card fun v hv => ?_).trans (cell a ia H ρ (univ.filter fun v => ¬ Nr a H v ρ ∧ ⌊a v / ρ⌋ = ⌊a p / ρ⌋) (fun u hu => (mem_filter.mp hu).2.1) fun u hu v hv => ?_)
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
  · have e : ⌊a v / ρ⌋ = ⌊a u / ρ⌋ := (mem_filter.mp hv).2.2.trans (mem_filter.mp hu).2.2.symm
    have l1 := Int.lt_floor_add_one (a v / ρ)
    have l2 := Int.floor_le (a u / ρ)
    rw [e] at l1
    rw [div_lt_iff₀ hρ] at l1; rw [le_div_iff₀ hρ] at l2
    linarith

lemma col_inj {T : Type} [Fintype T] (a : T → ℝ) (ia : Function.Injective a) (H : ℕ) (ρ : ℝ) {p p' : T} (h : ¬ Nr a H p ρ) (h' : ¬ Nr a H p' ρ) (e : ⌊a p / ρ⌋ = ⌊a p' / ρ⌋)
    (c : col a H ρ p = col a H ρ p') : p = p' := by
  classical
  have key : ∀ {p p' : T}, ¬ Nr a H p ρ → ⌊a p / ρ⌋ = ⌊a p' / ρ⌋ → a p < a p' → col a H ρ p < col a H ρ p' := fun {p p'} h e l => by
    refine card_lt_card ⟨fun v hv => ?_, fun hh => ?_⟩
    · obtain ⟨_, ⟨a1, a2⟩, a3⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_univ _, ⟨a1, a2.trans e⟩, a3.trans l⟩
    · exact lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ p, ⟨h, e⟩, l⟩))).2.2
  rcases lt_trichotomy (a p) (a p') with l | l | l
  · have := key h e l; omega
  · exact ia l
  · have := key h' e.symm l; omega

/-- **step (5): whole numbers with exact sums** -/
theorem ints (c : ℝ) (hc : 0 < c) (L : ℕ) : ∃ c' : ℝ, 0 < c' ∧ ∃ n0 : ℕ, ∀ (P Q X : Type) [Fintype P] [Fintype Q] [Fintype X] (S : Sys P Q X) (n : ℕ), Fintype.card P ≤ n →
    Fintype.card Q ≤ n → Fintype.card X ≤ n → n0 ≤ n → ∀ M1 ⊆ S.M, (∀ m ∈ M1, S.Dp m < L ∧ S.Dq m < L ∧ S.Dx m < L) → c * n ^ 2 ≤ M1.card →
    ∃ (f : P → ℤ) (g : Q → ℤ) (h : X → ℤ), ∃ M4 ⊆ M1, c' * n ^ 2 ≤ M4.card ∧ (∀ m ∈ M4, f m.1 + g m.2.1 = h m.2.2) ∧
      ∀ m ∈ M4, ∀ m' ∈ M4, (f m.1 = f m'.1 → m.1 = m'.1) ∧ (g m.2.1 = g m'.2.1 → m.2.1 = m'.2.1) ∧ (h m.2.2 = h m'.2.2 → m.2.2 = m'.2.2) := by
  classical
  obtain ⟨H, n0, hs⟩ := scale c hc L
  let C : Finset (ℕ × ℕ × ℕ × ℤ) := range (2 * H + 1) ×ˢ range (2 * H + 1) ×ˢ range (2 * H + 1) ×ˢ Icc (-2) 258
  have Cp : 0 < C.card := card_pos.mpr ⟨(0, 0, 0, 0), by simp [C]⟩
  have Cp' : (0 : ℝ) < C.card := by exact_mod_cast Cp
  refine ⟨c ^ 2 / 4 / C.card, by positivity, n0, fun P Q X _ _ _ S n cp cq cx nn M1 hM hD hcard => ?_⟩
  obtain ⟨ρ, ρ0, M3, h1, h2, h3⟩ := hs P Q X S n cp cq cx nn M1 hM hD hcard
  let kd : P × Q × X → ℤ := fun m => ⌊S.a m.1 / ρ⌋ + ⌊S.b m.2.1 / ρ⌋ - ⌊S.d m.2.2 / ρ⌋
  let key : P × Q × X → ℕ × ℕ × ℕ × ℤ := fun m => (col S.a H ρ m.1, col S.b H ρ m.2.1, col S.d H ρ m.2.2, kd m)
  have maps : ∀ m ∈ M3, key m ∈ C := fun m hm => by
    have a1 := col_le S.a S.ia H ρ ρ0 m.1
    have a2 := col_le S.b S.ib H ρ ρ0 m.2.1
    have a3 := col_le S.d S.id H ρ ρ0 m.2.2
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a1), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a2), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a3), mem_Icc.mpr ?_⟩⟩⟩
    have s1 := S.s_pos (hM (h1 hm))
    have s2 := (h3 m hm).2.2.2
    have e : S.s m / ρ = S.a m.1 / ρ + S.b m.2.1 / ρ - S.d m.2.2 / ρ := by unfold s; ring
    have s3 : 0 < S.s m / ρ := div_pos s1 ρ0
    have s4 : S.s m / ρ ≤ 256 := by rw [div_le_iff₀ ρ0]; exact s2
    have f1 := Int.floor_le (S.a m.1 / ρ); have f2 := Int.lt_floor_add_one (S.a m.1 / ρ)
    have f3 := Int.floor_le (S.b m.2.1 / ρ); have f4 := Int.lt_floor_add_one (S.b m.2.1 / ρ)
    have f5 := Int.floor_le (S.d m.2.2 / ρ); have f6 := Int.lt_floor_add_one (S.d m.2.2 / ρ)
    constructor
    · have : ((-3 : ℤ) : ℝ) < ((kd m : ℤ) : ℝ) := by simp only [kd]; push_cast; linarith
      have := Int.cast_lt.mp this; show -2 ≤ kd m; omega
    · have : ((kd m : ℤ) : ℝ) < ((259 : ℤ) : ℝ) := by simp only [kd]; push_cast; linarith
      have := Int.cast_lt.mp this; show kd m ≤ 258; omega
  obtain ⟨z, _, hz⟩ : ∃ z ∈ C, M3.card ≤ C.card * (M3.filter fun m => key m = z).card := by
    by_contra hh; push Not at hh
    have := card_eq_sum_card_fiberwise (f := key) (s := M3) (t := C) maps
    have l : ∑ z ∈ C, C.card * (M3.filter fun m => key m = z).card < ∑ z ∈ C, M3.card := sum_lt_sum_of_nonempty (card_pos.mp Cp) hh
    rw [← mul_sum, ← this, sum_const, smul_eq_mul] at l
    exact lt_irrefl _ l
  refine ⟨fun p => ⌊S.a p / ρ⌋, fun q => ⌊S.b q / ρ⌋, fun x => ⌊S.d x / ρ⌋ + z.2.2.2, M3.filter fun m => key m = z, (filter_subset _ _).trans h1, ?_, fun m hm => ?_, fun m hm m' hm' => ?_⟩
  · have : (M3.card : ℝ) ≤ C.card * (M3.filter fun m => key m = z).card := by exact_mod_cast hz
    rw [div_mul_eq_mul_div, div_le_iff₀ Cp']; linarith
  · have := congrArg (fun t => t.2.2.2) (mem_filter.mp hm).2
    simp only [key, kd] at this; dsimp only; omega
  · obtain ⟨a1, a2⟩ := mem_filter.mp hm
    obtain ⟨b1, b2⟩ := mem_filter.mp hm'
    have e := a2.trans b2.symm
    simp only [key, Prod.mk.injEq] at e
    obtain ⟨g1, g2, g3, _⟩ := h3 m a1
    obtain ⟨g1', g2', g3', _⟩ := h3 m' b1
    exact ⟨fun h => col_inj S.a S.ia H ρ g1 g1' h e.1, fun h => col_inj S.b S.ib H ρ g2 g2' h e.2.1, fun h => col_inj S.d S.id H ρ g3 g3' (by dsimp only at h; omega) e.2.2.1⟩

end Sys
end Shapes.MThree
#print axioms Shapes.MThree.Sys.ints
