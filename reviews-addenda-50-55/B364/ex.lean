import Priced.FinalP
open Shapes Shapes.P707 Finset
theorem mcne {a b : ℕ} (h : a ≠ b) : mc a ≠ mc b := fun e => h (mc_inj e)
/-- two pairs {i,i+1},{j,j+1} -/
theorem fac {n i j : ℕ} (hi : i + 1 < j) (hj : j + 1 < n) : IsFacet (cyc n) {mc i, mc (i+1), mc j, mc (j+1)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_range.mpr (by omega))
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton, mc_inj.eq_iff, not_or] <;> omega
  · let a : ℝ := i
    let b : ℝ := j
    refine ⟨polyForm ![a*(a+1)*(b*(b+1)), -((2*a+1)*(b*(b+1)) + (2*b+1)*(a*(a+1))), a*(a+1) + b*(b+1) + (2*a+1)*(2*b+1), -(2*a+1)-(2*b+1), 1], ?_, ?_⟩
    all_goals
      have hp : ∀ s : ℕ, polyForm ![a*(a+1)*(b*(b+1)), -((2*a+1)*(b*(b+1)) + (2*b+1)*(a*(a+1))), a*(a+1) + b*(b+1) + (2*a+1)*(2*b+1), -(2*a+1)-(2*b+1), 1] (mc s)
        = (((s:ℝ)-a)*(s-(a+1)))*((s-b)*(s-(b+1))) := by intro s; rw [polyForm_mc]; simp; ring
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rw [hp] <;> simp [a, b]
    · intro x hx hx'
      obtain ⟨s, _, rfl⟩ := mem_image.mp hx
      simp only [mem_insert, mem_singleton, mc_inj.eq_iff, not_or] at hx'
      rw [hp]
      have pr : ∀ t : ℕ, s ≠ t → s ≠ t+1 → 0 < ((s:ℝ)-t)*(s-((t:ℝ)+1)) := by
        intro t h1 h2
        rcases lt_or_ge s t with h | h
        · have : (s:ℝ) < t := by exact_mod_cast h
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have : ((t:ℝ)+1) < s := by have : t+1 < s := by omega
                                     exact_mod_cast this
          exact mul_pos (by linarith) (by linarith)
      exact mul_pos (pr i hx'.1 hx'.2.1) (pr j hx'.2.2.1 hx'.2.2.2)
/-- pair {0,n-1} and {i,i+1} -/
theorem fac0 {n i : ℕ} (h0 : 0 < i) (hi : i + 2 < n) : IsFacet (cyc n) {mc 0, mc (n-1), mc i, mc (i+1)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_range.mpr (by omega))
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton, mc_inj.eq_iff, not_or] <;> omega
  · let a : ℝ := i
    let m : ℝ := ((n-1 : ℕ) : ℝ)
    refine ⟨polyForm ![0, m*(a*(a+1)), -(a*(a+1)) - m*(2*a+1), m + (2*a+1), -1], ?_, ?_⟩
    all_goals
      have hp : ∀ s : ℕ, polyForm ![0, m*(a*(a+1)), -(a*(a+1)) - m*(2*a+1), m + (2*a+1), -1] (mc s) = ((s:ℝ)*(m-s))*((s-a)*(s-(a+1))) := by
        intro s; rw [polyForm_mc]; simp; ring
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rw [hp] <;> simp [a, m]
    · intro x hx hx'
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      have hs := mem_range.mp hs
      simp only [mem_insert, mem_singleton, mc_inj.eq_iff, not_or] at hx'
      rw [hp]
      have s0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have s1 : (s:ℝ) < m := by simp only [m]; exact_mod_cast (show s < n-1 by omega)
      refine mul_pos (mul_pos s0 (by linarith)) ?_
      rcases lt_or_ge s i with h | h
      · have : (s:ℝ) < i := by exact_mod_cast h
        exact mul_pos_of_neg_of_neg (by simp only [a]; linarith) (by simp only [a]; linarith)
      · have : ((i:ℝ)+1) < s := by have : i+1 < s := by omega
                                   exact_mod_cast this
        exact mul_pos (by simp only [a]; linarith) (by simp only [a]; linarith)
theorem edg {n i j : ℕ} (h7 : 7 ≤ n) (h : i < j) (hj : j < n) : EdgeOf (cyc n) {mc i, mc j} := by
  have c : ({mc i, mc j} : Finset V5).card = 2 := card_pair (mcne (by omega))
  have key : ∀ t, IsFacet (cyc n) t → mc i ∈ t → mc j ∈ t → EdgeOf (cyc n) {mc i, mc j} := fun t h1 h2 h3 =>
    ⟨t, h1, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption, c⟩
  by_cases h1 : j = i + 1
  · subst h1
    by_cases h2 : i + 3 < n
    · exact key _ (fac (i := i) (j := i+2) (by omega) (by omega)) (by simp) (by simp)
    · exact key _ (fac (i := 0) (j := i) (by omega) (by omega)) (by simp) (by simp)
  · by_cases h2 : j + 1 < n
    · exact key _ (fac (i := i) (j := j) (by omega) h2) (by simp) (by simp)
    · obtain rfl : j = n - 1 := by omega
      by_cases h3 : i = 0
      · subst h3; exact key _ (fac0 (i := 1) (by omega) (by omega)) (by simp) (by simp)
      · by_cases h4 : i + 2 < n
        · exact key _ (fac0 (i := i) (by omega) h4) (by simp) (by simp)
        · omega
/-- the class of the theorem is not empty: a shape with all edges present for every n ≥ 7 -/
theorem cyc_all {n : ℕ} (h7 : 7 ≤ n) : AllEdges (cyc n) := by
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  have hi := mem_range.mp hi; have hj := mem_range.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact edg h7 h hj
  · exact absurd (by rw [h]) hab
  · rw [pair_comm]; exact edg h7 h hi
open TwoPolygons Shapes.P707.Priced
/-- the vertex map: forget the last coordinate -/
noncomputable def Cm (v : V5) : V4 := fun k => v k.castSucc
noncomputable def zm (t : ℝ) : V4 := ![1, t, t^2, t^3]
lemma Dvan (a b c d : ℝ) : D (zm a) (zm b) (zm c) (zm d) = (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c) := by
  rw [D_eq]; simp [zm]; ring
lemma Cmc (i : ℕ) : Cm (mc i) = zm i := by
  funext k; fin_cases k <;> simp [Cm, mc, zm]
lemma Dneq {a b c d : ℝ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : D (zm a) (zm b) (zm c) (zm d) ≠ 0 := by
  rw [Dvan]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1.symm) (sub_ne_zero.mpr h2.symm)) (sub_ne_zero.mpr h3.symm)) (sub_ne_zero.mpr h4.symm)) (sub_ne_zero.mpr h5.symm)) (sub_ne_zero.mpr h6.symm)
theorem cyc_gen4 (n : ℕ) : Gen4 (cyc n) Cm := by
  intro a ha b hb c hc d hd h1 h2 h3 h4 h5 h6
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  obtain ⟨k, _, rfl⟩ := mem_image.mp hc
  obtain ⟨l, _, rfl⟩ := mem_image.mp hd
  simp only [Cmc]
  have f : ∀ {x y : ℕ}, mc x ≠ mc y → (x:ℝ) ≠ y := fun h e => h (by rw [Nat.cast_injective e])
  exact Dneq (f h1) (f h2) (f h3) (f h4) (f h5) (f h6)
theorem cyc_general (n : ℕ) : General (cyc n) Cm (zm (-1)) := by
  intro a b c d hf
  have hs := hf.1; have hh4 := hf.2.1
  have nd : [a,b,c,d].Nodup := by
    have e : ({a,b,c,d} : Finset V5) = [a,b,c,d].toFinset := by simp
    rw [e] at hh4; exact Multiset.toFinset_card_eq_card_iff_nodup.mp hh4
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, or_false] at nd
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, _⟩ := nd
  obtain ⟨i, _, rfl⟩ := mem_image.mp (hs (show a ∈ _ by simp))
  obtain ⟨j, _, rfl⟩ := mem_image.mp (hs (show b ∈ _ by simp))
  obtain ⟨k, _, rfl⟩ := mem_image.mp (hs (show c ∈ _ by simp))
  obtain ⟨l, _, rfl⟩ := mem_image.mp (hs (show d ∈ _ by simp))
  have f : ∀ {x y : ℕ}, mc x ≠ mc y → (x:ℝ) ≠ y := fun h e => h (by rw [Nat.cast_injective e])
  have g : ∀ x : ℕ, (x:ℝ) ≠ -1 := fun x => by have : (0:ℝ) ≤ x := Nat.cast_nonneg x; linarith
  simp only [Cmc]
  exact ⟨Dneq (f h1) (f h2) (f h3) (f h4) (f h5) (f h6), Dneq (g _).symm (g _).symm (g _).symm (f h4) (f h5) (f h6),
    Dneq (g _) (f h2) (f h3) (g _).symm (g _).symm (f h6), Dneq (f h1) (g _) (f h3) (g _) (f h5) (g _).symm, Dneq (f h1) (f h2) (g _) (f h4) (g _) (g _)⟩
open Classical in
theorem cyc_star {n : ℕ} (h8 : 8 ≤ n) : Star (cyc n) Cm (mc 0) (mc 1) := by
  have m : ∀ i, i < n → mc i ∈ cyc n := fun i h => mem_image_of_mem _ (mem_range.mpr h)
  refine ⟨cyc_config n, by rw [cyc_card]; exact h8, cyc_all (by omega), cyc_gen4 n, m _ (by omega), m _ (by omega), mcne (by omega), ?_⟩
  have : 4 ≤ edgeDeg (cyc n) (mc 0) (mc 1) := by
    unfold edgeDeg
    let f : ℕ → Finset V5 := fun j => {mc 0, mc (0+1), mc (j+2), mc (j+2+1)}
    have := card_le_card_of_injOn (s := range 4) (t := ((cyc n).powersetCard 4).filter fun T => IsFacet (cyc n) T ∧ mc 0 ∈ T ∧ mc 1 ∈ T) f
      (by intro j hj
          have hj := mem_range.mp (mem_coe.mp hj)
          have F := fac (n := n) (i := 0) (j := j+2) (by omega) (by omega)
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨F.1, F.2.1⟩, F, by simp [f], by simp [f]⟩))
      (by intro i _ j _ e
          have h1 : mc (i+2) ∈ f j := by rw [← e]; simp [f]
          have h2 : mc (j+2) ∈ f i := by rw [e]; simp [f]
          simp only [f, mem_insert, mem_singleton, mc_inj.eq_iff] at h1 h2
          omega)
    simpa using this
  omega
/-- the theorem applied to a real example -/
theorem applied : (|shapeDegree (cyc 8) (cyc_config 8) (by rw [cyc_card]; norm_num) Cm (zm (-1))| : ℝ) ≤ (1/6 - (32347/2500000)/840) * 8^2 := by
  have := priced_bound (cyc 8) (cyc_config 8) (by rw [cyc_card]; norm_num) Cm (zm (-1)) (by rw [cyc_card]; norm_num) (cyc_all (by norm_num)) (cyc_general 8)
  have e : ((cyc 8).card : ℝ) = 8 := by rw [cyc_card]; norm_num
  simp only [e] at this; exact this
#print axioms cyc_all
#print axioms cyc_star
#print axioms applied
