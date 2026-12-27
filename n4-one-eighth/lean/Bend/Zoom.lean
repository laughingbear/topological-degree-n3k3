import Bend.Seven
import Bend.StatementH

/-!
# P1065, Lemma P (a bounded picture always exists)
-/
open Finset
namespace Shapes.Bend

/-- pruning: a part in which every used value of `φ` and of `ψ` is used at least `t` times -/
lemma prune {M A B : Type} [DecidableEq M] [DecidableEq A] [DecidableEq B] (F : Finset M) (φ : M → A) (ψ : M → B) {t : ℝ} (t0 : 0 ≤ t) :
    ∃ G ⊆ F, (F.card : ℝ) - t * ((F.image φ).card + (F.image ψ).card) ≤ G.card ∧ (∀ m ∈ G, t ≤ (G.filter fun m' => φ m' = φ m).card) ∧
      ∀ m ∈ G, t ≤ (G.filter fun m' => ψ m' = ψ m).card := by
  let f : Finset M → ℝ := fun G => G.card - t * ((G.image φ).card + (G.image ψ).card)
  obtain ⟨G, hG, mx⟩ := exists_max_image F.powerset f ⟨F, mem_powerset_self F⟩
  have sG := mem_powerset.mp hG
  -- removing all members with one value of `χ`
  have step : ∀ {C : Type} [DecidableEq C] (χ : M → C), ∀ m ∈ G, (((G.filter fun m' => χ m' ≠ χ m).image χ).card : ℝ) + 1 ≤ (G.image χ).card := fun χ m hm => by
    have : (G.filter fun m' => χ m' ≠ χ m).image χ ⊆ (G.image χ).erase (χ m) := fun c hc => by
      obtain ⟨m', h', rfl⟩ := mem_image.mp hc
      exact mem_erase.mpr ⟨(mem_filter.mp h').2, mem_image_of_mem _ (mem_filter.mp h').1⟩
    have h1 := card_le_card this
    have h2 := card_erase_add_one (mem_image_of_mem χ hm)
    exact_mod_cast (by omega : ((G.filter fun m' => χ m' ≠ χ m).image χ).card + 1 ≤ (G.image χ).card)
  have mono : ∀ {C C' : Type} [DecidableEq C] [DecidableEq C'] (χ : M → C) (χ' : M → C') (m : M),
      (((G.filter fun m' => χ m' ≠ χ m).image χ').card : ℝ) ≤ (G.image χ').card := fun χ χ' m => by
    exact_mod_cast card_le_card (image_subset_image (filter_subset _ _))
  have spl : ∀ {C : Type} [DecidableEq C] (χ : M → C) (m : M), ((G.filter fun m' => χ m' = χ m).card : ℝ) + (G.filter fun m' => χ m' ≠ χ m).card = G.card := fun χ m => by
    exact_mod_cast card_filter_add_card_filter_not (s := G) (fun m' => χ m' = χ m)
  refine ⟨G, sG, ?_, fun m hm => ?_, fun m hm => ?_⟩
  · have h1 := mx F (mem_powerset_self F)
    simp only [f] at h1
    have : 0 ≤ t * (((G.image φ).card : ℝ) + (G.image ψ).card) := by positivity
    linarith
  · have h1 := mx (G.filter fun m' => φ m' ≠ φ m) (mem_powerset.mpr ((filter_subset _ _).trans sG))
    simp only [f] at h1
    have h2 := step φ m hm; have h3 := mono φ ψ m; have h4 := spl φ m
    have := mul_le_mul_of_nonneg_left (add_le_add h2 h3) t0
    linarith
  · have h1 := mx (G.filter fun m' => ψ m' ≠ ψ m) (mem_powerset.mpr ((filter_subset _ _).trans sG))
    simp only [f] at h1
    have h2 := step ψ m hm; have h3 := mono ψ φ m; have h4 := spl ψ m
    have := mul_le_mul_of_nonneg_left (add_le_add h2 h3) t0
    linarith

/-- a ball of radius `q` is covered by `9^4` balls of radius `q/2` -/
lemma cover {B : Type} (s : Finset B) (p : B → E4) (w : E4) {q k : ℝ} (hq : 0 < q) (k0 : 0 ≤ k) (hs : ∀ j ∈ s, ‖p j - w‖ < q)
    (small : ∀ z, ∀ U ⊆ s, (∀ j ∈ U, ‖p j - z‖ ≤ q / 2) → (U.card : ℝ) ≤ k) : (s.card : ℝ) ≤ 9 ^ 4 * k := by
  classical
  let f : B → Fin 4 → ℤ := fun j l => ⌊(p j - w) l / (q / 2)⌋
  let I : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Icc (-2 : ℤ) 2
  have q2 : 0 < q / 2 := by positivity
  have hf : ∀ j ∈ s, f j ∈ I := fun j hj => by
    rw [Fintype.mem_piFinset]
    intro l
    have h1 : |(p j - w) l| < q := lt_of_le_of_lt (PiLp.norm_apply_le (p j - w) l) (hs j hj)
    obtain ⟨h2, h3⟩ := abs_lt.mp h1
    refine mem_Icc.mpr ⟨Int.le_floor.mpr ?_, ?_⟩
    · rw [le_div_iff₀ q2]; push_cast; linarith
    · refine Int.lt_add_one_iff.mp (Int.floor_lt.mpr ?_)
      rw [div_lt_iff₀ q2]; push_cast; linarith
  have e : s.card = ∑ c ∈ I, (s.filter fun j => f j = c).card := card_eq_sum_card_fiberwise hf
  have cI : I.card = 625 := by simp [I]
  rw [e]; push_cast
  suffices H : ∀ c ∈ I, ((s.filter fun j => f j = c).card : ℝ) ≤ k by
    have h1 := sum_le_card_nsmul I _ k H
    rw [cI, nsmul_eq_mul] at h1; push_cast at h1
    clear_value I f
    linarith
  intro c _
  refine small (w + (q / 2) • WithLp.toLp 2 fun l => (c l : ℝ) + 1 / 2) _ (filter_subset _ _) fun j hj => ?_
  have hc := (mem_filter.mp hj).2
  have co : ∀ l, |(p j - w) l - (q / 2) * ((c l : ℝ) + 1 / 2)| ≤ q / 4 := fun l => by
    have h1 : ⌊(p j - w) l / (q / 2)⌋ = c l := congrFun hc l
    have h2 := Int.floor_le ((p j - w) l / (q / 2))
    have h3 := Int.lt_floor_add_one ((p j - w) l / (q / 2))
    rw [h1] at h2 h3
    rw [le_div_iff₀ q2] at h2
    rw [div_lt_iff₀ q2] at h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sub_sub, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have sq4 : ∀ l ∈ (univ : Finset (Fin 4)), ‖((p j - w) - (q / 2) • WithLp.toLp 2 fun l => (c l : ℝ) + 1 / 2 : E4) l‖ ^ 2 ≤ (q / 4) ^ 2 := fun l _ => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Real.norm_eq_abs]; exact co l
  refine (sum_le_card_nsmul _ _ _ sq4).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- the zoom at the points `φ` -/
lemma zoom {M A B : Type} [DecidableEq M] [DecidableEq A] [DecidableEq B] (G : Finset M) (φ : M → A) (ψ : M → B) (p : A → E4) (p' : B → E4) (z : E4) {q c e : ℝ} {n : ℕ} (hq : 0 < q) (c0 : 0 < c)
    (he : e = c / (8 * 9 ^ 4)) (inj : ∀ m ∈ G, ∀ m' ∈ G, φ m = φ m' → ψ m = ψ m' → m = m')
    (fib : ∀ m ∈ G, c / 4 * n ≤ (G.filter fun m' => φ m' = φ m).card)
    (big : e * n ≤ ((G.image φ).filter fun i => ‖p i - z‖ ≤ q).card)
    (small : ∀ z, ((((G.image ψ).filter fun j => ‖p' j - z‖ ≤ q / 2).card : ℕ) : ℝ) ≤ e * n) :
    c ^ 2 * (n : ℝ) ^ 2 / (64 * 9 ^ 4) ≤ (G.filter fun m => ‖p (φ m) - z‖ ≤ q ∧ q ≤ ‖p (φ m) + p' (ψ m)‖).card := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e0 : 0 ≤ e := by rw [he]; positivity
  set D := (G.image φ).filter fun i => ‖p i - z‖ ≤ q with hD
  have one : ∀ i ∈ D, c / 8 * n ≤ ((G.filter fun m => ‖p (φ m) - z‖ ≤ q ∧ q ≤ ‖p (φ m) + p' (ψ m)‖).filter fun m => φ m = i).card := fun i hi => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    obtain ⟨m0, hm0, rfl⟩ := mem_image.mp h1
    have hf := fib m0 hm0
    let bad := (G.filter fun m' => φ m' = φ m0).filter fun m => ¬ q ≤ ‖p (φ m) + p' (ψ m)‖
    have b1 : (bad.card : ℝ) ≤ 9 ^ 4 * (e * n) := by
      let s := (G.image ψ).filter fun j => ‖p' j - -p (φ m0)‖ < q
      have s1 := cover s p' (-p (φ m0)) hq (by positivity : 0 ≤ e * n) (fun j hj => (mem_filter.mp hj).2) fun w U hU hw =>
        le_trans (by exact_mod_cast card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp (hU hj)).1, hw j hj⟩) (small w)
      refine le_trans ?_ s1
      have mt : ∀ m ∈ bad, ψ m ∈ s := fun m hm => by
        obtain ⟨a1, a2⟩ := mem_filter.mp hm
        obtain ⟨a3, a4⟩ := mem_filter.mp a1
        refine mem_filter.mpr ⟨mem_image_of_mem _ a3, ?_⟩
        rw [sub_neg_eq_add, add_comm, ← a4]; exact not_le.mp a2
      exact_mod_cast card_le_card_of_injOn ψ mt fun m hm m' hm' h => by
        obtain ⟨a3, a4⟩ := mem_filter.mp (mem_filter.mp hm).1
        obtain ⟨a5, a6⟩ := mem_filter.mp (mem_filter.mp hm').1
        exact inj m a3 m' a5 (a4.trans a6.symm) h
    have sp : ((G.filter fun m' => φ m' = φ m0).card : ℝ) = ((G.filter fun m' => φ m' = φ m0).filter fun m => q ≤ ‖p (φ m) + p' (ψ m)‖).card + bad.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := G.filter fun m' => φ m' = φ m0) (fun m => q ≤ ‖p (φ m) + p' (ψ m)‖)).symm
    have sub : (((G.filter fun m' => φ m' = φ m0).filter fun m => q ≤ ‖p (φ m) + p' (ψ m)‖).card : ℝ) ≤
        ((G.filter fun m => ‖p (φ m) - z‖ ≤ q ∧ q ≤ ‖p (φ m) + p' (ψ m)‖).filter fun m => φ m = φ m0).card := by
      exact_mod_cast card_le_card fun m hm => by
        obtain ⟨a1, a2⟩ := mem_filter.mp hm
        obtain ⟨a3, a4⟩ := mem_filter.mp a1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨a3, by rw [a4]; exact h2, a2⟩, a4⟩
    have : 9 ^ 4 * (e * n) = c / 8 * n := by rw [he]; ring
    linarith
  have tot : (∑ i ∈ D, (((G.filter fun m => ‖p (φ m) - z‖ ≤ q ∧ q ≤ ‖p (φ m) + p' (ψ m)‖).filter fun m => φ m = i).card : ℝ)) ≤
      (G.filter fun m => ‖p (φ m) - z‖ ≤ q ∧ q ≤ ‖p (φ m) + p' (ψ m)‖).card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := G.filter fun m => ‖p (φ m) - z‖ ≤ q ∧ q ≤ ‖p (φ m) + p' (ψ m)‖) (t := D) (f := φ) fun m hm => by
      obtain ⟨a1, a2⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_image_of_mem _ a1, a2.1⟩).ge
  refine le_trans ?_ tot
  have := card_nsmul_le_sum D _ _ one
  rw [nsmul_eq_mul] at this
  refine le_trans ?_ this
  calc c ^ 2 * (n : ℝ) ^ 2 / (64 * 9 ^ 4) = e * n * (c / 8 * n) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right big (by positivity)

/-- different points of a finite set have a least distance -/
lemma gap {A : Type} [DecidableEq A] (s : Finset A) (p : A → E4) (inj : ∀ i ∈ s, ∀ j ∈ s, p i = p j → i = j) : ∃ d > 0, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ ‖p i - p j‖ := by
  rcases s.offDiag.eq_empty_or_nonempty with e | ne
  · refine ⟨1, one_pos, fun i hi j hj h => ?_⟩
    have : (i, j) ∈ s.offDiag := mem_offDiag.mpr ⟨hi, hj, h⟩
    rw [e] at this; simp at this
  · obtain ⟨w, hw, mn⟩ := exists_min_image s.offDiag (fun w => ‖p w.1 - p w.2‖) ne
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hw
    exact ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr fun h => h3 (inj _ h1 _ h2 h)), fun i hi j hj h => mn (i, j) (mem_offDiag.mpr ⟨hi, hj, h⟩)⟩

lemma tiny {A : Type} [DecidableEq A] (s : Finset A) (p : A → E4) {d r : ℝ} (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ ‖p i - p j‖) (h : 2 * r < d) (z : E4) :
    (s.filter fun i => ‖p i - z‖ ≤ r).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨h1, h2⟩ := mem_filter.mp hi
  obtain ⟨h3, h4⟩ := mem_filter.mp hj
  by_contra ne
  have := hd i h1 j h3 ne
  have h5 := norm_sub_le (p i - z) (p j - z)
  rw [sub_sub_sub_cancel_right] at h5
  linarith

/-- **Lemma P**, for a family in the sum form -/
lemma pic {M A B : Type} [DecidableEq M] [DecidableEq A] [DecidableEq B] (F : Finset M) (φ : M → A) (ψ : M → B) (p : A → E4) (p' : B → E4) {c : ℝ} {n : ℕ} (c0 : 0 < c)
    (hn : 16 * 9 ^ 4 / c ≤ n) (hA : (F.image φ).card ≤ n) (hB : (F.image ψ).card ≤ n) (big : c * (n : ℝ) ^ 2 ≤ F.card)
    (inj : ∀ m ∈ F, ∀ m' ∈ F, φ m = φ m' → ψ m = ψ m' → m = m')
    (iA : ∀ i ∈ F.image φ, ∀ j ∈ F.image φ, p i = p j → i = j) (iB : ∀ i ∈ F.image ψ, ∀ j ∈ F.image ψ, p' i = p' j → i = j) :
    ∃ (z : E4) (q : ℝ), 0 < q ∧ ∃ G ⊆ F, c ^ 2 * (n : ℝ) ^ 2 / (64 * 9 ^ 4) ≤ G.card ∧
      ((∀ m ∈ G, ‖p (φ m) - z‖ ≤ q ∧ q ≤ ‖p (φ m) + p' (ψ m)‖) ∨ ∀ m ∈ G, ‖p' (ψ m) - z‖ ≤ q ∧ q ≤ ‖p (φ m) + p' (ψ m)‖) := by
  have np : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨G, sG, cG, fA, fB⟩ := prune F φ ψ (by positivity : 0 ≤ c / 4 * n)
  have Gp : (0 : ℝ) < G.card := by
    refine lt_of_lt_of_le ?_ cG
    have h1 : (((F.image φ).card : ℝ) + (F.image ψ).card) ≤ 2 * n := by exact_mod_cast (by omega : (F.image φ).card + (F.image ψ).card ≤ 2 * n)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c / 4 * n)
    have h3 : 0 < c * (n : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨m0, hm0⟩ := card_pos.mp (by exact_mod_cast Gp : 0 < G.card)
  set e := c / (8 * 9 ^ 4) with he
  have en : 2 ≤ e * n := by
    rw [div_le_iff₀ c0] at hn
    rw [he, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have injG : ∀ m ∈ G, ∀ m' ∈ G, φ m = φ m' → ψ m = ψ m' → m = m' := fun m h m' h' => inj m (sG h) m' (sG h')
  have sA : G.image φ ⊆ F.image φ := image_subset_image sG
  have sB : G.image ψ ⊆ F.image ψ := image_subset_image sG
  let P : ℝ → Prop := fun q => ∃ z, e * n ≤ ((G.image φ).filter fun i => ‖p i - z‖ ≤ q).card ∨ e * n ≤ ((G.image ψ).filter fun j => ‖p' j - z‖ ≤ q).card
  obtain ⟨q0, q0p, hq0⟩ : ∃ q0 > 0, P q0 := by
    refine ⟨1 + ∑ i ∈ G.image φ, ‖p i‖, by positivity, 0, Or.inl ?_⟩
    rw [filter_true_of_mem fun i hi => by
      rw [sub_zero]
      have := single_le_sum (f := fun i => ‖p i‖) (fun i _ => norm_nonneg _) hi
      linarith]
    have h1 := fB m0 hm0
    have h2 : (G.filter fun m' => ψ m' = ψ m0).card ≤ (G.image φ).card :=
      card_le_card_of_injOn φ (fun m hm => mem_coe.mpr (mem_image_of_mem _ (mem_filter.mp hm).1)) fun m hm m' hm' h =>
        injG m (mem_filter.mp hm).1 m' (mem_filter.mp hm').1 h ((mem_filter.mp hm).2.trans (mem_filter.mp hm').2.symm)
    have h3 : ((G.filter fun m' => ψ m' = ψ m0).card : ℝ) ≤ (G.image φ).card := by exact_mod_cast h2
    refine le_trans ?_ (h1.trans h3)
    rw [he]; refine mul_le_mul_of_nonneg_right ?_ np.le
    exact div_le_div_of_nonneg_left c0.le (by norm_num) (by norm_num)
  obtain ⟨d1, d1p, hd1⟩ := gap (G.image φ) p fun i hi j hj => iA i (sA hi) j (sA hj)
  obtain ⟨d2, d2p, hd2⟩ := gap (G.image ψ) p' fun i hi j hj => iB i (sB hi) j (sB hj)
  have ex : ∃ k : ℕ, ¬ P (q0 / 2 ^ k) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * q0 / min d1 d2)
    have mp : 0 < min d1 d2 := lt_min d1p d2p
    have k2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
    have t : 2 * (q0 / 2 ^ k) < min d1 d2 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ mp] at hk
      nlinarith
    refine ⟨k, fun ⟨z, hz⟩ => ?_⟩
    have a1 : (((G.image φ).filter fun i => ‖p i - z‖ ≤ q0 / 2 ^ k).card : ℝ) ≤ 1 := by exact_mod_cast tiny _ p hd1 (t.trans_le (min_le_left _ _)) z
    have a2 : (((G.image ψ).filter fun i => ‖p' i - z‖ ≤ q0 / 2 ^ k).card : ℝ) ≤ 1 := by exact_mod_cast tiny _ p' hd2 (t.trans_le (min_le_right _ _)) z
    rcases hz with h | h <;> linarith
  classical
  obtain ⟨q, qp, ⟨z, hz⟩, hq2⟩ : ∃ q > 0, P q ∧ ¬ P (q / 2) := by
    have h1 := Nat.find_spec ex
    have h2 : Nat.find ex ≠ 0 := fun h => by rw [h] at h1; exact h1 (by simpa using hq0)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
    have h3 := not_not.mp (Nat.find_min ex (m := k) (by omega))
    refine ⟨q0 / 2 ^ k, by positivity, h3, ?_⟩
    rw [hk, pow_succ, ← div_div] at h1
    exact h1
  have hq2 : ∀ z, (((G.image φ).filter fun i => ‖p i - z‖ ≤ q / 2).card : ℝ) ≤ e * n ∧ (((G.image ψ).filter fun j => ‖p' j - z‖ ≤ q / 2).card : ℝ) ≤ e * n := fun z => by
    constructor
    · by_contra h; exact hq2 ⟨z, Or.inl (not_le.mp h).le⟩
    · by_contra h; exact hq2 ⟨z, Or.inr (not_le.mp h).le⟩
  rcases hz with hz | hz
  · exact ⟨z, q, qp, _, (filter_subset _ _).trans sG, zoom G φ ψ p p' z qp c0 he injG fA hz fun z => (hq2 z).2, Or.inl fun m hm => (mem_filter.mp hm).2⟩
  · refine ⟨z, q, qp, _, (filter_subset _ _).trans sG, zoom G ψ φ p' p z qp c0 he (fun m h m' h' a b => injG m h m' h' b a) fB hz fun z => (hq2 z).1, Or.inr fun m hm => ?_⟩
    obtain ⟨a1, a2⟩ := (mem_filter.mp hm).2
    exact ⟨a1, by rwa [add_comm]⟩

/-- **Lemma P of P1065** -/
theorem lemmaP : LemmaP := by
  classical
  intro c n A B X _ _ _ S g F c0 c1 hn hA hB hX hF fam big
  obtain ⟨l, h⟩ := S.sf' hF fam g.toAffineEquiv
  obtain ⟨z, q, qp, G, sG, cG, H⟩ := pic F (fun m => m.1) (fun m => m.2.1) (fun i => g (S.ahat i)) (fun j => g (S.bhat j)) c0 hn ((card_le_univ _).trans hA)
    ((card_le_univ _).trans hB) big (fun m hm m' hm' e1 e2 => by by_contra ne; exact (fam m hm m' hm' ne).1 ⟨e1, e2⟩)
    (fun i hi j _ e => by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hi
      by_contra ne
      obtain ⟨u, κ, M⟩ := h.mem m hm
      have h1 := M.a0; have h2 := M.ap j (Ne.symm ne)
      have e' : g.toAffineEquiv (S.ahat m.1) = g.toAffineEquiv (S.ahat j) := e
      rw [← e'] at h2; linarith)
    (fun i hi j _ e => by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hi
      by_contra ne
      obtain ⟨u, κ, M⟩ := h.mem m hm
      have h1 := M.b0; have h2 := M.bp j (Ne.symm ne)
      have e' : g.toAffineEquiv.linear (S.bhat m.2.1) = g.toAffineEquiv.linear (S.bhat j) := e
      rw [← e'] at h2; linarith)
  refine ⟨z, q, qp, G, sG, cG, ?_⟩
  simp only [map_add]
  exact H
end Shapes.Bend
#print axioms Shapes.Bend.lemmaP
