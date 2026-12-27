import Bend.EriCount
import Bend.UPFin
import LeanShapes.Final
/-! # Facets with more than four corners: the bound for cones in `R⁵` -/
open Finset Module
namespace Shapes.Eri
variable {X : Finset V5}

open Classical in
/-- the finite set of all facets -/
noncomputable def Fs (X : Finset V5) : Finset (Finset V5) := X.powerset.filter (Fac X)

lemma mem_Fs {Q : Finset V5} : Q ∈ Fs X ↔ Fac X Q := by
  classical
  simp only [Fs, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.sub, h⟩⟩

lemma Fac.four {Q : Finset V5} (h : Fac X Q) : 4 ≤ Q.card := by
  obtain ⟨_, _, _, h⟩ := h
  have := finrank_span_finset_le_card (R := ℝ) Q
  rw [Set.finrank, h] at this
  exact this

/-- a triple of corners lies in at most two facets -/
lemma two_facets_at (hX : Pol X) {s : Finset V5} (hs : s.card = 3) : ((Fs X).filter fun Q => s ⊆ Q).card ≤ 2 := by
  by_contra! h
  obtain ⟨Q₁, h1, Q₂, h2, Q₃, h3, a, b, c⟩ := two_lt_card.mp h
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hs
  rw [mem_filter, mem_Fs] at h1 h2 h3
  exact three_facets hX h1.1 h2.1 h3.1 a b c hxy hxz hyz ⟨h1.2 (by simp), h1.2 (by simp), h1.2 (by simp)⟩
    ⟨h2.2 (by simp), h2.2 (by simp), h2.2 (by simp)⟩ ⟨h3.2 (by simp), h3.2 (by simp), h3.2 (by simp)⟩

lemma tris_card_le {Y : Finset V5} (hY : Config Y) (h5 : 5 ≤ Y.card) : ((surf Y hY h5).tris.card : ℝ) ≤ 2 * (Y.card : ℝ) ^ 2 := by
  have h1 := facets_le hY h5
  have h2 : (surf Y hY h5).tris.card ≤ 4 * (surf Y hY h5).facets.card := by
    calc _ ≤ ∑ t ∈ (surf Y hY h5).facets, (t.powersetCard 3).card := card_biUnion_le
      _ = ∑ _t ∈ (surf Y hY h5).facets, 4 := sum_congr rfl fun t ht => by rw [card_powersetCard, (surf Y hY h5).card4 t ht]; rfl
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have h3 : ((surf Y hY h5).tris.card : ℝ) ≤ 4 * ((surf Y hY h5).facets.card : ℝ) := by exact_mod_cast h2
  linarith

lemma image_inj_sub {φ : V5 → V5} (hφ : Set.InjOn φ X) {s s' : Finset V5} (h : s ⊆ X) (h' : s' ⊆ X) (e : s.image φ ⊆ s'.image φ) : s ⊆ s' := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := mem_image.mp (e (mem_image_of_mem φ ha))
  rwa [← hφ (h' hb) (h ha) hab]

/-- **The sizes of the facets.** -/
theorem sum_sizes (hX : Pol X) : ((∑ Q ∈ Fs X, (Q.card - 1) : ℕ) : ℝ) ≤ 12 * (X.card : ℝ) ^ 2 := by
  classical
  obtain ⟨r, hr⟩ := Set.countable_iff_exists_injOn.mp X.finite_toSet.countable
  obtain ⟨φ, hφ, hC, hF⟩ := pull hX r hr
  have hc : (X.image φ).card = X.card := card_image_of_injOn hφ
  have h5 : 5 ≤ (X.image φ).card := by rw [hc]; exact hX.five
  have hv : ∀ Q ∈ Fs X, ∃ v ∈ Q, ∀ u ∈ Q, r v ≤ r u := fun Q hQ =>
    exists_min_image Q r (card_pos.mp (by have := (mem_Fs.mp hQ).four; omega))
  choose! v v1 v2 using hv
  have hx : ∀ Q ∈ Fs X, ∀ u ∈ Q, ∃ x, Ed Q u x ∧ v Q ≠ x := fun Q hQ u hu => by
    have F := mem_Fs.mp hQ
    obtain ⟨x, x', h1, h2, h3⟩ := two_edges hX F.sub (by have := F.four; omega) hu
    by_cases h : v Q = x
    · exact ⟨x', h3, fun h' => h1 (h.symm.trans h')⟩
    · exact ⟨x, h2, h⟩
  choose! x x1 x2 using hx
  let E := (Fs X).sigma fun Q => Q.erase (v Q)
  let g : (Σ _ : Finset V5, V5) → Finset V5 := fun p => {v p.1, p.2, x p.1 p.2}
  have gp : ∀ p ∈ E, p.1 ∈ Fs X ∧ p.2 ∈ p.1 ∧ v p.1 ≠ p.2 ∧ g p ⊆ p.1 ∧ (g p).card = 3 := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_sigma.mp hp
    obtain ⟨h2, h3⟩ := mem_erase.mp h2
    have e := x1 _ h1 _ h3
    refine ⟨h1, h3, h2.symm, ?_, card_eq_three.mpr ⟨_, _, _, h2.symm, x2 _ h1 _ h3, e.2.2.1, rfl⟩⟩
    intro z; simp only [g, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    exacts [v1 _ h1, h3, e.2.1]
  have hE : E.card = ∑ Q ∈ Fs X, (Q.card - 1) := by
    rw [card_sigma]; exact sum_congr rfl fun Q hQ => card_erase_of_mem (v1 Q hQ)
  have h6 : E.card ≤ 6 * (E.image g).card := by
    refine card_le_mul_card_image E 6 fun s hs => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    have h3 := (gp p hp).2.2.2.2
    have hsub : (E.filter fun q => g q = g p) ⊆ ((Fs X).filter fun Q => g p ⊆ Q).sigma fun _ => g p := by
      intro q hq
      obtain ⟨hq, e⟩ := mem_filter.mp hq
      obtain ⟨a1, a2, a3, a4, _⟩ := gp q hq
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨a1, e ▸ a4⟩, ?_⟩
      rw [← e]; simp [g]
    refine (card_le_card hsub).trans ?_
    rw [card_sigma, sum_const, h3, smul_eq_mul]
    have := two_facets_at hX h3
    omega
  have h7 : (E.image g).card ≤ (surf _ hC h5).tris.card := by
    refine card_le_card_of_injOn (fun s => s.image φ) (fun s hs => ?_) (fun s hs s' hs' e => ?_)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hs)
      obtain ⟨a1, a2, a3, _⟩ := gp p hp
      refine mem_coe.mpr (mem_tris_surf.mpr ?_)
      have := hF p.1 (v p.1) p.2 (x p.1 p.2) (mem_Fs.mp a1) (v1 _ a1) (v2 _ a1) (x1 _ a1 _ a2) a3 (x2 _ a1 _ a2)
      simpa [g, image_insert, image_singleton] using this
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hs)
      obtain ⟨p', hp', rfl⟩ := mem_image.mp (mem_coe.mp hs')
      have s1 : g p ⊆ X := (gp p hp).2.2.2.1.trans (mem_Fs.mp (gp p hp).1).sub
      have s2 : g p' ⊆ X := (gp p' hp').2.2.2.1.trans (mem_Fs.mp (gp p' hp').1).sub
      exact (image_inj_sub hφ s1 s2 (le_of_eq e)).antisymm (image_inj_sub hφ s2 s1 (le_of_eq e.symm))
  have h8 := tris_card_le hC h5
  rw [hc] at h8
  have h9 : (E.card : ℝ) ≤ 6 * ((surf _ hC h5).tris.card : ℝ) := by exact_mod_cast h6.trans (Nat.mul_le_mul_left 6 h7)
  rw [← hE]; linarith

open Classical in
/-- **Facets of bounded size.** -/
theorem middle_sizes (hX : Pol X) (M : ℕ) :
    ((Fs X).filter fun Q => 5 ≤ Q.card ∧ Q.card ≤ M).card ≤ 144 * M ^ 4 * L X.card := by
  set S := (Fs X).filter fun Q => 5 ≤ Q.card ∧ Q.card ≤ M with hSd
  rcases S.eq_empty_or_nonempty with h0 | ⟨Q0, hQ0⟩
  · rw [h0]; simp
  have hS : ∀ Q ∈ S, Fac X Q ∧ 5 ≤ Q.card ∧ Q.card ≤ M := fun Q hQ => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hQ; exact ⟨mem_Fs.mp h1, h2⟩
  have M5 : 5 ≤ M := (hS Q0 hQ0).2.1.trans (hS Q0 hQ0).2.2
  set D := 12 * M ^ 3 with hD
  have D3 : 3 ≤ D := by have : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ (by omega); omega
  -- rich pairs are edges
  have hedge : ∀ Q ∈ S, ∀ a ∈ Q, ∀ b ∈ Q, Rich S (fun Q => Q) D a b → Ed Q a b := by
    intro Q hQ a ha b hb h
    obtain ⟨Q₁, h1, Q₂, h2, Q₃, h3, n1, n2, n3⟩ := two_lt_card.mp (lt_of_lt_of_le (by omega : 2 < D) h.2)
    rw [mem_filter] at h1 h2 h3
    exact edge_of_three hX (hS _ h1.1).1 (hS _ h2.1).1 (hS _ h3.1).1 n1 n2 n3 h.1 h1.2 h2.2 h3.2 (hS Q hQ).1.sub ha hb
  have ht := fun Q (hQ : Q ∈ S) => exists_triple hX (hS Q hQ).1.sub (hS Q hQ).2.1 (Rich S (fun Q => Q) D) (fun _ _ h => h.symm) (hedge Q hQ)
  choose! v v1 x y e vx vy hH using ht
  obtain ⟨r, hr, hcard⟩ := exists_order X S (fun Q hQ => (hS Q hQ).1.sub) v v1 (fun Q hQ => (hS Q hQ).2.2)
  set B := S.filter fun Q => ∀ u ∈ Q, r (v Q) ≤ r u with hBd
  have hB : B ⊆ S := filter_subset _ _
  obtain ⟨φ, hφ, hC, hF⟩ := pull hX r hr
  have hc : (X.image φ).card = X.card := card_image_of_injOn hφ
  have h5 : 5 ≤ (X.image φ).card := by rw [hc]; exact hX.five
  let τ : Finset V5 → Finset V5 := fun Q => {v Q, x Q, y Q}
  have hτ : ∀ Q ∈ S, τ Q ⊆ Q := fun Q hQ z => by
    simp only [τ, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    exacts [v1 Q hQ, (e Q hQ).1, (e Q hQ).2.1]
  have hτ3 : ∀ Q ∈ S, (τ Q).card = 3 := fun Q hQ => card_eq_three.mpr ⟨_, _, _, vx Q hQ, vy Q hQ, (e Q hQ).2.2.1, rfl⟩
  have rich : ∀ a ∈ X, ∀ b ∈ X, Rich S (fun Q => Q.image φ) D (φ a) (φ b) ↔ Rich S (fun Q => Q) D a b := by
    intro a ha b hb
    have hm : ∀ Q ∈ S, ∀ a ∈ X, φ a ∈ Q.image φ ↔ a ∈ Q := fun Q hQ a ha =>
      ⟨fun h => by obtain ⟨c, hc, hca⟩ := mem_image.mp h; rwa [← hφ ((hS Q hQ).1.sub hc) ha hca], fun h => mem_image_of_mem _ h⟩
    have : (S.filter fun Q => φ a ∈ Q.image φ ∧ φ b ∈ Q.image φ) = S.filter fun Q => a ∈ Q ∧ b ∈ Q :=
      filter_congr fun Q hQ => by rw [hm Q hQ a ha, hm Q hQ b hb]
    unfold Rich
    simp only [this, ne_eq, hφ.eq_iff ha hb]
  have core := count_core (surf _ hC h5) (planar hC h5) (Λ := L X.card)
    (fun 𝓛 h1 h2 => LinFam.card_le_L ⟨fun t ht => mem_tris_surf.mp (h1 ht), h2⟩ hC hc.le) S B hB (fun Q => Q.image φ) (M := M) (D := D)
    (fun Q hQ => card_image_le.trans (hS Q hQ).2.2) (fun Q => (τ Q).image φ)
    (fun Q hQ => ⟨image_subset_image (hτ Q (hB hQ)), mem_tris_surf.mpr (by
      have hQ' := hB hQ
      have := hF Q (v Q) (x Q) (y Q) (hS Q hQ').1 (v1 Q hQ') (mem_filter.mp hQ).2 (e Q hQ') (vx Q hQ') (vy Q hQ')
      simpa [τ, image_insert, image_singleton] using this)⟩)
    (fun s => by
      rcases (B.filter fun Q => (τ Q).image φ = s).eq_empty_or_nonempty with h | ⟨Q, hQ0⟩
      · rw [h]; simp
      obtain ⟨hQ, rfl⟩ := mem_filter.mp hQ0
      refine (card_le_card fun Q' hQ' => ?_).trans (two_facets_at hX (hτ3 Q (hB hQ)))
      obtain ⟨hQ', h'⟩ := mem_filter.mp hQ'
      refine mem_filter.mpr ⟨mem_Fs.mpr (hS Q' (hB hQ')).1, ?_⟩
      exact image_inj_sub hφ ((hτ Q (hB hQ)).trans (hS Q (hB hQ)).1.sub) (hS Q' (hB hQ')).1.sub
        (h' ▸ image_subset_image (hτ Q' (hB hQ'))))
    (fun Q hQ => by
      have hQ' := hB hQ
      have sX := (hS Q hQ').1.sub
      have hv := sX (v1 Q hQ'); have hx := sX (e Q hQ').1; have hy := sX (e Q hQ').2.1
      have irr : ∀ a, ¬ Rich S (fun Q => Q.image φ) D a a := fun a h => h.1 rfl
      have im : (τ Q).image φ = {φ (v Q), φ (x Q), φ (y Q)} := by simp [τ, image_insert, image_singleton]
      rw [im]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      have sy : ∀ a b, Rich S (fun Q => Q.image φ) D a b → Rich S (fun Q => Q.image φ) D b a := fun _ _ h => h.symm
      rcases hH Q hQ' with h | h | h | h
      · refine Or.inl ⟨⟨irr _, ?_, ?_⟩, ⟨?_, irr _, ?_⟩, ?_, ?_, irr _⟩
        · exact fun h' => h.1 ((rich _ hv _ hx).mp h')
        · exact fun h' => h.2.1 ((rich _ hv _ hy).mp h')
        · exact fun h' => h.1 ((rich _ hv _ hx).mp h'.symm)
        · exact fun h' => h.2.2 ((rich _ hx _ hy).mp h')
        · exact fun h' => h.2.1 ((rich _ hv _ hy).mp h'.symm)
        · exact fun h' => h.2.2 ((rich _ hx _ hy).mp h'.symm)
      · exact Or.inr (Or.inl ⟨fun h' => absurd rfl h', fun _ => (rich _ hv _ hx).mpr h.1, fun _ => (rich _ hv _ hy).mpr h.2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨fun _ => ((rich _ hv _ hx).mpr h.1).symm, fun h' => absurd rfl h', fun _ => (rich _ hx _ hy).mpr h.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨fun _ => ((rich _ hv _ hy).mpr h.1).symm, fun _ => ((rich _ hx _ hy).mpr h.2).symm, fun h' => absurd rfl h'⟩)))
  have h1 : D * S.card ≤ 6 * M ^ 3 * S.card + 6 * M * D ^ 2 * L X.card := by
    calc D * S.card ≤ D * (M * B.card) := Nat.mul_le_mul_left _ hcard
      _ = M * (D * B.card) := by ring
      _ ≤ M * (6 * M ^ 2 * S.card + 6 * D ^ 2 * L X.card) := Nat.mul_le_mul_left _ core
      _ = _ := by ring
  have h2 : 6 * M ^ 3 * S.card ≤ 6 * M ^ 3 * (144 * M ^ 4 * L X.card) := by
    have e1 : 6 * M * D ^ 2 * L X.card = 6 * M ^ 3 * (144 * M ^ 4 * L X.card) := by rw [hD]; ring
    have e2 : D * S.card = 6 * M ^ 3 * S.card + 6 * M ^ 3 * S.card := by rw [hD]; ring
    omega
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

open Classical in
/-- **Explicit bound**: for every `M ≥ 1`, a cone over a 4-polytope with `n` corners has at most
`144 M⁴ L(n) + 12 n²/M` facets with more than four corners. -/
theorem nonsimplex_le (hX : Pol X) {M : ℕ} (hM : 1 ≤ M) :
    (((Fs X).filter fun Q => 4 < Q.card).card : ℝ) ≤ 144 * (M : ℝ) ^ 4 * L X.card + 12 * (X.card : ℝ) ^ 2 / M := by
  have h1 := middle_sizes hX M
  have h2 := sum_sizes hX
  have h3 : M * ((Fs X).filter fun Q => M < Q.card).card ≤ ∑ Q ∈ Fs X, (Q.card - 1) := by
    calc _ = ∑ _Q ∈ (Fs X).filter fun Q => M < Q.card, M := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Q ∈ (Fs X).filter fun Q => M < Q.card, (Q.card - 1) := sum_le_sum fun Q hQ => by have := (mem_filter.mp hQ).2; omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have h4 : ((Fs X).filter fun Q => 4 < Q.card).card ≤ ((Fs X).filter fun Q => 5 ≤ Q.card ∧ Q.card ≤ M).card + ((Fs X).filter fun Q => M < Q.card).card := by
    refine (card_le_card fun Q hQ => ?_).trans (card_union_le _ _)
    obtain ⟨a, b⟩ := mem_filter.mp hQ
    rcases le_or_gt Q.card M with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨a, b, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨a, h⟩)
  have m0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h5 : (((Fs X).filter fun Q => M < Q.card).card : ℝ) ≤ 12 * (X.card : ℝ) ^ 2 / M := by
    rw [le_div_iff₀ m0]
    calc _ = ((M * ((Fs X).filter fun Q => M < Q.card).card : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := (Nat.cast_le.mpr h3).trans h2
  have h6 : ((((Fs X).filter fun Q => 5 ≤ Q.card ∧ Q.card ≤ M).card : ℕ) : ℝ) ≤ 144 * (M : ℝ) ^ 4 * L X.card := by exact_mod_cast h1
  have h7 : ((((Fs X).filter fun Q => 4 < Q.card).card : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h4
  push_cast at h7
  linarith

open Classical in
/-- **The bound for cones.** -/
theorem cone_bound {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ X : Finset V5, Pol X → n0 ≤ X.card →
    (((Fs X).filter fun Q => 4 < Q.card).card : ℝ) ≤ ε * (X.card : ℝ) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (24 / ε)
  have m0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have M1 : 1 ≤ M := by exact_mod_cast m0
  have hl := lowstar.def (show (0 : ℝ) < ε / (288 * (M : ℝ) ^ 4) by positivity)
  obtain ⟨n0, hn⟩ := Filter.eventually_atTop.mp hl
  refine ⟨n0, fun X hX hc => ?_⟩
  have h1 := nonsimplex_le hX M1
  have h2 := hn _ hc
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
  have h3 : 144 * (M : ℝ) ^ 4 * L X.card ≤ ε / 2 * (X.card : ℝ) ^ 2 := by
    calc _ ≤ 144 * (M : ℝ) ^ 4 * (ε / (288 * (M : ℝ) ^ 4) * (X.card : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have h4 : 12 * (X.card : ℝ) ^ 2 / M ≤ ε / 2 * (X.card : ℝ) ^ 2 := by
    rw [div_le_iff₀ m0]
    have : 24 < ε * M := by rw [div_lt_iff₀ hε] at hM; linarith
    nlinarith [sq_nonneg (X.card : ℝ)]
  linarith
end Shapes.Eri
