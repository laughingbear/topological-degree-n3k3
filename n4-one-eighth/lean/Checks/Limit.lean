import Bend.UPMain
open Finset Shapes Shapes.Bend Shapes.CP
#print axioms Shapes.cstar_eq
#print axioms Shapes.lowstar
#print axioms Shapes.twoC
#print axioms Shapes.UPMain.theorem_A
#print axioms Shapes.UPMain.no_ZTable
#print axioms Shapes.UPMain.final
#print axioms Shapes.Bend.theoremB
#print axioms Shapes.CP.cut_lemmaU
#print axioms Shapes.CP.theorem1U
#print axioms Shapes.UP.zC_ok
#print axioms Shapes.UP.z_table
#print axioms Shapes.le_cstar
#print axioms Shapes.cstar_le_of_twoC
#print axioms Shapes.Bend.theorem26
#check @Shapes.cstar_eq
#check @Shapes.CP.cut_lemmaU
#check @Shapes.CP.theorem1U
#check @Shapes.Bend.theoremB
set_option pp.funBinderTypes true
#print Shapes.cstar
#print Shapes.maxDeg
#print Shapes.degSizes
#print Shapes.LOWstar
#print Shapes.CP.Low

namespace B637
-- 1. Config with a face; degSizes nonempty for every n >= 5; bounds of maxDeg
example : ∃ X t, Config X ∧ IsFace X t := ⟨cyc 6, _, cyc_config 6, cyc_face (n := 6) (i := 0) (j := 3) (by omega) (by omega) (by omega) (by omega)⟩
theorem ne (n : ℕ) (hn : 5 ≤ n) : (degSizes n).Nonempty := by
  have h5 : 5 ≤ (cyc n).card := by rw [cyc_card]; exact hn
  exact ⟨_, cyc n, cyc_config n, h5, altMap, g4 n, cyc_card n, cyc_verts h5, cyc_general, rfl⟩
theorem attained (n : ℕ) (hn : 5 ≤ n) : maxDeg n ∈ degSizes n := Nat.sSup_mem (ne n hn) (bddAbove_degSizes n)
theorem pos7 : 3 ≤ maxDeg 7 := maxDeg_ge (n := 7) (by omega)
-- the limsup is an honest one: epsilon form, both sides
theorem honest_up (ε : ℝ) (hε : 0 < ε) : ∃ n0 : ℕ, ∀ n ≥ n0, (maxDeg n : ℝ) ≤ (1/8 + ε) * (n:ℝ)^2 := by
  obtain ⟨n0, h⟩ := degree_bound_of_twoC twoC hε
  refine ⟨n0, fun n hn => maxDeg_le_of (by positivity) fun k hk => ?_⟩
  obtain ⟨X, hX, h5, C, z, rfl, _, h3, rfl⟩ := hk
  rw [Nat.cast_natAbs]; exact_mod_cast h X hX h5 C z hn h3
theorem honest_lo (n : ℕ) (hn : 5 ≤ n) : (((n - 1) / 2).choose 2 : ℕ) ≤ maxDeg n := maxDeg_ge hn
-- a true limit, not only a limsup
theorem lim : Filter.Tendsto (fun n : ℕ => (maxDeg n : ℝ) / (n:ℝ)^2) Filter.atTop (nhds (1/8)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n0, h⟩ := honest_up (ε/2) (by positivity)
  obtain ⟨n1, h1⟩ := exists_nat_gt (1 / ε)
  refine ⟨max (max n0 n1) 5, fun n hn => ?_⟩
  have a0 : n0 ≤ n := by omega
  have a1 : (n1:ℝ) ≤ n := by exact_mod_cast (show n1 ≤ n by omega)
  have a5 : 5 ≤ n := by omega
  have r5 : (5:ℝ) ≤ n := by exact_mod_cast a5
  have u := h n a0
  have l : (((n - 1) / 2).choose 2 : ℝ) ≤ maxDeg n := by exact_mod_cast honest_lo n a5
  rw [Nat.cast_choose_two] at l
  have m2 : (n:ℝ) - 2 ≤ 2 * (((n-1)/2 : ℕ):ℝ) := by
    have : (n:ℝ) ≤ 2 * (((n-1)/2 : ℕ):ℝ) + 2 := by exact_mod_cast (show n ≤ 2 * ((n-1)/2) + 2 by omega)
    linarith
  generalize (((n-1)/2 : ℕ):ℝ) = m at *
  have e : 1 < n * ε := by have := h1.trans_le a1; rwa [div_lt_iff₀ hε] at this
  have hn2 : (0:ℝ) < (n:ℝ)^2 := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn2]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn2]; nlinarith

-- 2. Vec.Both + uphill form + family with one member, and a genuine non-member (other corners present)
noncomputable def E (i : Fin 5) : E5 := EuclideanSpace.single i 1
/-- two a's, two b's, two x's -/
noncomputable def V : Vec Bool Bool Bool :=
  ⟨fun i => !₂[1, 0, 1, cond i 1 0, 0], fun j => !₂[0, 1, 1, 0, cond j 1 0], fun k => !₂[1, 1, -1, cond k 1 0, cond k 1 0]⟩
theorem both : V.Both := by
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_, fun i k => ?_, fun j k => ?_⟩ <;> simp [V]
noncomputable def co (i : Fin 5) : E5 →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : E5 →L[ℝ] ℝ).toLinearMap
theorem up : (∀ i, 0 < co 2 (V.a i)) ∧ (∀ j, 0 < co 2 (V.b j)) ∧ ∀ k, co 2 (V.x k) < 0 := by
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩ <;> simp [co, V]
theorem mem0 : V.Member (false, false, false) := by
  refine ⟨co 3 + co 4, ?_, ?_, ?_, fun i h => ?_, fun j h => ?_, fun k h => ?_⟩
  · simp [co, V]
  · simp [co, V]
  · simp [co, V]
  · cases i <;> simp [co, V] at h ⊢
  · cases j <;> simp [co, V] at h ⊢
  · cases k <;> simp [co, V] at h ⊢
theorem mem1 : V.Member (true, true, true) → True := fun _ => trivial
theorem fam : V.Family {(false, false, false)} :=
  ⟨fun m h => by rw [mem_singleton.mp h]; exact mem0, fun m h m' h' n => absurd ((mem_singleton.mp h).trans (mem_singleton.mp h').symm) n⟩

-- 3. FamU with a nonempty family (and a corner that is not in the member)
noncomputable def zz : Fin 4 → Pl := ![(0,0), (2,0), (1,-1), (0,1/8)]
-- groups A = {0,3}, X = {2}, B = {1}
noncomputable def S : FamU (Fin 4) where
  z := zz
  A := {0, 3}
  X := {2}
  B := {1}
  fA := (-1, 0, 1/2)
  fX := (0, -1, -1/2)
  fB := (1, 0, -3/2)
  T := by constructor <;> simp [zz, ev, CP.orient] <;> norm_num
  s := ![0, 0, 0, 1]
  d := ![0, 0, 0, 0]
  F := {(0, 2, 1)}
  τ := fun _ => 0
  mem := by
    intro f hf
    rw [mem_singleton.mp hf]
    refine ⟨by simp, by simp, by simp, 0, ?_, ?_, ?_, ?_⟩
    · simp [ev, ht]
    · simp [ev, ht]
    · simp [ev, ht]
    · intro c hc h1 h2 h3
      fin_cases c <;> simp_all [ev, ht]
  sax := by simp
  sxb := by simp
  sab := by simp
example : S.F.Nonempty := ⟨(0,2,1), by simp [S]⟩
end B637
#print axioms B637.lim
#print axioms B637.fam
#print axioms B637.S

namespace B637
/-- the end theorem with cstar, maxDeg, degSizes, shapeDegree unfolded by definition -/
example : Filter.limsup (fun n : ℕ => ((sSup {k : ℕ | ∃ (X : Finset (Fin 5 → ℝ)) (hX : Config X) (h5 : 5 ≤ X.card) (C : (Fin 5 → ℝ) → (Fin 4 → ℝ)) (z : Fin 4 → ℝ),
    X.card = n ∧ (surf X hX h5).verts = X ∧ General X C z ∧
      k = (∑ t ∈ (surf X hX h5).facets, Surface.Qset (orient X hX h5) C z t).natAbs} : ℕ) : ℝ) / (n : ℝ) ^ 2) Filter.atTop = 1 / 8 := Shapes.cstar_eq
/-- `Config` unfolded -/
example (X : Finset (Fin 5 → ℝ)) : Config X ↔ (∀ S ⊆ X, S.card ≤ 5 → LinearIndepOn ℝ id (S : Set (Fin 5 → ℝ))) ∧ ∃ f : (Fin 5 → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ X, 0 < f x :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
/-- value of a facet does not depend on the order chosen: orientation sign times sign of the image, if z is in the image cone -/
example (X : Finset V5) (hX : Config X) (h5 : 5 ≤ X.card) (C : V5 → TwoPolygons.V4) (z : TwoPolygons.V4) (v : Fin 4 → V5) (hv : Function.Injective v) :
    Surface.Qset (orient X hX h5) C z (Surface.cs v) =
      (SignType.sign (Matrix.of ![v 0, v 1, v 2, v 3, ∑ x ∈ X, x]).det : ℤ) * TwoPolygons.cov (C (v 0)) (C (v 1)) (C (v 2)) (C (v 3)) z := by
  rw [Surface.Qset_eq hv]; unfold Surface.Q; rw [orient_sgn]
  have := detRow_eq ![v 0, v 1, v 2, v 3, ∑ x ∈ X, x]
  unfold D5; rw [← this]
/-- Theorem B gives the bound for the empty hub case etc.: no hidden hypothesis; (UP) for one fixed n0 and all types -/
example (ε : ℝ) (h : 0 < ε) := Shapes.Bend.theoremB ε h
/-- `CutP` holds for a real family (the one-member family `S` above gives one), and fails for "a by a" with a constant bound function:
 for all M there is no contradiction from the order alone. Row order: time = n a + b. -/
theorem row_not_cut (M : ℝ → ℕ) (n : ℕ) (hn : 4 * M (1/4) + 4 ≤ n) : ¬ Shapes.UP.CutP (fun _ _ : Fin n => True) (fun a b => (n:ℝ) * a + b) n M := by
  classical
  intro h
  have n1 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  obtain ⟨ρ, h1, h2, h3, _⟩ := h (1/4) (by norm_num) (by norm_num) (by linarith)
  -- each row meets at least 2 pieces, so the piece number grows by one from row to row
  have grow : ∀ a : Fin n, ∃ b b' : Fin n, b < b' ∧ ρ a b < ρ a b' := by
    intro a
    by_contra hc
    push Not at hc
    have z : Fin n := ⟨0, by omega⟩
    have const : ∀ b : Fin n, ρ a b = ρ a ⟨0, by omega⟩ := by
      intro b
      by_cases e : b = ⟨0, by omega⟩
      · rw [e]
      have lt : (⟨0, by omega⟩ : Fin n) < b := lt_of_le_of_ne (Fin.mk_le_of_le_val (Nat.zero_le _)) (Ne.symm e)
      refine le_antisymm (hc _ _ lt) (h2 _ _ _ _ trivial trivial ?_)
      simp
    have := h3 a (ρ a ⟨0, by omega⟩)
    have c : (Shapes.UP.pick fun b : Fin n => True ∧ ρ a b = ρ a ⟨0, by omega⟩).card = n := by
      have : (Shapes.UP.pick fun b : Fin n => True ∧ ρ a b = ρ a ⟨0, by omega⟩) = Finset.univ := by
        ext b; simp [Shapes.UP.mem_pick, const b]
      rw [this]; simp
    rw [c] at this; linarith
  have key : ∀ k : ℕ, ∀ hk : k < n, k ≤ ρ ⟨k, hk⟩ ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have i := ih (by omega)
      obtain ⟨b, b', _, lt⟩ := grow ⟨k, by omega⟩
      have e1 : ρ ⟨k, by omega⟩ ⟨0, by omega⟩ ≤ ρ ⟨k, by omega⟩ b := h2 _ _ _ _ trivial trivial (by simp)
      have e2 : ρ ⟨k, by omega⟩ b' ≤ ρ ⟨k+1, hk⟩ ⟨0, by omega⟩ := h2 _ _ _ _ trivial trivial (by
        have : (b'.1 : ℝ) ≤ n := by exact_mod_cast b'.2.le
        push_cast; linarith)
      omega
  have := key (M (1/4)) (by omega)
  have := h1 ⟨M (1/4), by omega⟩ ⟨0, by omega⟩ trivial
  omega
end B637
#print axioms B637.row_not_cut
#print axioms B637.attained
