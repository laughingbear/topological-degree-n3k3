import Priced.C1Free
import Priced.C1CoverP
import Priced.C1CoverR
import Priced.PPriceAll

/-!
# P881: (H) for CERT1 is a theorem, and with it the bound
-/
open Finset TwoPolygons AutoP
set_option maxRecDepth 100000

namespace Shapes.P707.Priced

/-- `wI1` is 10^7 times the weights of CERT1 -/
theorem wI1_fits : wI1.Fits 10000000 cert1 := by
  constructor <;> simp only [wI1, cert1] <;> norm_num

/-- the patterns of the finite check are the 149 patterns of the proved list -/
theorem D1_pats : (List.range 149).map D1.PO = pats149.map Prod.fst := rfl

theorem prices_pos : ∀ e ∈ pats149, 1 ≤ e.2 := by
  have : (pats149.map Prod.snd).all (fun r => Nat.ble 1 r) = true := by decide +kernel
  intro e he
  exact Nat.ble_eq.mp (List.all_eq_true.mp this _ (List.mem_map_of_mem he))

lemma D1_mem {k : ℕ} (h : k < 149) : ∃ e ∈ pats149, e.1 = D1.PO k := by
  have : D1.PO k ∈ (List.range 149).map D1.PO := List.mem_map_of_mem (List.mem_range.mpr h)
  rw [D1_pats] at this
  obtain ⟨e, he, h⟩ := List.mem_map.mp this
  exact ⟨e, he, h⟩

lemma nth_big {α : Type} (d : α) (l : List α) {i : ℕ} (h : l.length ≤ i) : nth d l i = d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => simp at h
    | succ j => exact ih (by simpa using h)

lemma mn_ok : ∀ b s k, Claim (nth [] T0) b s k → ((nth 0 MN0 b : ℕ) : ℤ) ≤ k := by
  intro b s k h
  by_cases hb : b < 80
  · exact low_use (List.all_eq_true.mp MN0_ok b (List.mem_range.mpr hb)) h
  · obtain ⟨x, hx, _⟩ := h
    rw [nth_big [] T0 (by rw [T0_len]; omega)] at hx; simp at hx

variable {X : Finset V5} {C : V5 → V4} {p q : V5}

open Classical in
/-- all fan triangles, counted at their tetrahedra -/
lemma sum_ball (s : Star X C p q) (w : IW) :
    ∑ S ∈ ball X p q, nWtI w X C p q S = ∑ T ∈ fan X p q, wtI w X C p q T + ∑ T ∈ fan X q p, wtI w X C q p T := by
  have hk' : edgeDeg X q p ≠ 3 := by have := s.deg; rwa [← edgeDeg_comm s.hX s.h8 s.hp s.hq s.hpq]
  have s1 := sum_border s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg (fun T => wtI w X C p q T)
  have s2 := sum_border s.hX s.h8 s.hall s.hq s.hp s.hpq.symm hk' (fun T => wtI w X C q p T)
  rw [ball_comm (p := q) (q := p)] at s2
  unfold nWtI
  simp only [sum_add_distrib]
  rw [← s1, ← s2]

/-- **(H) of P881 for CERT1.** -/
theorem hfin_cert1 : HFin cert1 LCert1 := by
  classical
  intro X C p q s dm _ hdm
  have tr := ball_tree s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg
  have hG : ∀ {S : Finset V5}, S ∈ gd X C p q dm (ball X p q) → CleanAt X C p q S ∧ dm S = 0 := fun h => (mem_gd.mp h).2
  have cx : Cx X C p q dm wI1 10000000 20000000 D1 (nth [] T0) MN0 Z0 TPs.flat TRs.flat :=
    { hX := s.hX, h8 := s.h8, hall := s.hall, gn := s.gen, hp := s.hp, hq := s.hq, hpq := s.hpq, tr := tr
      no := by
        intro k hk ω φ hw ho hc hs hn
        obtain ⟨e, he, e1⟩ := D1_mem hk
        rw [← e1] at ho hc hs hn
        have := hdm (part φ e.1) e.2 ⟨hs.trans gd_sub, hn, hc, fun S hS a ha => (hG (hs hS)).1 a ha, Or.inl ⟨e, he, rfl, ω, φ, hw, ho, rfl⟩⟩
        rw [sum_eq_zero fun S hS => (hG (hs hS)).2] at this
        have := prices_pos e he; omega
      ty := by
        intro p' q' a b c d ω tp tq L hR hw hF R ok hS hg
        by_contra bad
        rw [Bool.not_eq_true] at bad
        have cl : CleanOn X C p q {{a, b, c, d}} := fun S hS => by rw [mem_singleton.mp hS]; exact hg.1
        have hb : badTy X C p' q' {{a, b, c, d}} := ⟨ω, a, b, c, d, L, hw, rfl, hF, Rel.weak R, ok, bad⟩
        have := hdm {{a, b, c, d}} 3 ⟨singleton_subset_iff.mpr hS, singleton_nonempty _, conn_single _, cl, Or.inr ⟨rfl, by
          rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl hb, Or.inr hb]⟩⟩
        rw [sum_singleton, hg.2] at this; omega
      dk := D1_ok
      mn := mn_ok
      sp := fun sh hs => ⟨(TPs_ok sh hs).1, fun i hi => okP_use V1_ok (TPs_ok sh hs).2 hi⟩
      sr := fun sh hs => ⟨(TRs_ok sh hs).1, fun i hi => okR_use V1_ok (TRs_ok sh hs).2 hi⟩
      cp := fun L ok ty nr f0 f1 f2 f3 l0 => chk_use (en := true) (cvP _ _ l0 (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega)) ok ty nr f0 f1 f2 f3 (Or.inl rfl)
      cr := fun L ok ty nr f0 f1 f2 f3 hg => chk_use (en := false) (cvR _ _ (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega) (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega)) ok ty nr f0 f1 f2 f3 (Or.inr hg)
      fp := fun L x e ow h4 f0 f1 f2 f3 l0 fv => freeE_use freeE1_ok ow h4 f0 f1 f2 f3 l0 fv
      fr := fun L x e ow h4 f0 f1 f2 f3 hg fv => freeR_use freeR1_ok ow h4 f0 f1 f2 f3 hg fv
      f1 := fun L ow hb => oneT_use freeR1_ok ow hb }
  have key := real_bound cx (by decide) (card_pos.mp (by have := card_ball s.hX s.h8 s.hp s.hq s.hpq s.hall; have := s.deg; omega))
  unfold Tw at key
  rw [sum_add_distrib, sum_ball s] at key
  have key : ((wI1.c0 : ℤ) : ℝ) ≤ _ := Int.cast_le.mpr key
  rw [wI1_fits.c0] at key
  push_cast at key
  simp only [wtI_cast wI1_fits] at key
  rw [← mul_sum, ← mul_sum, ← mul_sum] at key
  push_cast at key
  linarith

/-- **P881 for shapes with all edges present, CERT1, no assumption left**: `|d| ≤ (1/6 - e/840) V²` with `e = 32347/2500000`. -/
theorem priced_bound : PricedBound (32347 / 2500000) := cert1_from_H hfin_cert1

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.hfin_cert1
#print axioms Shapes.P707.Priced.priced_bound
