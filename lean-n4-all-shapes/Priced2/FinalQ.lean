import Priced2.PriceQ
import Priced2.C2Free
import Priced2.C2CoverP
import Priced2.C2CoverR
import Priced.FinalP

/-!
# P882: (H) for CERT2 is a theorem, and with it the bound `|d| ≤ (1/6 - 3.11e-5) V²`
-/
open Finset TwoPolygons AutoP
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Shapes.P707.Priced.D2

/-- `wI1` (of CERT2) is 10^7 times the weights of CERT2 -/
theorem wI1_fits : wI1.Fits 10000000 Q.cert2 := by
  constructor <;> simp only [wI1, Q.cert2] <;> norm_num

/-- which pattern of the list belongs to which row of the finite check -/
def ix : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,15,15,15,15,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,37,37,38,39,40,41,41,41,41,41,41,42,43,44,45,45,46,46,46,47,48,48,48,48,49,50,50,50,50,50,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,65,65,65,65,66,67,67,67,67,67,68,68,68,68,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113]

/-- the 149 rows of the finite check are patterns of the proved list, and the damage allowed there is the price minus 1 -/
theorem D1_pats : (List.range 149).map (fun k => (D1.PO k, D1.PR k + 1)) = ix.map (fun i => pats114.getD i (⟨0, [], [], [], [], []⟩, 0)) := rfl

theorem ix_lt : ix.all (fun i => Nat.blt i 114) = true := by decide

lemma D1_mem {k : ℕ} (h : k < 149) : (D1.PO k, D1.PR k + 1) ∈ pats114 := by
  have h1 : (D1.PO k, D1.PR k + 1) ∈ (List.range 149).map (fun k => (D1.PO k, D1.PR k + 1)) :=
    List.mem_map_of_mem (f := fun k => (D1.PO k, D1.PR k + 1)) (List.mem_range.mpr h)
  rw [D1_pats] at h1
  obtain ⟨i, hi, e⟩ := List.mem_map.mp h1
  have hi : i < 114 := Nat.blt_eq.mp (List.all_eq_true.mp ix_lt i hi)
  rw [← e]
  have : i < pats114.length := hi
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem this

lemma mn_ok : ∀ b s k, Claim (nth [] T0) b s k → ((nth 0 MN0 b : ℕ) : ℤ) ≤ k := by
  intro b s k h
  by_cases hb : b < 80
  · exact low_use (List.all_eq_true.mp MN0_ok b (List.mem_range.mpr hb)) h
  · obtain ⟨x, hx, _⟩ := h
    rw [nth_big [] T0 (by rw [T0_len]; omega)] at hx; simp at hx

/-- the forms, one list for each damage -/
def SPt (δ : ℕ) : Tr (List Shp) := match δ with | 0 => TP0s | 1 => TP1s | _ => TP2s
def SRt (δ : ℕ) : Tr (List Shp) := match δ with | 0 => TR0s | 1 => TR1s | _ => TR2s

theorem SPt_ok : ∀ δ ≤ 2, ∀ s ∈ (SPt δ).flat, shpOkQ D1 δ s = true ∧ AutoP.okP T0 Z0 V1 s.g = true := by
  intro δ h; interval_cases δ
  exacts [TP0s_ok, TP1s_ok, TP2s_ok]
theorem SRt_ok : ∀ δ ≤ 2, ∀ s ∈ (SRt δ).flat, shpOkQ D1 δ s = true ∧ AutoP.okR 8706059 V1 s.g = true := by
  intro δ h; interval_cases δ
  exacts [TR0s_ok, TR1s_ok, TR2s_ok]
theorem SPt_cv (a b : ℕ) (ha : a = 1 ∨ a = 2) (hb : b ≤ 4) : ∀ δ : ℕ, δ ≤ 2 → chkQ wI1 50000000 (10000000 * (δ : ℤ)) (SPt δ) true a b = true := by
  intro δ h; interval_cases δ
  exacts [cvP0 a b ha hb, cvP1 a b ha hb, cvP2 a b ha hb]
theorem SRt_cv (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) : ∀ δ : ℕ, δ ≤ 2 → chkQ wI1 50000000 (40000000 + 10000000 * (δ : ℤ)) (SRt δ) false a b = true := by
  intro δ h; interval_cases δ
  exacts [cvR0 a b ha hb, cvR1 a b ha hb, cvR2 a b ha hb]

variable {X : Finset V5} {C : V5 → V4} {p q : V5}

/-- **(H) of P881 for CERT2.** -/
theorem hfin_cert2 : HFin Q.cert2 LCert2 := by
  classical
  intro X C p q s dm _ hdm
  have tr := ball_tree s.hX s.h8 s.hall s.hp s.hq s.hpq s.deg
  have hG : ∀ {S : Finset V5}, S ∈ gdQ X C p q dm (ball X p q) → CleanAt X C p q S ∧ dm S ≤ 2 := fun h => (mem_gdQ.mp h).2
  have cx : CxQ X C p q dm wI1 10000000 50000000 D1 (nth [] T0) MN0 Z0 (fun δ => (SPt δ).flat) (fun δ => (SRt δ).flat) 40000000 :=
    { hX := s.hX, h8 := s.h8, hall := s.hall, gn := s.gen, hp := s.hp, hq := s.hq, hpq := s.hpq, tr := tr
      no := by
        intro k hk ω φ hw ho hc hs hn hle
        have := hdm (part φ (D1.PO k)) (D1.PR k + 1) ⟨hs.trans gdQ_sub, hn, hc, fun S hS a ha => (hG (hs hS)).1 a ha, Or.inl ⟨_, D1_mem hk, rfl, ω, φ, hw, ho, rfl⟩⟩
        omega
      ty := by
        intro p' q' a b c d ω tp tq L hR hw hF R ok hS hg
        by_contra bad
        rw [Bool.not_eq_true] at bad
        have cl : CleanOn X C p q {{a, b, c, d}} := fun S hS => by rw [mem_singleton.mp hS]; exact hg.1
        have hb : badTy X C p' q' {{a, b, c, d}} := ⟨ω, a, b, c, d, L, hw, rfl, hF, Rel.weak R, ok, bad⟩
        have := hdm {{a, b, c, d}} 3 ⟨singleton_subset_iff.mpr hS, singleton_nonempty _, conn_single _, cl, Or.inr ⟨rfl, by
          rcases hR.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl hb, Or.inr hb]⟩⟩
        rw [sum_singleton] at this; have := hg.2; omega
      dk := D1_ok
      mn := mn_ok
      sp := fun δ hδ sh hs => ⟨(SPt_ok δ hδ sh hs).1, fun i hi => okP_use V1_ok (SPt_ok δ hδ sh hs).2 hi⟩
      sr := fun δ hδ sh hs => ⟨(SRt_ok δ hδ sh hs).1, fun i hi => okR_use V1_ok (SRt_ok δ hδ sh hs).2 hi⟩
      cp := fun δ hδ L ok ty nr f0 f1 f2 f3 l0 => chkQ_use (en := true) (SPt_cv _ _ l0 (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega) δ hδ) ok ty nr f0 f1 f2 f3 (Or.inl rfl)
      cr := fun δ hδ L ok ty nr f0 f1 f2 f3 hg => chkQ_use (en := false) (SRt_cv _ _ (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega) (by
        simp only [okL, Bool.and_eq_true, Nat.ble_eq] at ok; omega) δ hδ) ok ty nr f0 f1 f2 f3 (Or.inr hg)
      fp := fun L x e ow h4 f0 f1 f2 f3 l0 fv => freeE_use freeE1_ok ow h4 f0 f1 f2 f3 l0 fv
      fr := fun L x e ow h4 f0 f1 f2 f3 hg fv => freeR_use freeR1_ok ow h4 f0 f1 f2 f3 hg fv
      f1 := fun L ow hb => oneT_use freeR1_ok ow hb }
  have key := real_boundQ cx (by decide) (card_pos.mp (by have := card_ball s.hX s.h8 s.hp s.hq s.hpq s.hall; have := s.deg; omega))
  unfold Tw at key
  rw [sum_add_distrib, sum_ball s] at key
  have key : ((wI1.c0 : ℤ) : ℝ) ≤ _ := Int.cast_le.mpr key
  rw [wI1_fits.c0] at key
  push_cast at key
  simp only [wtI_cast wI1_fits] at key
  rw [← mul_sum, ← mul_sum, ← mul_sum] at key
  push_cast at key
  linarith

/-- **P882: shapes with all edges present, CERT2, no assumption left**: `|d| ≤ (1/6 - e/840) V²` with `e = 523987/20000000`. -/
theorem priced_bound2 : PricedBound (523987 / 20000000) := Q.cert2_from LCert2 pprice_cert2 hfin_cert2

end Shapes.P707.Priced.D2
#print axioms Shapes.P707.Priced.D2.hfin_cert2
#print axioms Shapes.P707.Priced.D2.priced_bound2
