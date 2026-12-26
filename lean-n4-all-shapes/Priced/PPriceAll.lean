import Priced.PriceAll
import Priced.TyQ0
import Priced.TyQ1
import Priced.TyQ2
import Priced.TyQ3
import Priced.TyQ4
import Priced.TyQ5
import Priced.TyQ6
import Priced.TyQ7
import Priced.TyQ8
import Priced.TyQ9
import Priced.TyQ10
import Priced.TyQ11
import Priced.TyQ12
import Priced.TyQ13
import Priced.TyQ14
import Priced.TyQ15
import Priced.TyQ16
import Priced.TyQ17
import Priced.TyQ18
import Priced.TyQ19
import Priced.TyQ20
import Priced.TyQ21

/-!
# P881, (P-price) complete: the 149 patterns of CERT1 AND the excluded labels of one tetrahedron
`LCert1`: the whole list.  `pprice_cert1`: (P-price) holds for it.  `cert1_from_H`: the bound now rests on (H) alone.
-/
open Finset TwoPolygons
set_option maxRecDepth 1000000

namespace Shapes.P707.Priced

variable {X : Finset V5} {C : V5 → V4} {p q : V5}

theorem TyLLP_ok : ∀ l ∈ TyLL, ∀ e ∈ l, GoodP e.1 e.2 := by
  unfold TyLL; simp only [List.forall_mem_cons]
  exact ⟨TzL0_ok, TzL1_ok, TzL2_ok, TzL3_ok, TzL4_ok, TzL5_ok, TzL6_ok, TzL7_ok, TzL8_ok, TzL9_ok, TzL10_ok, TzL11_ok, TzL12_ok, TzL13_ok, TzL14_ok, TzL15_ok, TzL16_ok, TzL17_ok, TzL18_ok, TzL19_ok, TzL20_ok, TzL21_ok, by simp⟩

/-- a tetrahedron `abcd` of the star with a label that the type table excludes -/
def badTy (X : Finset V5) (C : V5 → V4) (p q : V5) (O : Finset (Finset V5)) : Prop :=
  ∃ (ω : ℝ) (a b c d : V5) (L : NL), ω * ω = 1 ∧ O = {{a, b, c, d}} ∧ Fm ω X p q a b c d ∧ RelW X C p q a b c d L ∧ okL L = true ∧ tyOK L = false

/-- the whole list: 149 patterns with their prices; excluded labels of one tetrahedron with price 3 (ends in either order) -/
def LCert1 : PatList := ⟨fun X C p q O r => occ149 X C p q O r ∨ (r = 3 ∧ (badTy X C p q O ∨ badTy X C q p O)), by
  rintro X C p q O r (h | ⟨rfl, _⟩)
  · exact L149.le3 X C p q O r h
  · exact le_rfl⟩

lemma badTy_price (s : Star X C p q) {O : Finset (Finset V5)} (hC : CleanOn X C p q O) (h : badTy X C p q O) : 3 ≤ ∑ S ∈ O, dmg X C p q S := by
  obtain ⟨ω, a, b, c, d, L, hw, rfl, hF, R, hL, bad⟩ := h
  rw [sum_singleton]
  by_contra lt
  have := tyP_ok TyLLP_ok s hw hF R hL (hC _ (mem_singleton_self _)) (by omega)
  rw [bad] at this; cases this

/-- **(P-price) holds for the whole list of CERT1.** -/
theorem pprice_cert1 : PPrice LCert1 := by
  rintro X C p q s O r ⟨h1, h2, h3, hC, h | ⟨rfl, h | h⟩⟩
  · exact price149 X C p q s O r ⟨h1, h2, h3, hC, h⟩
  · exact badTy_price s hC h
  · exact (badTy_price s.symm hC.symm h).trans (le_of_eq (sum_congr rfl fun S _ => dmg_comm s.hX S))

/-- **The bound `|d| ≤ (1/6 - 1.54e-5) V²` from (H) alone.**  (H) is still an ASSUMPTION. -/
theorem cert1_from_H (hH : HFin cert1 LCert1) : PricedBound (32347 / 2500000) := cert1_from LCert1 pprice_cert1 hH

end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.pprice_cert1
#print axioms Shapes.P707.Priced.cert1_from_H
