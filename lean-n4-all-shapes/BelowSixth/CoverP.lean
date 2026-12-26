import BelowSixth.ShapesP
/-! generated: every label is in the list -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shapes.P707
theorem cvP1_0 : chk TPs true 1 0 = true := by decide +kernel
theorem cvP1_1 : chk TPs true 1 1 = true := by decide +kernel
theorem cvP1_2 : chk TPs true 1 2 = true := by decide +kernel
theorem cvP1_3 : chk TPs true 1 3 = true := by decide +kernel
theorem cvP1_4 : chk TPs true 1 4 = true := by decide +kernel
theorem cvP2_0 : chk TPs true 2 0 = true := by decide +kernel
theorem cvP2_1 : chk TPs true 2 1 = true := by decide +kernel
theorem cvP2_2 : chk TPs true 2 2 = true := by decide +kernel
theorem cvP2_3 : chk TPs true 2 3 = true := by decide +kernel
theorem cvP2_4 : chk TPs true 2 4 = true := by decide +kernel
theorem cvP (a b : ℕ) (ha : a = 1 ∨ a = 2) (hb : b ≤ 4) : chk TPs true a b = true := by
  rcases ha with rfl | rfl <;> interval_cases b
  exacts [cvP1_0, cvP1_1, cvP1_2, cvP1_3, cvP1_4, cvP2_0, cvP2_1, cvP2_2, cvP2_3, cvP2_4]
end Shapes.P707
#print axioms Shapes.P707.cvP
