import BelowSixth.ShapesR
/-! generated: every label is in the list -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shapes.P707
theorem cvR0_0 : chk TRs false 0 0 = true := by decide +kernel
theorem cvR0_1 : chk TRs false 0 1 = true := by decide +kernel
theorem cvR0_2 : chk TRs false 0 2 = true := by decide +kernel
theorem cvR0_3 : chk TRs false 0 3 = true := by decide +kernel
theorem cvR0_4 : chk TRs false 0 4 = true := by decide +kernel
theorem cvR1_0 : chk TRs false 1 0 = true := by decide +kernel
theorem cvR1_1 : chk TRs false 1 1 = true := by decide +kernel
theorem cvR1_2 : chk TRs false 1 2 = true := by decide +kernel
theorem cvR1_3 : chk TRs false 1 3 = true := by decide +kernel
theorem cvR1_4 : chk TRs false 1 4 = true := by decide +kernel
theorem cvR2_0 : chk TRs false 2 0 = true := by decide +kernel
theorem cvR2_1 : chk TRs false 2 1 = true := by decide +kernel
theorem cvR2_2 : chk TRs false 2 2 = true := by decide +kernel
theorem cvR2_3 : chk TRs false 2 3 = true := by decide +kernel
theorem cvR2_4 : chk TRs false 2 4 = true := by decide +kernel
theorem cvR3_0 : chk TRs false 3 0 = true := by decide +kernel
theorem cvR3_1 : chk TRs false 3 1 = true := by decide +kernel
theorem cvR3_2 : chk TRs false 3 2 = true := by decide +kernel
theorem cvR3_3 : chk TRs false 3 3 = true := by decide +kernel
theorem cvR3_4 : chk TRs false 3 4 = true := by decide +kernel
theorem cvR4_0 : chk TRs false 4 0 = true := by decide +kernel
theorem cvR4_1 : chk TRs false 4 1 = true := by decide +kernel
theorem cvR4_2 : chk TRs false 4 2 = true := by decide +kernel
theorem cvR4_3 : chk TRs false 4 3 = true := by decide +kernel
theorem cvR4_4 : chk TRs false 4 4 = true := by decide +kernel
theorem cvR (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) : chk TRs false a b = true := by
  interval_cases a <;> interval_cases b
  exacts [cvR0_0, cvR0_1, cvR0_2, cvR0_3, cvR0_4, cvR1_0, cvR1_1, cvR1_2, cvR1_3, cvR1_4, cvR2_0, cvR2_1, cvR2_2, cvR2_3, cvR2_4, cvR3_0, cvR3_1, cvR3_2, cvR3_3, cvR3_4, cvR4_0, cvR4_1, cvR4_2, cvR4_3, cvR4_4]
end Shapes.P707
#print axioms Shapes.P707.cvR
