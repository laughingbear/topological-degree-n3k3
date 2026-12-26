import Priced.CovP
import Priced.C1Table
/-! P881, (H), CERT1: the checks for free tetrahedra and for a single tetrahedron -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shapes.P707.Priced
open AutoP
theorem freeE1_ok : freeE wI1 10000000 20000000 MN0 (nth [] T0) Z0 = true := by decide +kernel
theorem freeR1_ok : freeR wI1 10000000 20000000 MN0 = true := by decide +kernel
end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.freeE1_ok
#print axioms Shapes.P707.Priced.freeR1_ok
