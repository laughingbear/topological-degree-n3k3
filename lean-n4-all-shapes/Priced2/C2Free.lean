import Priced2.C2Table
/-! generated: free tetrahedra (three units or an unclean triangle) and a single tetrahedron -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shapes.P707.Priced.D2
open Shapes.P707
open AutoP
theorem freeE1_ok : freeE wI1 30000000 50000000 MN0 (nth [] T0) Z0 = true := by decide +kernel
theorem freeR1_ok : freeR wI1 30000000 50000000 MN0 = true := by decide +kernel
end Shapes.P707.Priced.D2
