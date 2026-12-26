import TwoPolygons.Final

/-!
# The signed value of one tetrahedron is at most 1
-/
open Finset Topology TwoPolygons

namespace Shapes

lemma abs_cov_le (a b c d z : V4) : |cov a b c d z| ≤ 1 := by
  unfold cov
  split_ifs
  · rcases SignType.sign (D a b c d) with _ | _ | _ <;> simp
  · simp

end Shapes
