import Priced2.PriceQ
open Shapes.P707 Shapes.P707.Priced
#eval (do for e in pats114 do IO.println s!"@@ {e.2} ({e.1.n},{e.1.tets},{e.1.tris},{e.1.surf},{e.1.ring},{e.1.sides})" : IO Unit)
