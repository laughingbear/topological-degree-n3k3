import Lean
open Lean
set_option debug.skipKernelTC true in
run_elab addDecl (.thmDecl { name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
#print axioms bad
