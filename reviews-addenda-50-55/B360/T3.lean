import BelowSixth.Final
open Lean
run_cmd do
  let env ← getEnv
  let mine (r : Name) := r == `BelowSixth || r == `LeanShapes || r == `TwoPolygons
  let mut nm : Nat := 0
  let mut nc : Nat := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if mine m.getRoot then
      nm := nm + 1
      for c in d.constants do
        nc := nc + 1
        let isAx := match c with | ConstantInfo.axiomInfo _ => true | ConstantInfo.opaqueInfo _ => true | _ => false
        if isAx || c.isUnsafe || c.isPartial then bad := bad.push c.name
  logInfo s!"project modules {nm}, constants {nc}, axiom/opaque/unsafe/partial: {bad.size} {bad.toList.take 30}"
