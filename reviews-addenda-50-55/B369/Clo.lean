import MThree.M3
open Lean
run_cmd do
  let e ← getEnv
  let ms := e.header.moduleNames.filter fun m => !(#[`Mathlib,`Lean,`Init,`Std,`Batteries,`Aesop,`Qq,`ProofWidgets,`ImportGraph,`LeanSearchClient,`Plausible,`Lake].contains m.getRoot)
  logInfo m!"{ms}"
  for m in ms do for n in (e.header.moduleData[(e.getModuleIdx? m).get!]!).constNames do
    if let some (ConstantInfo.axiomInfo _) := e.find? n then logInfo m!"AXIOM {n}"
