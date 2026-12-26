import StraightSph.Final
open Lean in
run_cmd do
  let env ← getEnv
  let mut ax : Array Name := #[]; let mut inst : Array Name := #[]; let mut nn : Nat := 0; let mut mods : Array Name := #[]
  for (m, md) in env.header.moduleNames.zip env.header.moduleData do
    if (`StraightSph).isPrefixOf m || (`TwoPolygons).isPrefixOf m || (`LeanShapes).isPrefixOf m then
      mods := mods.push m
      for (n, c) in md.constNames.zip md.constants do
        nn := nn + 1
        if let ConstantInfo.axiomInfo _ := c then ax := ax.push n
        if c.isUnsafe || c.isPartial then ax := ax.push n
        if (← Elab.Command.liftCoreM (Meta.isInstance n)) then inst := inst.push n
  logInfo m!"modules {mods}\nconstants {nn}\naxioms/unsafe/partial {ax}\ninstances {inst}"
