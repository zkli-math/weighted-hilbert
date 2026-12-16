import Lean
import Lean.Replay

/-!
Send the stored terms of the project back to Lean's kernel in a fresh
environment containing just the dependencies. No project declaration is
imported into the destination. Only the parts without native_decide are
replayed. This optional diagnostic is independent of the proof sources.
-/

open Lean

def localModule (n : Name) : Bool :=
  n.getRoot == `WeightedHilbert || n.getRoot == `Arithmetic

def verifyModules (inputs : Array Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules (inputs.map fun n => {module := n}) {}
  let names := src.header.moduleNames
  let mut deps := #[]
  let mut mods := #[]
  for n in names, m in src.header.moduleData do
    if n.getRoot == `Verified then throw <| IO.userError "Select the kernel part only."
    if localModule n then
      mods := mods.push (n,m)
      for e in m.imports do
        unless localModule e.module || deps.contains e.module do
          deps := deps.push e.module
  let mut dst ← importModules (deps.map fun n => {module := n}) {}
  if dst.header.moduleNames.any localModule then throw <| IO.userError "Local module in base."
  if mods.isEmpty then throw <| IO.userError "No input modules."
  IO.println s!"Replaying {mods.size} modules over {dst.header.modules.size} imported dependencies."
  let mut replayed := 0
  let mut omitted := 0
  let mut shared := 0
  for (n,m) in mods do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for c in m.constants do
      if c.isUnsafe || c.isPartial then
        unless c.name.getString! == "_unsafe_rec" do
          throw <| IO.userError s!"Unexpected unsafe or partial declaration {c.name}"
        omitted := omitted + 1
        continue
      for k in c.getUsedConstantsAsSet do
        if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler,
            `Lean.reduceBool, `Lean.reduceNat].contains k then
          throw <| IO.userError s!"Unexpected dependency in {c.name} on {k}"
      if let .axiomInfo _ := c then throw <| IO.userError s!"Local axiom {c.name}"
      if let some prev := dst.toKernelEnv.find? c.name then
        -- An equation theorem may be generated in several modules with
        -- different proof terms. As at import, require identical statements.
        -- Check even the repeated proofs, under fresh names.
        let (.thmInfo a, .thmInfo b) := (c, prev)
          | throw <| IO.userError s!"Duplicate definition {c.name}"
        unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
          throw <| IO.userError s!"Incompatible declarations of {c.name}"
        let nick := Name.num `RepeatedEquation shared
        decls := decls.insert nick (.thmInfo {a with name := nick, all := [nick]})
        shared := shared + 1
        continue
      decls := decls.insert c.name c
    IO.println s!"{n}  {decls.size}"
    (← IO.getStdout).flush
    -- Start a new module with the checked kernel environment. This
    -- drops elaborator bookkeeping for private names in earlier modules.
    dst ← (Environment.ofKernelEnv dst.toKernelEnv).replay decls
    if dst.header.trustLevel != 0 then throw <| IO.userError "Expected trust level zero."
    for (key,_) in decls do
      unless (dst.toKernelEnv.find? key).isSome do throw <| IO.userError s!"Missing {key}"
    replayed := replayed + decls.size
  IO.println s!"Repeated theorems checked again with fresh names = {shared}"
  IO.println s!"Generated _unsafe_rec helpers excluded by Lean.Environment.replay = {omitted}"
  IO.println s!"Kernel replay complete. Checked {replayed} declarations from {mods.size} modules."

def main (args : List String) : IO Unit := do
  let inputs := if args.isEmpty then #["Core", "Hundred", "Irreducible", "NumberField"] else args.toArray
  verifyModules (inputs.map fun i => ("WeightedHilbert." ++ i).toName)

