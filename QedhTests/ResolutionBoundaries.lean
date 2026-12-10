import Lean
import Qedh.Rules.CR608Procedure
import Qedh.Rules.CR704StateBased

open Lean in
/-- Check the primitives used by the CR 704.4 resolution law, including
choice handlers and nested calls inside compound instructions. Walk only
executable project definitions, and report the call path on failure. -/
private def checkResolutionCalls (env : Environment) : Except String Unit := do
  let moduleOf := fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!
  let checkpoints := [``Qedh.stateBasedRound, ``Qedh.State.finishStateBasedCheck,
    ``Qedh.State.priorityCheckpoint?]
  let mut work : List (Name × List Name) := [(``Qedh.Resolution.runInstructions, []), (``Qedh.answerResolution?, [])]
  let some idx := env.getModuleIdx? `Qedh.Rules.CR608Resolution | throw "Missing CR 608 resolution module"
  for name in env.header.moduleData[idx.toNat]!.constNames do
    if let some info := env.find? name then
      if info.isDefinition || info matches .opaqueInfo _ then
        work := (name, []) :: work
  let mut visited : NameSet := {}
  repeat
    let (name, callers) :: rest := work | break
    work := rest
    if visited.contains name then continue
    visited := visited.insert name
    if checkpoints.contains name then
      throw ("State-based check during resolution: " ++
        String.intercalate " → " ((name :: callers).reverse.map toString))
    let some info := env.find? name | continue
    let some body := info.value? (allowOpaque := true) | continue
    for other in body.getUsedConstants do
      if (moduleOf other).any (`Qedh).isPrefixOf then
        if let some callee := env.find? other then
          if callee.isDefinition || callee matches .opaqueInfo _ then
            work := (other, name :: callers) :: work

run_cmd
  if let .error msg := checkResolutionCalls (← Lean.getEnv) then
    throwError msg
