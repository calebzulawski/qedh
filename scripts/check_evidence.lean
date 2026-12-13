import QedhTests
import Lean

open Lean Elab Command

/-- Verify each distinct link against the declarations in its compiled module.
A proof link must resolve to a theorem, including its transitive dependencies. -/
private def checkEvidence (link : String) (proof : Bool) (visited : NameSet) :
    CommandElabM NameSet := do
  let [path, decl] := link.splitOn "#" | throwError "invalid evidence link {link}"
  let modName := ((path.dropRight 5).replace "/" ".").toName
  let env ← getEnv
  let some idx := env.getModuleIdx? modName | throwError "evidence module is absent from the test build: {modName}"
  let candidates := env.header.moduleData[idx.toNat]!.constNames.filter (decl.toName.isSuffixOf ·)
  let #[name] := candidates | throwError "expected a unique compiled declaration for {link}, found {candidates}"
  unless proof do return visited
  let some (.thmInfo _) := env.find? name | throwError "proof link is not a theorem: {link}"
  let (_, deps) := ((CollectAxioms.collect name).run env).run {visited}
  let extra := deps.axioms.filter fun a => ![``propext, ``Quot.sound, ``Classical.choice].contains a
  unless extra.isEmpty do throwError "unchecked proof dependencies for {link}: {extra}"
  -- Only reuse dependencies after every axiom reached through them has passed.
  return deps.visited

run_cmd do
  let ledger ← IO.FS.readFile "rules/evidence.tsv"
  let mut checked : Std.HashSet (String × Bool) := {}
  let mut visited : NameSet := {}
  for line in (ledger.trim.splitOn "\n").drop 1 do
    let [_, _, _, semantics, proof, _] := line.splitOn "\t" | throwError "invalid evidence row: {line}"
    for pair in [(semantics, false), (proof, true)] do
      unless pair.1 == "-" || checked.contains pair do
        visited ← checkEvidence pair.1 pair.2 visited
        checked := checked.insert pair
  logInfo m!"Verified {checked.size} distinct compiled evidence links."
