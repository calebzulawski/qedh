import QedhTests.XMage.Runner

open Lean Qedh.Tests.XMage

def main (args : List String) : IO UInt32 := do
  if args == ["--playable-names"] then
    let names := Qedh.Cards.Library.entries.filterMap fun entry => do
      let face ← entry.playableFace?
      guard (hasPlayableFixtureFace face.name)
      return face.name
    IO.println (toJson names).compress
    return 0
  let label ← match args with
    | [] => pure "XMage play sequences"
    | ["--case", _] => pure "XMage play sequences"
    | ["--replay", _] => pure "Play sequences"
    | ["--candidate", _] => pure "XMage candidate sequences"
    | _ =>
      IO.eprintln "Usage: lake test [-- --case 'CLASS#METHOD' | -- --candidate 'CLASS#METHOD' | -- --replay POSITION.json]"
      return 1
  let project ← runnerProject
  if args.isEmpty then
    for script in ["test_xmage_suite.py", "test_import_scryfall.py", "test_cr_coverage.py", "cr_coverage.py"] do
      let coverage ← IO.Process.output {
        cmd := "python3", args := #[(project / "scripts" / script).toString] }
      if coverage.exitCode != 0 then
        IO.eprint coverage.stderr
        return coverage.exitCode
      IO.print coverage.stdout
    let evidence ← IO.Process.output {
      cmd := "lean", args := #[(project / "scripts" / "check_evidence.lean").toString], cwd := some project }
    IO.print evidence.stdout
    unless evidence.exitCode == 0 do
      IO.eprint evidence.stderr
      return evidence.exitCode
  runSequences project args label
