import QedhTests
import QedhTests.XMage

open Lean Qedh.Tests.XMage

def main (args : List String) : IO UInt32 := do
  let label ← match args with
    | [] => pure "XMage play sequences"
    | ["--replay", _] => pure "Play sequences"
    | _ =>
      IO.eprintln "Usage: lake test [-- --replay POSITION.json]"
      return 1
  let some project := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw (IO.userError "Cannot locate the project containing the Lake test executable")
  if args.isEmpty then
    for script in ["test_cr_coverage.py", "cr_coverage.py"] do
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
  let proc ← IO.Process.output {
    cmd := "python3"
    args := #[(project / "scripts" / "xmage_suite.py").toString, "--for-lean"] ++ args.toArray }
  if proc.exitCode != 0 then
    IO.eprint proc.stderr
    return proc.exitCode
  let suite : Suite ← IO.ofExcept (Json.parse proc.stdout >>= fromJson?)
  unless (catalog.map (·.name)).mergeSort == suite.cards.mergeSort do
    throw (IO.userError "Fixture reader and Lean card catalogue disagree")
  let mut failed := 0
  for t in suite.active do
    match t.check with
    | .error why =>
      IO.eprintln s!"{t.source}: {why}"
      failed := failed + 1
    | .ok _ => IO.println s!"PASS {t.source}"
  IO.println s!"{label}: {suite.total} loaded, {suite.active.length - failed} passed, {failed} failed, {suite.skipped} skipped ({suite.ignored} ignored upstream)."
  return if failed == 0 then 0 else 1
