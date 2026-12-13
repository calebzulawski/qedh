import QedhTests.XMage

namespace Qedh.Tests.XMage
open Lean

def runnerProject : IO System.FilePath := do
  let some project := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw (IO.userError "Cannot locate the project containing the Lake test executable")
  return project

def hasPlayableFixtureFace (name : String) : Bool :=
  match Cards.Library.playableFace? name with
  | some face => Cards.Library.draftFace? name == some face
  | none => false

def runSequences (project : System.FilePath) (args : List String) (label : String) : IO UInt32 := do
  let proc ← IO.Process.output {
    cmd := "python3"
    args := #[(project / "scripts" / "xmage_suite.py").toString, "--for-lean"] ++ args.toArray }
  if proc.exitCode != 0 then
    IO.eprint proc.stderr
    return proc.exitCode
  let suite : Suite ← IO.ofExcept (Json.parse proc.stdout >>= fromJson?)
  for card in suite.cards do
    unless hasPlayableFixtureFace card do
      throw (IO.userError s!"New XMage case requires a fully modeled card: {card}")
  let mut failed := 0
  for t in suite.active do
    match t.check with
    | .error why =>
      IO.eprintln s!"{t.source}: {why}"
      failed := failed + 1
    | .ok _ => IO.println s!"PASS {t.source}"
  IO.println s!"{label}: {suite.total} loaded, {suite.active.length - failed} passed, {failed} failed, {suite.skipped} skipped ({suite.ignored} ignored upstream)."
  return if failed == 0 then 0 else 1

end Qedh.Tests.XMage
