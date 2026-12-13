import Lake
open Lake DSL

package qedh where
  version := v!"0.1.0"

@[default_target]
lean_lib Qedh

lean_lib QedhTests

lean_exe qedh where
  root := `Main

lean_exe testSequences where
  root := `TestMain

lean_exe xmageCase where
  root := `XMageCase

private def runLake (args : Array String) : ScriptM UInt32 := do
  let install ← getLakeInstall
  let root ← getRootPackage
  let threads := (← IO.getEnv "LEAN_NUM_THREADS").getD "2"
  IO.FS.withFile (root.lakeDir / "qedh-build.lock") .append fun lock => do
    unless ← lock.tryLock do
      IO.eprintln "Waiting for another Qedh check or test in this checkout."
      lock.lock
    try
      let child ← IO.Process.spawn {
        cmd := install.lake.toString
        args := #["--log-level=warning"] ++ args
        cwd := some root.dir
        env := #[("LEAN_NUM_THREADS", some threads)]
      }
      child.wait
    finally
      lock.unlock

/-- Check named Lean modules and their imports, or build the library with no arguments. -/
script check (modules) do
  runLake (#["build"] ++ modules.toArray.map fun name => s!"+{name}:olean")

/-- Keep proof checking and native compilation in separate builds. -/
@[test_driver]
script validate (args) do
  if args.isEmpty then
    let status ← runLake #["build", "QedhTests"]
    if status != 0 then return status
  runLake (#["exe", "testSequences"] ++ args.toArray)
