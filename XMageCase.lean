import QedhTests.XMage.Runner

open Qedh.Tests.XMage

def main (args : List String) : IO UInt32 := do
  let [name] := args | do
    IO.eprintln "Usage: lake exe xmageCase 'CLASS#METHOD'"
    return 1
  runSequences (← runnerProject) ["--case", name] "XMage play sequences"
