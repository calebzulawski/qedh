import QedhTests.XMage.Snapshot
import Qedh.Rules.CR607LinkedProofs

namespace Qedh.Tests.LinkedAbilities
open Cards

private def family : AbilityLink := ⟨"linked abilities",none⟩
private def source : Ref := ⟨0,0⟩
private def key (channel : Nat) : LinkKey := ⟨source,family,channel⟩
private def writer : AbilityInstance Text where
  id := 1
  source := source
  index := 0
  key := none
  controller := .one
  origin := .activation {}
  program := .fixed {}
  link := some family

private def origin : StackObject Text := .ability ⟨writer,[],0,[]⟩

private def start : State Text :=
  {cards := [{printed := grizzlyBears, owner := .one, place := .battlefield .one},
             {printed := grizzlyBears, owner := .two, place := .exile}]}

private def arrivals : State Text :=
  let put : Instruction [] := .putOnBattlefield (.specific ⟨1,0⟩) (.specified .two) (linkChannel := some 0)
  let makeTokens : Instruction [] := .createTokens .controller {stats := some ⟨1,1⟩} 2 (some 1)
  makeTokens.apply book (put.apply book start origin ⟨[],rfl⟩) origin ⟨[],rfl⟩

/-- One writer puts a nontoken onto the battlefield and creates two tokens.
Either channel can be read by any other member of the declared group. -/
theorem battlefield_results :
    arrivals.board.linkedObjects (some (key 0)) .battlefield = [⟨1,1⟩] ∧
    arrivals.board.linkedObjects (some (key 1)) .battlefield = [⟨2,0⟩,⟨3,0⟩] := by decide

/-- CR 607.2a, 607.3. A second copy of the exiling ability can supply a
second card. A card that leaves exile and returns on its own drops out. -/
theorem current_exiled_cards :
    let exile := fun r : Ref => Instruction.exileForLink (slots := []) (.specific r)
    let initial := start.edit ⟨1,0⟩ fun c => {c with place := .battlefield .two}
    let first := (exile ⟨0,0⟩).apply book initial origin ⟨[],rfl⟩
    let second := (exile ⟨1,0⟩).apply book first origin ⟨[],rfl⟩
    let reexiled := (second.moveToTop ⟨1,1⟩ .graveyard).moveToTop ⟨1,2⟩ .exile
    second.board.linkedObjects (some (key 0)) .exile = [⟨0,1⟩,⟨1,1⟩] ∧
      reexiled.board.linkedObjects (some (key 0)) .exile = [⟨0,1⟩] ∧
      reexiled.board.linkedObjects (some {key 0 with source := source.next}) .exile = [] := by decide

/- The same snapshot codec used by the replay adapter preserves a suspended
word choice and all the links previously recorded on battlefield objects. -/
#guard (let pending := (Instruction.chooseWord (slots := []) .controller "war" "peace").apply book arrivals origin ⟨[],rfl⟩
        pending.resolutionPrompt.isSome && (XMage.roundTripState pending).toOption == some pending)

end Qedh.Tests.LinkedAbilities
