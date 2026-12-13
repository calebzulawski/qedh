import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Storm
open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def card (face : Face Text) (place : Place := .hand) (owner := Player.one) : Card Text :=
  {printed := face, owner, place}
private def instant (body : AbilityBody := {}) (abilities : List (Ability Text) := []) : Face Text :=
  {name := "Spell", types := [.instant], cost := some {}, abilities := abilities ++ [.text (.spell body)]}
private def pass (first := Player.one) : List Move := [.act first .pass, .act first.opponent .pass]
private def watchedEvents (s : State Text) := s.waiting.filterMap fun a =>
  match a.origin with | .trigger _ event _ => some event | _ => none
private def bolt (amount : Int) := AbilityBody.withTarget .player fun target => [.changeLife (.target target) (-amount)]

/-- A countered spell still counts for storm. The spell that counters the
storm spell was cast later and has no effect on the number of copies. -/
private def pendingCopies : Option (State Text) := do
  let original := instant (bolt 2) [.keyword .storm]
  let counter := instant (AbilityBody.withTarget (.stackObject .spell) fun target => [.counterStackObject target])
  let start : State Text := {
    cards := [card original, card (instant {}), card (instant {}) .hand .two, card counter .hand .two]}
  let first ← play? book start (.act .one (.cast (r 1) []))
  let countered ← counterSpell? first (r 1).next book
  let second ← replay book countered ([.act .one .pass, .act .two (.cast (r 2) [])] ++ pass .two)
  let originalRef := (r 0).next
  let cast ← play? book second (.act .one (.cast (r 0) [.player .two]))
  let [trigger] := cast.waiting | none
  guard (trigger.origin == .trigger .selfCasts (.spellCast .one originalRef ⟨1,1⟩))
  let triggered ← play? book cast (.stackTriggers .one [.plain trigger.id []])
  let newFace := {instant (bolt 3) with name := "Copiable face at departure"}
  let changed := {triggered with effects := [
    {layer := .copy, timestamp := 4, selector := .ref originalRef, change := .copyFace newFace},
    {layer := .text, timestamp := 5, selector := .ref originalRef, change := .setName "Derived name"}]}
  let stopped ← replay book changed
    ([.act .one .pass, .act .two (.cast (r 3) [.object originalRef])] ++ pass .two)
  guard ((stopped.board.lookup originalRef).isNone &&
    stopped.stack.map StackObject.id == [.ability trigger.id])
  replay book stopped (pass)

/-- The cast spell has left, but its latest copiable face and targets
are still available. Choices stay provisional until both copies are ready. -/
theorem storm_countered_and_retargeted : (do
    let deciding ← pendingCopies
    let .chooseCopyTargets .one original [.player .two] := Play.decision deciding | none
    guard (original == (r 0).next && deciding.spellsCastThisTurn == ⟨2,2⟩)
    guard ((play? book deciding (.chooseCopyTargets .one [])).isNone &&
      (play? book deciding (.chooseCopyTargets .two [.player .two])).isNone)
    let first ← play? book deciding (.chooseCopyTargets .one [.player .one])
    guard (first.cards == deciding.cards && first.stack == deciding.stack)
    let both ← play? book first (.chooseCopyTargets .one [.player .two])
    guard (both.stack.map StackObject.id == [.spell (r 5),.spell (r 4)] &&
      both.stack.map StackObject.targets == [[.player .two],[.player .one]] &&
      both.spellsCastThisTurn == ⟨2,2⟩)
    guard ([r 4,r 5].all fun ref => (both.board.lookup ref).any fun copy =>
      copy.values.face.name == "Copiable face at departure" && copy.card.castRecord.isNone)
    let finished ← replay book both (pass ++ [.stateBased []] ++ pass)
    return finished.life == .both 17) = some true := by decide +kernel

#guard pendingCopies.any fun s => (XMage.roundTripState s).toOption == some s

/-- Multiple instances of storm trigger separately. A cast-or-copy
observer sees one event for each new spell in the simultaneous batch. -/
theorem storm_instances_and_magecraft : (do
    let condition := Trigger.castsOrCopies .controller (.either (.hasType .instant) (.hasType .sorcery))
    let nth := Trigger.castsNth .controller 2
    let observer := {alphaMyr with abilities := [.text (.triggered condition {}), .text (.triggered nth {})]}
    let s : State Text := {
      cards := [card (instant {} [.keyword .storm,.keyword .storm]), card observer (.battlefield .one)]
      spellsCastThisTurn := ⟨1,1⟩}
    let cast ← play? book s (.act .one (.cast (r 0) []))
    let [first,second,_,_] := cast.waiting | none
    guard (first.origin == .trigger .selfCasts (.spellCast .one (r 0).next ⟨1,1⟩) &&
      second.origin == first.origin && first.id != second.id)
    let stacked ← play? book cast (.stackTriggers .one (cast.waiting.map fun a => .plain a.id []))
    let copies ← replay book stacked (pass ++ pass ++ pass)
    return watchedEvents copies == [.spellCopied .one (r 2), .spellCopied .one (r 3)] &&
      copies.spellsCastThisTurn == ⟨2,1⟩ &&
      copies.stack.map StackObject.id == [.spell (r 3),.spell (r 2),.ability first.id,.spell (r 0).next]) =
    some true := by decide +kernel

/-- Gravestorm reads the graveyard count when it resolves. That count
includes noncreature permanents and tokens and respects finality replacement. -/
theorem gravestorm_counts_at_resolution : (do
    let artifact := card {alphaMyr with types := [.artifact]} (.battlefield .one)
    let token := {card grizzlyBears (.battlefield .one) with kind := .token}
    let final := {card grizzlyBears (.battlefield .one) with counters := [.finality]}
    let s : State Text := {cards := [card (instant {} [.keyword .gravestorm]), artifact, token, final]}
    let cast ← play? book s (.act .one (.cast (r 0) []))
    let [trigger] := cast.waiting | none
    let queued ← play? book cast (.stackTriggers .one [.plain trigger.id []])
    let moved := [r 1,r 2,r 3].foldl (fun st ref => sacrificePermanents book st .one [ref]) queued
    guard (moved.permanentsToGraveyardThisTurn == 2 && moved.creatureDeathsThisTurn == 1)
    let done ← replay book moved (.stateBased [] :: pass)
    return done.stack.map StackObject.id == [.spell (r 5),.spell (r 4),.spell (r 0).next]) =
    some true := by decide +kernel

/-- Gravestorm functions on a permanent spell too, once per instance. -/
theorem gravestorm_instances : (do
    let face := {grizzlyBears with cost := some {}, abilities := [.keyword .gravestorm,.keyword .gravestorm]}
    let s : State Text := {cards := [card face]}
    let cast ← play? book s (.act .one (.cast (r 0) []))
    let [first,second] := cast.waiting | none
    return first.origin == .trigger .selfCasts (.spellCast .one (r 0).next) &&
      second.origin == first.origin && first.id != second.id) = some true := by decide

/-- Each prowess occurrence sees the original noncreature cast once. A
stack copy produces no additional prowess trigger. -/
theorem prowess_instances : (do
    let creature := {grizzlyBears with abilities := [.keyword .prowess, .keyword .prowess]}
    let s : State Text := {cards := [card (instant {}), card creature (.battlefield .one)]}
    let cast ← play? book s (.act .one (.cast (r 0) []))
    let [first,second] := cast.waiting | none
    let copy ← copyStackSpell? book cast (r 0).next .one
    guard (copy.waiting == cast.waiting)
    let stacked ← play? book copy (.stackTriggers .one [.plain first.id [], .plain second.id []])
    let resolved ← replay book stacked (pass ++ pass)
    return (resolved.board.lookup (r 1)).bind Object.creatureStats == some ⟨4,4⟩) =
    some true := by decide +kernel

theorem turn_clears_cast_and_permanent_counts (s : State α) (p : Player) (turn : Nat) :
    (enterUntap s p turn).spellsCastThisTurn = .both 0 ∧
    (enterUntap s p turn).permanentsToGraveyardThisTurn = 0 := by
  by_cases next : turn > s.turn <;>
    simp only [enterUntap, next, if_true, if_false, State.observeBoundary] <;>
    split <;> exact ⟨rfl, rfl⟩

end Qedh.Tests.Storm
