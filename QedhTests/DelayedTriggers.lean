import QedhTests.XMage.Snapshot

namespace Qedh.Tests.DelayedTriggers
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot, generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, owner, place}
private def passes := [Move.act .one .pass, .act .two .pass]
private def instant (body : AbilityBody) : Face Text :=
  {name := "Spell", types := [.instant], abilities := [.text (.spell body)]}
private def stepEvent := Trigger.begins .everyone (.step .endStep)
private def creature : Face Text := {name := "Creature", types := [.creature], stats := some ⟨2,2⟩}

/-- CR 603.7c/d. The older target is a bound identity. The later player target
is chosen at stacking. Change of characteristics and departure give different
results even if the same physical card returns to its previous zone. -/
theorem separate_target_scopes : (do
    let body := AbilityBody.withTarget creatureSlot fun t => [
      .delay stepEvent .once [.player] (.sequence
        (.putCountersBy (.one (.object (t.weaken .player))) .plusOne (.constant 1))
        (.adjustLife (.target ⟨0,rfl⟩) .gain (.constant 2)))]
    let s : State Text := {cards := [card (instant body) (.stack .one [.object (r 1)]) .two,
      card creature (.battlefield .one)]}
    let registered ← replay book s passes
    let [d] := registered.delayedAbilities | none
    guard (d.controller == .one && d.source.ref == r 0 && d.creator == .spell (r 0) &&
      registered.stack.isEmpty && registered.waiting.isEmpty)
    let finish := fun (st : State Text) => do
      let fired := recordEvent book st (.stepBegan .two .endStep)
      let [a] := fired.waiting | none
      guard (fired.delayedAbilities.isEmpty && a.source == r 0 && a.controller == .one &&
        (play? book fired (.stackTriggers .one [.plain a.id []])).isNone)
      replay book fired (.stackTriggers .one [.plain a.id [.player .two]] :: passes)
    let changed := registered.edit (r 1) fun c => {c with printed := {c.printed with types := [.artifact]}}
    let stayed ← finish changed
    let left := registered.moveToTop (r 1) .exile
    let returned ← finish (left.moveToTop (r 1 1) (.battlefield .one))
    let original ← stayed.board.lookup (r 1)
    let successor ← returned.board.lookup (r 1 2)
    return original.card.counters == [.plusOne] && successor.card.counters.isEmpty &&
      stayed.life.two == 22 && returned.life.two == 22) = some true := by decide +kernel

private def firstEntry : Option (State Text) := do
  let mark := Instruction.putCountersBy (.one .eventSubject) .plusOne (.constant 1)
  let source := instant {instructions := [.delay (.enters (.hasType .creature)) .once [] mark]}
  let s ← replay book {cards := [card source (.stack .one)]} passes
  return createTokens book s [.two] {types := [.creature], stats := some ⟨1,1⟩} 2

/-- CR 603.7b. One simultaneous entry creates one waiting instance. Either
entrant may be chosen and the later instructions see exactly that entrant. -/
theorem choose_simultaneous_occurrence : (do
    let s ← firstEntry
    let [a] := s.waiting | none
    let some d := a.delayed | none
    guard (d.alternatives.length == 1 && s.delayedAbilities.isEmpty &&
      (play? book s (.stackTriggers .one [.plain a.id])).isNone)
    let choose := fun (i : Nat) => replay book s
      (.stackTriggers .one [{id := a.id, occurrence := some i}] :: passes)
    guard ((choose 2).isNone)
    let first ← choose 0
    let second ← choose 1
    let marked := fun (st : State Text) => (st.board.filter (·.card.counters.contains .plusOne)).map (·.ref)
    return [marked first, marked second] == [[r 1], [r 2]]) = some true := by decide +kernel

#guard (do
    let s ← firstEntry
    let loaded ← (XMage.roundTripState s).toOption
    return loaded == s) == some true

/-- CR 603.7a/b/e and 603.2d. An activated ability gains life before it
creates a delayed trigger. Later gains use the original controller, even if
the source changes control and leaves. A turn-long registration repeats for
each qualifying event and ordinary trigger increases do not apply to it. -/
theorem controller_and_turn_duration : (do
    let body : AbilityBody := {instructions := [.adjustLife .controller .gain (.constant 1),
      .delay (.gainsLife .controller) .thisTurn [] (.givePlayerCounters .controller .ticket 1)]}
    let face := {creature with abilities := [.text (.activated {} body)]}
    let doubling : Face Text := {name := "Observer", types := [.artifact], abilities :=
      [.text (.staticRules {additionalTriggers := [{}]})]}
    let s : State Text := {cards := [card face (.battlefield .one), card doubling (.battlefield .two) .two]}
    let made ← replay book s (.act .one (.activate (r 0) 0 []) :: passes)
    let [d] := made.delayedAbilities | none
    guard (made.waiting.isEmpty && made.life.one == 21 && d.creator == .ability 0 && d.controller == .one)
    let changed := made.edit (r 0) fun c => {c with
      place := .battlefield .two, printed := {c.printed with stats := some ⟨4,4⟩}}
    let other := recordEvent book changed (.gainedLife .two 1 (r 0))
    guard other.waiting.isEmpty
    let fired := recordEvent book other (.gainedLife .one 1 (r 0))
    let departed := fired.moveToTop (r 0) .graveyard
    let twice := recordEvent book departed (.gainedLife .one 1 (r 1))
    let [a,b] := twice.waiting | none
    guard (a.id != b.id && a.controller == .one && b.controller == .one &&
      b.lastKnownSource.any (fun o => o.controllerOrOwner == .two && o.values.face.stats == some ⟨4,4⟩))
    let done ← replay book twice (.stackTriggers .one [.plain a.id, .plain b.id] :: passes ++ passes)
    let ended := finishCleanup done book
    let later := recordEvent book ended (.gainedLife .one 1 (r 1))
    return done.playerCounters.one == [.ticket,.ticket] && later.delayedAbilities.isEmpty &&
      later.waiting.isEmpty) = some true := by decide +kernel

private def afterSacrifice : Option (State Text) := do
  let body : AbilityBody := {instructions := [.delay stepEvent .once []
    (.adjustLife .controller .gain (.powerOf .source))]}
  let face := {creature with abilities := [.text (.activated {zoneCosts := [.source .sacrifice]} body)]}
  let start : State Text := {cards := [card face (.battlefield .one) .two]}
  replay book start (.act .one (.activate (r 0) 0 []) :: passes)

/-- The creating ability's source can be gone before the registration even
exists. The later instruction can still read the departed source's power. -/
theorem creation_after_source_left : (do
    let s ← afterSacrifice
    let [d] := s.delayedAbilities | none
    guard ((s.board.lookup d.source.ref).isNone && d.source.ref == r 0 &&
      d.source.card.owner == .two && d.controller == .one)
    let fired := recordEvent book s (.stepBegan .two .endStep)
    let [a] := fired.waiting | none
    let final ← replay book fired (.stackTriggers .one [.plain a.id] :: passes)
    return final.life == ⟨22,20⟩ && final.delayedAbilities.isEmpty) = some true := by decide +kernel

#guard (do
    let s ← afterSacrifice
    let loaded ← (XMage.roundTripState s).toOption
    return loaded == s) == some true

/-- The release notes for Defenders of Humanity allow activating it in
response to its own entry trigger. The two X values resolve independently
even though paying the activation cost exiles the enchantment. -/
theorem defenders_response : (do
    let start : State Text := {
      cards := [card XMage.defendersOfHumanity .hand],
      mana := ⟨List.replicate 9 (.colored .white),[]⟩}
    let cast ← Play.prepareCast? book start .one (r 0) (choices := {x := 1})
    let entered ← replay book start (cast :: passes)
    let [trigger] := entered.waiting | none
    let obj ← entered.board.lookup (r 0 2)
    guard (trigger.announcedX == 1 && obj.manaValue == 3)
    let stacked ← play? book entered (.stackTriggers .one [.plain trigger.id])
    let activate := fun (s : State Text) => Play.prepareActivation? book s .one (r 0 2) 1 [] {x := 2}
    let withCreature := {stacked with cards := stacked.cards ++ [card creature (.battlefield .one)]}
    guard ((activate withCreature).isNone && (activate {stacked with active := .two}).isNone)
    let response ← activate stacked
    let paid ← play? book stacked response
    guard ((paid.board.lookup (r 0 3)).any (·.zone == .exile) && paid.stack.map StackObject.announcedX == [2,1])
    let count := fun (s : State Text) => (s.board.inZone .battlefield).filter
      (·.values.face.name == "Astartes Warrior Token") |>.length
    let first ← replay book paid passes
    let last ← replay book first passes
    return (count first, count last)) = some (2,3) := by decide +kernel

private def pendingX : Option (State Text) := do
  let gain := Instruction.adjustLife .controller .gain .announcedX
  let delayed := Instruction.delay stepEvent .once [] (.sequence gain (.delay stepEvent .once [] gain))
  let program : AbilityBody := {instructions := [delayed]}
  let price : PrintedManaCost := {symbols := [.variable]}
  let artifact : Face Text := {
    name := "Artifact", types := [.artifact],
    abilities := [.text (.activated {mana := price, zoneCosts := [.source .sacrifice]} program)]}
  let spell := {(instant program) with cost := some price}
  let start : State Text := {
    cards := [card spell .hand,card artifact (.battlefield .one)],
    mana := ⟨List.replicate 5 .colorless,[]⟩}
  let cast ← Play.prepareCast? book start .one (r 0) (choices := {x := 2})
  let stacked ← play? book start cast
  let activate ← Play.prepareActivation? book stacked .one (r 1) 0 [] {x := 3}
  replay book stacked (activate :: passes ++ passes)

/-- CR 107.3n. A spell and an activation leave different cost announcements
in their registrations. Both sources are gone at the end step. When either
trigger creates a further delayed trigger, its creator has no cost X. -/
theorem delayed_cost_values : (do
    let registered ← pendingX
    guard (registered.delayedAbilities.map (·.inheritedX) == [3,2] &&
      (registered.board.inZone (.graveyard .one)).length == 2)
    let fired := recordEvent book registered (.stepBegan .one .endStep)
    let [a,b] := fired.waiting | none
    guard (a.announcedX == 3 && b.announcedX == 2)
    let stacked ← play? book fired (.stackTriggers .one [.plain a.id,.plain b.id])
    let done ← replay book stacked (passes ++ passes)
    return (done.life.one, done.delayedAbilities.map (·.inheritedX))) = some (25,[0,0]) := by decide +kernel

#guard (do
    let registered ← pendingX
    let fired := recordEvent book registered (.stepBegan .one .endStep)
    let [a,b] := fired.waiting | none
    let stacked ← play? book fired (.stackTriggers .one [.plain a.id,.plain b.id])
    return [registered,fired,stacked].all fun s => (XMage.roundTripState s).toOption == some s) == some true

-- An instruction that defines its number from the board reads that binding
-- even when the delayed trigger already carries a different cost X.
#guard (do
    let registered ← pendingX
    let fired := recordEvent book registered (.stepBegan .one .endStep)
    let a ← fired.waiting.head?
    let origin := StackObject.ability ⟨a,[],0,[]⟩
    let op : Instruction [] := .withNumber (.countObjects (.inZone (.graveyard .one)))
      (.adjustLife .controller .gain (.bound .boundNumber))
    return origin.announcedX == 3 && (op.apply book fired origin ⟨[],rfl⟩).life.one == 22) == some true

-- Fixed-count token instructions from older replay snapshots use a bare number.
#guard (do
    let who : PlayerSelection [] := .controller
    let spec : TokenSpec := {name := "Test token"}
    let old := Lean.Json.mkObj [("createTokens", Lean.Json.mkObj [
      ("who", Lean.toJson who), ("spec", Lean.toJson spec), ("amount", Lean.toJson 2)])]
    let restored : Instruction [] ← Lean.fromJson? old
    return restored == Instruction.createTokens who spec 2).toOption == some true

private def pendingJourney : Option (State Text) := do
    let journey ← XMage.catalog.find? (·.name == "Otherworldly Journey")
    let start : State Text := {cards := [card journey (.stack .one [.object (r 1)]),
      card creature (.battlefield .two) .two]}
    replay book start passes

private def atNextEnd (s : State Text) : Option (State Text) := do
    let fired := recordEvent book s (.stepBegan .one .endStep)
    let [a] := fired.waiting | none
    replay book fired (.stackTriggers .one [.plain a.id] :: passes)

/-- CR 406.1/5/7. The delayed return identifies the first exile. Exiling
that very card again keeps the later incarnation in exile at the end step. -/
theorem temporary_exile_returns_once : (do
    let registered ← pendingJourney
    guard ((registered.board.lookup (r 1 1)).any (·.zone == .exile) && registered.delayedAbilities.length == 1)
    let returned ← (← atNextEnd registered).board.lookup (r 1 2)
    let newer ← (← atNextEnd (exileTogether book registered [r 1 1])).board.lookup (r 1 2)
    return returned.values.controller == some .two && returned.card.counters == [.plusOne] &&
      newer.zone == .exile && newer.card.counters.isEmpty) = some true := by decide +kernel

#guard (do
    let registered ← pendingJourney
    let loaded ← (XMage.roundTripState registered).toOption
    return loaded == registered && atNextEnd loaded == atNextEnd registered) == some true

end Qedh.Tests.DelayedTriggers
