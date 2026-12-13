import QedhTests.XMage

namespace Qedh.Tests.AuraDepartures
open Cards

private def host : Ref := ⟨0,0⟩
private def aura : Ref := ⟨1,0⟩
private def other : Ref := ⟨2,0⟩

private def permanent (f : Face Text) (owner := Player.one) : Card Text :=
  {printed := f, place := .battlefield .one, owner}

private def attached (f : Face Text) (to : Ref) (owner := Player.one) : Card Text :=
  {permanent f owner with attachment := some ⟨.object to,false⟩, attachmentTimestamp := 1}

private def start (f := Oracle.Builtin.cardAngelicDestiny) : State Text :=
  {cards := [permanent grizzlyBears, attached f host .two, permanent grizzlyBears]}

private def resolve (s : State Text) : Option (State Text) :=
  replay book s [.stackTriggers .one [.plain 0 []],.act .one .pass,.act .two .pass]

/-- An instruction can act on exactly the generation recorded by the
departure trigger, even when its snapshot contains an older object. -/
theorem live_enchanting_aura (s : State α) (entry : StackedAbility α) (args : TargetBindings slots)
    (which : ObjectOperand slots) (original : ObjectReference α) (r : Ref)
    (bound : which.reference? s (.ability entry) args = some original)
    (linked : entry.ability.enchantingRef? original.ref = some r) :
    (ObjectOperand.enchantingAura which).live? s (.ability entry) args = s.board.lookup r := by
  simp [ObjectOperand.live?, ObjectOperand.reference?, bound, linked, ObjectReference.live?]

theorem only_enchanted_creature_changes : (do
    let b := (start).board
    let enchanted ← b.lookup host
    let unenchanted ← b.lookup other
    let bonuses := fun o : Object Text => (o.powerToughness,
      o.values.face.keywords.contains .flying, o.values.face.keywords.contains .firstStrike,
      o.values.face.subtypes.contains (.classified .creature "Angel"))
    return (bonuses enchanted, bonuses unenchanted)) =
      some ((some ⟨6,6⟩,true,true,true), (some ⟨2,2⟩,false,false,false)) := by decide +kernel

/-- CR 603.6e. The two printed instructions refer to different objects in
the same event. The stolen Aura goes to its owner's hand when it returns. -/
theorem aura_or_enchanted_card_returns : (do
    let run := fun f => do
      let died := destroyPermanent book (start f) host
      let settled ← stateBasedRound died [] (book := book)
      let done ← resolve settled
      return ((← done.cards[0]?).place,(← done.cards[1]?).place,
        (done.board.inZone (.hand .two)).map Object.ref)
    return (← run Oracle.Builtin.cardAngelicDestiny, ← run Oracle.Builtin.cardDemonicVigor)) =
      some ((.graveyard,.hand,[aura.next.next]), (.hand,.graveyard,[])) := by decide +kernel

/-- The before-board supplies both Auras. Neither an Equipment on the host
nor an Aura attached to another creature belongs to this trigger. -/
theorem simultaneous_group : (do
    let s := start
    let s := {s with cards := s.cards ++ [attached holyStrength host,
      attached {name := "Equipment",types := [.artifact],subtypes := [.classified .artifact "Equipment"]} host,
      attached holyStrength other]}
    let died := sacrificePermanents book s .one [host,aura,⟨3,0⟩]
    let [trigger] := died.waiting | none
    let done ← resolve died
    return (trigger.enchantingAuras.map EnchantingAura.current,(← done.cards[1]?).place)) =
      some ([aura.next,⟨3,1⟩],.hand) := by decide +kernel

/-- The Aura reaching the graveyard in a later destruction is a different
case from an unattached Aura going there at the state-based check. -/
theorem later_destruction_and_replacement : (do
    let died := destroyPermanent book start host
    let destroyed ← resolve (destroyPermanent book died aura)
    let redirected := start.edit aura fun c => {c with counters := [.finality]}
    let orphan ← stateBasedRound (destroyPermanent book redirected host) [] (book := book)
    let done ← resolve orphan
    let together ← resolve (sacrificePermanents book redirected .one [host,aura])
    return ((← destroyed.cards[1]?).place,(← done.cards[1]?).place,(← together.cards[1]?).place)) =
      some (.graveyard,.exile,.exile) := by decide +kernel

theorem intervening_moves_break_link : (do
    let died ← stateBasedRound (destroyPermanent book start host) [] (book := book)
    let stacked ← play? book died (.stackTriggers .one [.plain 0 []])
    let moved := (stacked.moveToTop aura.next .exile).moveToTop aura.next.next .graveyard
    let done ← replay book moved [.act .one .pass,.act .two .pass]
    return (done.board.inZone (.graveyard .two)).map Object.ref) = some [aura.next.next.next] := by decide +kernel

theorem reattaching_distinguishes_departures : (do
    let first := destroyPermanent book start host
    let second := destroyPermanent book (first.attachPermanent book aura (.object other)) other
    let done ← stateBasedRound second [] (book := book)
    return done.waiting.map fun a => a.enchantingRef? aura) = some [some aura,some aura.next] := by decide +kernel

#guard (do
  let before := destroyPermanent book start host
  let loaded ← (XMage.decodeState (Lean.toJson before)).toOption
  guard (loaded == before)
  let after ← stateBasedRound loaded [] (book := book)
  return (← (XMage.decodeState (Lean.toJson after)).toOption) == after) == some true

end Qedh.Tests.AuraDepartures
