import QedhTests.XMage.Snapshot

namespace Qedh.Tests.SpellTiming
open Cards

private def ref (slot : Nat) (generation := 0) := Ref.mk slot generation
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text := {printed := face, place, owner}
private def lifeSpell (type : CardType) : Face Text := {
  name := "Spell", types := [type], cost := some {},
  abilities := [.text (.spell {instructions := [.changeLife .controller 2]})] }
private def cast (p : Player) (i : Nat) := Move.act p (.cast (ref i) [])
private def passes (p : Player) : List Move := [.act p .pass, .act p.opponent .pass]

/-- CR 304.1–2, 307.1–2. One sorcery and a responding instant resolve in stack order.
Each affects its own controller, then reaches its owner's graveyard as a new object. -/
theorem casting_and_resolution : (do
    let s : State Text := {cards := [card (lifeSpell .sorcery) .hand, card (lifeSpell .instant) .hand .two]}
    guard ((play? book {s with step := .upkeep} (cast .one 0)).isNone &&
      (play? book {s with active := .two} (cast .one 0)).isNone && (play? book s (cast .two 1)).isNone)
    let first ← play? book s (cast .one 0)
    guard (first.life == s.life && first.stack.map StackObject.id == [.spell (ref 0 1)])
    let ready ← play? book first (.act .one .pass)
    let second ← play? book ready (cast .two 1)
    guard (second.stack.map StackObject.id == [.spell (ref 1 1), .spell (ref 0 1)])
    let oneLeft ← replay book second (passes .two)
    guard (oneLeft.life == ⟨20,22⟩ && oneLeft.stack.map StackObject.id == [.spell (ref 0 1)] &&
      (oneLeft.board.lookup (ref 1 2)).map Object.zone == some (.graveyard .two))
    let done ← replay book oneLeft (passes .one)
    return (done.life, done.stack.isEmpty, (done.board.lookup (ref 0 2)).map Object.zone)) =
    some (⟨22,22⟩, true, some (.graveyard .one)) := by decide

/-- CR 304.3, 307.3. Both type lines choose from the same vocabulary, and every
entry in this edition is one word. Two words after the dash denote two spell types. -/
theorem shared_spell_types :
    (TypeLine.mk [] [.instant] []).families = [.spell] ∧ (TypeLine.mk [] [.sorcery] []).families = [.spell] ∧
    SubtypeFamily.spell.names.all (fun n => !n.toList.isEmpty && !n.toList.contains ' ') = true ∧
    ["Instant — Arcane Trap", "Sorcery — Arcane Trap"].map (fun s => (TypeLine.parse? s).map TypeLine.subtypes) =
      List.replicate 2 (some [.classified .spell "Arcane", .classified .spell "Trap"]) := by decide

/-- CR 304.4, 307.4. The exclusion uses the object's current types and preserves
its generation and the entire state, including other cards' zone order. -/
theorem cannot_enter (s : State α) (r : Ref) (p : Player) (o : Object α)
    (found : s.board.lookup r = some o) (bad : o.values.face.types.any [CardType.instant, .sorcery].contains = true)
    (unreplaced : s.destinationAfterReplacements r (.battlefield p) none = .battlefield p) :
    s.moveToTop r (.battlefield p) = s := by
  cases atSlot : s.cards[r.slot]? with
  | none => simp [State.moveToTop, State.moveDestination?, atSlot]
  | some c => simp [State.moveToTop, State.moveDestination?, atSlot, unreplaced, Place.zone, found, bad]

/-- CR 304.5, 307.5. The only card in this game is an artifact that forbids casting.
Its two activated abilities retain exactly their own timing restrictions. -/
theorem independent_activation_timing : (do
    let gain : AbilityBody := {instructions := [.changeLife .controller 1]}
    let artifact : Face Text := {name := "Artifact", types := [.artifact], abilities := [
      .text (.staticRules {prohibitions := [.cast (.inZone .spell .actorsHand)]}),
      .text (.activated {} gain .asInstant), .text (.activated {} gain .asSorcery)]}
    let s : State Text := {cards := [card artifact (.battlefield .one)]}
    let activate := fun i => Action.activate (ref 0) i []
    let either := fun (t : State Text) => (isLegal book t .one (activate 1), isLegal book t .one (activate 2))
    guard (either s == (true,true) && either {s with step := .postcombatMain} == (true,true))
    guard (either {s with step := .upkeep} == (true,false) && either {s with active := .two} == (true,false))
    guard (either {s with window := .priority .two} == (false,false) && either {s with window := .resolving} == (false,false))
    let stacked ← play? book s (.act .one (activate 2))
    guard (either stacked == (true,false))
    let withSpell := {s with cards := s.cards ++ [card (lifeSpell .instant) .hand]}
    return (isLegal book withSpell .one (.cast (ref 1) []), either withSpell)) = some (false,true,true) := by decide

/-- A static ability may grant a cast only at sorcery timing, or forbid a cast
outside that window. Both consult the position before the spell goes on the stack. -/
theorem cast_permissions_and_restrictions : (do
    let main := CastCondition.atTiming .asSorcery
    let rules : StaticRules := {
      castPermissions := [{condition := .both main (.inZone .spell (.ofActor .graveyard)), timing := .withPriority}]
      prohibitions := [.cast (.both (.inZone .spell .actorsHand) (.neg main))] }
    let s : State Text := {cards := [card {forest with abilities := [.text (.staticRules rules)]} (.battlefield .one),
      card (lifeSpell .instant) .graveyard, card (lifeSpell .instant) .hand]}
    let legal := fun (t : State Text) => (isLegal book t .one (.cast (ref 1) []), isLegal book t .one (.cast (ref 2) []))
    guard (legal s == (true,true) && legal {s with step := .endStep} == (false,false))
    let granted ← play? book s (cast .one 1)
    guard (granted.stack.map StackObject.id == [.spell (ref 1 1)] && (play? book granted (cast .one 2)).isNone)
    let fromHand ← play? book s (cast .one 2)
    guard ((play? book fromHand (cast .one 1)).isNone)
    let resolved ← replay book fromHand (passes .one)
    return (isLegal book resolved .one (.cast (ref 1) []),resolved.life.one)) = some (true,22) := by decide

/-- CR 307.5a. An instant cast in the active player's empty main phase does not trigger
an outside-sorcery-time watcher. Responding in the *same phase* with a flash permanent does.
Its cast record survives resolution, while a direct copy and a later zone change have none. -/
theorem cast_record_through_play : (do
    let watch : Face Text := {forest with abilities := [.text (.triggered (.casts .everyone (.castDuring .outsideSorceryTime)) {})]}
    let flash : Face Text := {name := "Flash permanent", types := [.artifact], cost := some {}, abilities := [.keyword .flash]}
    let s : State Text := {cards := [card watch (.battlefield .one), card (lifeSpell .instant) .hand, card flash .hand]}
    let first ← play? book s (cast .one 1)
    guard (first.waiting.isEmpty && (first.cards[1]?.bind Card.castRecord) == some ⟨.one,.sorceryTime,some (.hand .one)⟩)
    let next ← play? book first (cast .one 2)
    let trigger ← next.waiting.head?
    guard (trigger.origin == .trigger (.casts .everyone (.castDuring .outsideSorceryTime)) (.spellCast .one (ref 2 1) ⟨1,0⟩))
    let copied ← copyStackSpell? book next (ref 2 1) .two
    let copy ← copied.board.lookup (ref 3)
    guard (copy.card.castRecord.isNone && !(ObjectFilter.castDuring .outsideSorceryTime).matches copied.board copy)
    let stacked ← play? book next (.stackTriggers .one [.plain trigger.id []])
    let entered ← replay book stacked (passes .one ++ passes .one)
    let permanent ← entered.board.lookup (ref 2 2)
    guard (permanent.zone == .battlefield && (ObjectFilter.castDuring .outsideSorceryTime).matches entered.board permanent)
    return (permanent.card.castRecord, (entered.moveToTop permanent.ref .exile).cards[2]?.bind Card.castRecord)) =
    some (some ⟨.one,.outsideSorceryTime,some (.hand .one)⟩, none) := by decide +kernel

-- A previously saved activated ability lacks a timing field, even inside a
-- zone scope. A new sorcery restriction and a completed cast survive a round trip.
#guard (do
  let body : AbilityBody := {instructions := [.changeLife .controller 1]}
  let cost : ActivationCost := {}
  let scope := AbilityScope.only [.graveyard]
  let old := Lean.Json.mkObj [("activated", Lean.Json.mkObj [("cost",Lean.toJson cost),("body",Lean.toJson body)])]
  let scopedOld := Lean.Json.mkObj [("scoped", Lean.Json.mkObj [("scope",Lean.toJson scope),("text",old)])]
  let decoded ← (Lean.fromJson? (α := AbilityText) scopedOld).toOption
  let restricted := AbilityText.scoped scope (.activated cost body .asSorcery)
  let current ← (Lean.fromJson? (α := AbilityText) (Lean.toJson restricted)).toOption
  let state : State Text := {cards := [card (lifeSpell .instant) .hand], step := .endStep}
  let played ← play? book state (cast .one 0)
  let saved ← (XMage.roundTripState played).toOption
  return decoded == .scoped scope (.activated cost body .asInstant) && current == restricted &&
    saved == played && (saved.cards[0]?.bind Card.castRecord) == some ⟨.one,.outsideSorceryTime,some (.hand .one)⟩) == some true

end Qedh.Tests.SpellTiming
