import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Planeswalkers
open Cards

private def ref (slot : Nat) (generation := 0) := Ref.mk slot generation
private def card (f : Face Text) (p : Player) (place : Place) : Card Text := {printed := f, owner := p, place}
private def walker : Face Text := {
  name := "Walker", types := [.planeswalker], supertypes := [.legendary], subtypes := [.classified .planeswalker "Jace"],
  startingLoyalty := 3, cost := some {} }
private def onField (p : Player) (f : Face Text) : Card Text := {card f p (.battlefield p) with controlledSinceTurnBegan := some p}
private def charged (p : Player) (f : Face Text := walker) : Card Text :=
  {onField p f with counters := List.replicate 3 .loyalty}
private def loyalty (s : State Text) (r : Ref) := (s.board.lookup r).bind (·.counterCharacteristic? .loyalty)
private def passes (p : Player) : List Move := [.act p .pass, .act p.opponent .pass]

/-- The cast must begin in the caster's ordinary sorcery window. Resolution uses the
spell controller to place the permanent, even if the physical card has another owner. -/
theorem casting_and_control : (do
    let s : State Text := {cards := [card walker .one .hand,card walker .one .hand]}
    let cast := fun i => Move.act .one (.cast (ref i) [])
    guard ((play? book {s with active := .two} (cast 0)).isNone && (play? book {s with step := .upkeep} (cast 0)).isNone &&
      (play? book {s with window := .priority .two} (cast 0)).isNone)
    let stacked ← play? book s (cast 0)
    guard (stacked.stack.map StackObject.id == [.spell (ref 0 1)] && (play? book stacked (cast 1)).isNone)
    let done ← replay book stacked (passes .one)
    guard (loyalty done (ref 0 2) == some 3 && (done.cards[0]?).map Card.place == some (.battlefield .one))
    let stolen : State Text := {cards := [card walker .one (.stack .two)]}
    let resolved ← replay book stolen (passes .one)
    let o ← resolved.board.lookup (ref 0 1)
    return (o.zone, o.values.controller, o.card.owner)) = some (.battlefield,some .two,.one) := by decide

theorem planeswalker_subtypes :
    TypeLine.parse? "Planeswalker — Jace Chandra" = some ⟨[],[.planeswalker],
      [.classified .planeswalker "Jace", .classified .planeswalker "Chandra"]⟩ ∧
    SubtypeFamily.planeswalker.names.all (fun n => !n.toList.isEmpty && !n.toList.contains ' ') = true := by decide

/-- Old printings supply Oracle characteristics. Legendary planeswalkers with the
same subtype and different names coexist. A shared name matters only for legends. -/
theorem legend_rule : (do
    let print : CardPrinting Text := {oracle := walker, fields := [⟨.typeLine,"Planeswalker — Jace",.belowIllustration⟩]}
    let original := {(print.card .one (.battlefield .one)) with counters := List.replicate 3 .loyalty}
    let s : State Text := {cards := [original,charged .one {walker with name := "Other Jace"},
      charged .two,charged .one {walker with supertypes := []}]}
    guard (print.printedTypeLines == ["Planeswalker — Jace"] && original.printed.supertypes == [.legendary] && (pending s).isEmpty)
    let duplicate := {s with cards := s.cards ++ [charged .one]}
    guard (pending duplicate == [.legend .one walker.name [ref 0,ref 4]])
    let next ← play? book duplicate (.stateBased [4] [ref 0])
    return next.cards.map Card.place) = some [.battlefield .one,.battlefield .one,.battlefield .two,.battlefield .one,.graveyard] := by decide

private def combat (f : Face Text := walker) : State Text := {
  cards := [onField .one grizzlyBears,charged .two f,onField .two grizzlyBears], step := .attackers, window := .turnAction }
private def attack : Move := .act .one (.attackDefenders [⟨ref 0,.object (ref 1)⟩])
private def unblocked : List Move := passes .one ++ [.act .two (.block [])] ++ passes .one

/-- Declaring an attack on a planeswalker with hexproof does not target it. Its
loyalty decreases by the attacker's power, and the defending player takes no damage. -/
theorem attack_planeswalker : (do
    let s := combat {walker with abilities := [.keyword .hexproof]}
    guard ((play? book s (.act .one (.attackDefenders [⟨ref 0,.object (ref 2)⟩]))).isNone)
    let attacked ← play? book s attack
    guard (defendingTarget attacked attacked.board (ref 0) == some (.object (ref 1)))
    let ready ← replay book attacked unblocked
    guard ((play? book ready (.act .one (.damage [⟨ref 0,.player .two,2⟩]))).isNone)
    let dealt ← play? book ready (.act .one (.damage [⟨ref 0,.object (ref 1),2⟩]))
    return (dealt.life, loyalty dealt (ref 1))) = some (⟨20,20⟩,some 1) := by decide

/-- CR 506.4c. A single resolving spell removes and restores the attacked permanent's
type in two instructions. The attacker can still be blocked. If unblocked it assigns nothing. -/
theorem defender_lost_during_resolution : (do
    let shift := AbilityBody.withTarget (.permanent (.hasType .planeswalker)) fun t => [
      .untilEndOfTurn (.target t) (.typeLine [.removeTypes [.planeswalker]]),
      .untilEndOfTurn (.target t) (.typeLine [.addTypes [.planeswalker]])]
    let spell : Face Text := {name := "Change types", types := [.instant], cost := some {}, abilities := [.text (.spell shift)]}
    let s := {combat with cards := (combat).cards ++ [card spell .one .hand]}
    let shifted ← replay book s ([attack,.act .one (.cast (ref 3) [.object (ref 1)])] ++ passes .one)
    guard (loyalty shifted (ref 1) == some 3 && shifted.attackers == [ref 0] && (defendingTarget shifted shifted.board (ref 0)).isNone)
    let blockers ← replay book shifted (passes .one)
    let blocked ← replay book blockers ([.act .two (.block [⟨ref 2,ref 0⟩])] ++ passes .one)
    let traded ← play? book blocked (.act .one (.damage [⟨ref 0,.object (ref 2),2⟩]))
    guard ((traded.cards[0]?).map Card.damage == some 2 && (traded.cards[2]?).map Card.damage == some 2 &&
      loyalty traded (ref 1) == some 3)
    let ready ← replay book blockers ([.act .two (.block [])] ++ passes .one)
    guard (forcedDamage? ready == some [] && !isLegal book ready .one (.damage [⟨ref 0,.object (ref 1),2⟩]) &&
      !isLegal book ready .one (.damage [⟨ref 0,.player .two,2⟩]))
    let next ← play? book ready (.act .one (.damage []))
    return (next.life, loyalty next (ref 1))) = some (⟨20,20⟩,some 3) := by decide +kernel

/-- Losing and regaining control removes just this defender. Another creature
attacking the player continues to assign its damage to that player. -/
theorem defender_changes_controller : (do
    let s := {combat with cards := (combat).cards ++ [onField .one grizzlyBears]}
    let attacked ← play? book s (.act .one (.attackDefenders [⟨ref 0,.object (ref 1)⟩,⟨ref 3,.player .two⟩]))
    let control : Effect Text := {layer := .control, selector := .ref (ref 1), timestamp := 1, change := .setController .one}
    let lost := attacked.observeTransition {attacked with effects := [control]}
    let returned := lost.observeTransition {lost with effects := []}
    guard ((defendingTarget returned returned.board (ref 0)).isNone &&
      (defendingTarget returned returned.board (ref 2)).isNone)
    let ready ← replay book returned unblocked
    let hits ← forcedDamage? ready
    guard (hits == [⟨ref 3,.player .two,2⟩])
    let next ← play? book ready (.act .one (.damage hits))
    return (next.life.two, loyalty next (ref 1))) = some (18,some 3) := by decide

-- Legacy snapshots stored a pair of references for each attacked permanent.
-- New snapshots must preserve the removed defender even after its type is restored.
#guard (do
  let old ← (Lean.fromJson? (α := PermanentAttack) (Lean.toJson (ref 0,ref 1))).toOption
  let removed := {old with defenderRemoved := true}
  let saved : State Text := {combat with attackers := [ref 0], attackedPermanents := [removed]}
  let loaded ← (Lean.fromJson? (α := State Text) (Lean.toJson saved)).toOption
  return old == ⟨ref 0,ref 1,false⟩ && saved == loaded && (defendingTarget loaded loaded.board (ref 0)).isNone) == some true

/-- A spell aimed at the player and the same spell aimed at their planeswalker have
separate recipients. The zero-loyalty checkpoint moves the latter to its owner's graveyard. -/
theorem direct_damage : (do
    let bolt ← XMage.catalog.find? (·.name == "Lightning Bolt")
    let red := Mana.colored .red
    let start : State Text := {cards := [charged .two,card bolt .one .hand], mana := ⟨[red],[]⟩}
    let fire := fun t => replay book start (.act .one (.cast (ref 1) [t]) {spent := [red]} :: passes .one)
    let player ← fire (.player .two)
    guard (player.life.two == 17 && loyalty player (ref 0) == some 3)
    let hit ← fire (.object (ref 0))
    guard (hit.life.two == 20 && pending hit == [.die (ref 0) .zeroLoyalty])
    let done ← play? book hit (.stateBased [0])
    return (done.board.lookup (ref 0 1)).map Object.zone) = some (some (.graveyard .two)) := by decide

end Qedh.Tests.Planeswalkers
