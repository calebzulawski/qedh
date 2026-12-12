import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Splice
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def splice (slot : Nat) (ability := 1) : SpliceChoice := {card := r slot,ability}
private def card (face : Face Text) (place : Place := .hand) (owner := Player.one) : Card Text :=
  {printed := face, owner, place}
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def arcane : Subtype := .classified .spell "Arcane"
private def spell (name : String) (body : AbilityBody) : Face Text :=
  {name, types := [.instant], colors := [.blue], subtypes := [arcane],
    cost := some {}, abilities := [.text (.spell body)]}

private def mountain : Face Text :=
  {forest with name := "Mountain", subtypes := [.mountain]}

private def torrentCast : Option (State Text) := do
  let s : State Text := {cards := [card XMage.lavaSpike,card XMage.torrentOfStone,
    card grizzlyBears (.battlefield .two) .two,
    card mountain (.battlefield .one),card mountain (.battlefield .one)]}
  let choices : AnnouncementChoices := {splices := [splice 1], zonePayments := [(0,r 3),(1,r 4)]}
  let target : List Target := [.player .two,.object (r 2)]
  guard ((Play.prepareCast? book s .one (r 0) [.player .two] (choices := choices)).isNone &&
    (Play.prepareCast? book s .one (r 0) target (choices := {choices with zonePayments := [(0,r 3),(1,r 3)]})).isNone)
  let cast ← Play.prepareCast? book s .one (r 0) target (choices := choices)
  play? book s cast

/-- CR 601.2b/f–h and 702.47a/d/e. The caster can tap a Mountain for the
main spell and sacrifice it for splice. The added effect gets its own target. -/
theorem nonmana_splice_cost : (do
    let s ← torrentCast
    let host ← s.board.lookup (r 0).next
    let locked ← host.card.declaredCost
    guard (locked.total.mana.exact == [.colored .red] && locked.zoneChanges.length == 2 &&
      host.manaValue == 1 && host.values.face.name == "Lava Spike" && host.values.face.types == [.sorcery])
    let resolved ← replay book s (passes ++ [.stateBased []])
    return resolved.life.two == 17 && (resolved.cards[0]?).any (fun c => c.place == .graveyard && c.splices.isEmpty) &&
      (resolved.cards[1]?).any (·.place == .hand) && (resolved.cards[2]?).any (·.place == .graveyard)) =
    some true := by decide +kernel

#guard torrentCast.isSome && torrentCast.all (fun s => (XMage.roundTripState s).toOption == some s)

private def lifeSplice (name : String) (text : Instruction []) : Face Text :=
  let f := spell name {instructions := [text]}
  {f with abilities := f.abilities ++ [.text (.splice (.hasType .instant) {})]}

/-- CR 702.47b and 702.102c. Both halves of a fused spell resolve before
the chosen splice order. Multiple cards with the same name may contribute. -/
theorem declared_order_after_fused_text : (do
    let left := spell "Left witness" {instructions := [.changeLife .controller 2]}
    let left := {left with abilities := left.abilities ++ [.keyword .fuse]}
    let right := spell "Right witness" {instructions := [.changeLife .controller 4]}
    let first := lifeSplice "Splice witness" (.setLife .controller 10)
    let second := lifeSplice "Other splice witness" (.changeLife .controller 3)
    let main := {card left with splitRight := some right}
    let s : State Text := {cards := [main,card first,card second,card first]}
    let cast := fun choices => Play.prepareCast? book s .one (r 0) (face := .split .fused) (choices := {splices := choices})
    let a := splice 1
    let b := splice 2
    let c := splice 3
    guard ((cast [a,a]).isNone && (cast [a,c]).isSome)
    let resolve := fun choices => do replay book (← cast choices >>= play? book s) passes
    return ((← resolve [a,b]).life.one,(← resolve [b,a]).life.one)) = some (13,10) :=
  by decide +kernel

/-- CR 601.2b and 702.47a–b. The reveal batch contains each selected
physical card. A card outside the caster's hand or an ineligible spell cannot supply a choice. -/
theorem announcement_checks_the_hand_and_reveals_each_card : (do
    let main := spell "Arcane witness" {}
    let donor := lifeSplice "Splice witness" (.changeLife .controller 1)
    let watcher := {alphaMyr with abilities := [.text (.triggered (.reveals .everyone .any) {})]}
    let s : State Text := {
      cards := [card main,card donor,card donor,card donor .hand .two,card watcher (.battlefield .two) .two]}
    let cast := fun position choices => Play.prepareCast? book position .one (r 0) (choices := {splices := choices})
    let badHost := s.edit (r 0) fun c => {c with printed.types := [.sorcery]}
    guard ((cast s [splice 3]).isNone && (cast s [splice 1 0]).isNone &&
      (cast badHost [splice 1]).isNone &&
      (cast (s.moveToTop (r 1) .graveyard) [{splice 1 with card := (r 1).next}]).isNone)
    let proposed ← cast s [splice 2,splice 1] >>= play? book s
    let events := proposed.waiting.filterMap (·.origin.revealedCard?)
    return events.length == 2 && events.contains (r 1) && events.contains (r 2) &&
      [r 1,r 2].all (fun ref => (proposed.board.lookup ref).any (·.zone == .hand .one))) =
    some true := by decide +kernel

private def glacialRay : Face Text :=
  let text := AbilityBody.withTarget TargetSlot.anyDamageTarget fun target => [.damageTarget target 2]
  let mana : PrintedManaCost := {generic := 1,exact := [.colored .red]}
  {spell "Glacial Ray" text with
    colors := [.red], cost := some mana
    abilities := [.text (.spell text),.text (.splice (.hasSubtype arcane) {resources.mana := mana})]}

private def blueCast : Option (State Text) := do
  let main := spell "Blue Arcane witness" {instructions := [.changeLife .controller 1]}
  let discard : CostRule := {onlySelf := true,change := .additionalZone .discard .any}
  let main := {main with abilities := main.abilities ++ [.text (.staticRules {costRules := [discard]})]}
  let enemy := {grizzlyBears with
    stats := some ⟨3,6⟩
    abilities := [.keyword (.protection (.characteristic (.hasColor .red)))]}
  let s : State Text := {
    cards := [card main,card glacialRay,card enemy (.battlefield .two) .two,card enemy (.battlefield .two) .two]
    mana := ⟨[.colorless,.colored .red],[]⟩}
  let choices : AnnouncementChoices := {splices := [splice 1], zonePayments := [(0,r 1)]}
  let paid ← Play.prepareCast? book s .one (r 0) [.object (r 2)] (choices := choices)
  play? book s paid

/-- CR 702.47c, 707.10. The original blue spell deals damage, even though
its red donor was discarded as a cost. The copy inherits text and can retarget. -/
theorem source_and_copy_use_saved_text : (do
    let s ← blueCast
    let original ← s.board.lookup (r 0).next
    guard ((s.cards[1]?).any (·.place == .graveyard) && original.values.face.colors == [.blue] &&
      original.card.splices.map (·.choice.card) == [r 1] &&
      (s.copiableFace? original.ref).any (fun f => f.abilities.length == 2))
    let copied ← copyStackSpell? book s original.ref .one (some [.object (r 3)])
    let copy ← copied.board.lookup (r 4)
    guard (copy.card.splices == original.card.splices && copy.card.castRecord.isNone)
    let done ← replay book copied (passes ++ [.stateBased []] ++ passes)
    return done.life.one == 22 && (done.cards[2]?).any (·.damage == 2) && (done.cards[3]?).any (·.damage == 2)) =
    some true := by decide +kernel

/-- CR 608.2b and 702.47d. The one target came from the added text.
Losing it prevents the main spell's untargeted instruction too. -/
theorem lost_spliced_target_stops_whole_spell : (do
    let s ← blueCast
    let done ← replay book (s.moveToTop (r 2) .exile) passes
    return done.life.one == 20 && (done.cards[0]?).any (fun c => c.place == .graveyard && c.splices.isEmpty)) =
    some true := by decide +kernel

end Qedh.Tests.Splice
