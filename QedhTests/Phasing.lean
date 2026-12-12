import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Phasing
open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def field (face : Face Text) (p : Player := .one) : Card Text :=
  {printed := face, owner := p, place := .battlefield p}
private def trigger (condition : Trigger) : Ability Text := .text (.triggered condition {})

set_option maxRecDepth 6500 in
/-- CR 502.1, 702.26a,p, 703.4a. A permanent may phase in while another
phases out. The untap choice uses the resulting board and cannot phase
either permanent again. -/
theorem phasing_before_untap_choice : (do
    let marked := field {grizzlyBears with abilities := [.keyword .phasing, .keyword .phasing]}
    let incoming := field {grizzlyBears with abilities := [.keyword .phasing, trigger (.phases .in_)]}
    let observer := field {forest with abilities := [
      trigger (.phases .out .any), trigger (.phases .in_ .any),
      trigger (.enters .any), trigger (.leavesBattlefield .any)]}
    let initial : State Text := {
      cards := [{marked with tapped := true}, {incoming with tapped := true, phasedOut := some ⟨.one, none⟩}, observer]
      nextUntapRules := ⟨[⟨.any, .optional⟩], []⟩}
    let started := beginTurn initial .one 3 book
    guard (started.step == .untap && started.phasingDone && started.board.lookup (r 0) == none &&
      Play.decision started book == .chooseUntap .one ⟨[], [r 1], []⟩)
    guard (started.waiting.map (·.source) == [r 2, r 1, r 2] &&
      started.waiting.map (·.origin.subject?) == [some (r 0), some (r 1), some (r 1)])
    guard ((play? book started (.chooseUntap .one [r 0])).isNone)
    let chosen ← play? book started (.chooseUntap .one [r 1])
    let returned ← chosen.board.lookup (r 1)
    return chosen.step == .upkeep && chosen.board.lookup (r 0) == none && !returned.card.tapped &&
      returned.card.controlledSinceTurnBegan == some .one && returned.canUseCreatureSymbols .one &&
      (chosen.cards[0]?).any (·.tapped)) = some true := by decide +kernel

private def equipment : Face Text := {
  name := "Equipment", types := [.artifact], subtypes := [.classified .artifact "Equipment"]}
private def aura : Face Text := {
  name := "Aura", types := [.enchantment], subtypes := [.classified .enchantment "Aura"]
  abilities := [.enchant (.permanent)]}
private def attached (face : Face Text) (p : Player) (host : Ref) : Card Text :=
  {field face p with attachment := some ⟨.object host, false⟩}

set_option maxRecDepth 6500 in
/-- CR 702.26g–h. An attachment's own phasing loses to its host's
simultaneous phase-out. Its entire attachment chain uses the host's return. -/
theorem indirect_attachments_follow_host : (do
    let parent := field {grizzlyBears with abilities := [.keyword .phasing]}
    let gear := attached {equipment with abilities := [.keyword .phasing]} .one (r 0)
    let enchantment := attached aura .two (r 1)
    let initial : State Text := {cards := [parent, gear, enchantment]}
    let first := beginTurn initial .one 3 book
    guard (first.board.isEmpty &&
      (first.cards[1]?).any (fun c => c.phasedOut == some ⟨.one, some (r 0)⟩) &&
      (first.cards[2]?).any (fun c => c.phasedOut == some ⟨.two, some (r 1)⟩))
    let other := beginTurn first .two 4 book
    guard (other.board.isEmpty && (other.applyPhasing book [] [r 2]).board.isEmpty)
    let returned := beginTurn other .one 5 book
    let equipped ← returned.board.lookup (r 1)
    let enchanted ← returned.board.lookup (r 2)
    return (returned.board.lookup (r 0)).isSome && equipped.card.attachedTo == some (r 0) &&
      enchanted.card.attachedTo == some (r 1) && (pending returned book).isEmpty) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 702.26i–j. A directly phased attachment keeps the exact host reference
and returns attached if the host remains. A new incarnation cannot take its place. -/
theorem direct_attachment_checks_incarnation : (do
    let observer := field {forest with abilities := [trigger (.attachmentChanged .attached .any),
      trigger (.attachmentChanged .unattached .any)]}
    let initial : State Text :=
      {cards := [field grizzlyBears .two, attached aura .one (r 0), observer]}
    let hidden := initial.applyPhasing book [r 1] []
    let same := hidden.applyPhasing book [] [r 1]
    guard ((same.board.lookup (r 1)).any (·.card.attachedTo == some (r 0)) && same.waiting.isEmpty)
    let departed := hidden.moveToTop (r 0) .exile
    guard ((departed.cards[1]?).any (·.attachedTo == some (r 0)))
    let different := departed.moveToTop (r 0).next (.battlefield .two)
    let returned := different.applyPhasing book [] [r 1]
    let o ← returned.board.lookup (r 1)
    return o.card.attachment.isNone && returned.waiting.isEmpty &&
      (pending returned book).any (fun action => action == .die (r 1) .illegalAura)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 702.26b–f, 514.2. Visibility ends targeting, combat participation,
and conditional effects. The token, stickers, and counters keep their
incarnation and cleanup still removes the marked damage. -/
theorem hidden_permanent_keeps_incarnation : (do
    let captive := r 0
    let sticker : PlacedSticker Text := {id := ⟨.one, 0, 0⟩, printed := ⟨.name "Bright", 0⟩, timestamp := 5}
    let token := { field grizzlyBears with
      kind := .token
      damage := 1
      counters := [.plusOne]
      stickers := [sticker]
      controlAcquired := ⟨some 1, none⟩
      controlledSinceTurnBegan := some .one }
    let lasting : Effect Text := {layer := .ptModify, timestamp := 10, selector := .ref captive, change := .addStats ⟨2,2⟩}
    let conditional := {lasting with timestamp := 11, duration := .asLongAs (.controls captive .one)}
    let temporary := {lasting with timestamp := 12, duration := .untilEndOfTurn}
    let initial : State Text := {
      cards := [token], step := .attackers, attackers := [captive]
      effects := [lasting, conditional, temporary]}
    let hidden := initial.applyPhasing book [captive] []
    guard (hidden.board.isEmpty && hidden.attackingCreatures.isEmpty && (pending hidden book).isEmpty &&
      hidden.tapStatus? captive == none && hidden.moveToTop captive .exile == hidden &&
      hidden.effects == [lasting, temporary])
    let returned := hidden.cleanupChanges.applyPhasing book [] [captive]
    let object ← returned.board.lookup captive
    return object.card.generation == 0 && object.card.kind == .token && object.card.stickers == [sticker] &&
      object.card.counters == [.plusOne] && object.card.damage == 0 &&
      object.card.controlAcquired.one == some 1 && object.card.controlledSinceTurnBegan == some .one &&
      returned.effects == [lasting] && returned.attackingCreatures.isEmpty) = some true := by decide +kernel

#guard (do
  let initial : State Text := {
    cards := [field {grizzlyBears with abilities := [.keyword .phasing]}, {field forest with tapped := true}]
    nextUntapRules := ⟨[⟨.any, .optional⟩], []⟩}
  let paused := beginTurn initial .one 3 book
  let restored ← (XMage.roundTripState paused).toOption
  return restored == paused && restored.phasingDone && restored.board.lookup (r 0) == none &&
    Play.decision restored book == .chooseUntap .one ⟨[], [r 1], []⟩) == some true

set_option maxRecDepth 6500 in
/-- CR 702.26e. A new effect selects its recipients at resolution. An
invisible permanent stays outside that selection when it phases in. -/
theorem effects_skip_hidden_recipients : (do
    let buff : Instruction [] := .continuousEffect (.permanents (.hasType .creature)) (.stats ⟨2,2⟩)
    let spell : Card Text := {
      printed := {name := "Strengthen", types := [.instant], abilities := [.text (.spell {instructions := [buff]})]}
      owner := .one
      place := .stack .one}
    let initial : State Text := {cards := [field grizzlyBears, field grizzlyBears, spell]}
    let hidden := initial.applyPhasing book [r 0] []
    let cast ← replay book hidden [.act .one .pass, .act .two .pass]
    let returned := cast.applyPhasing book [] [r 0]
    let first ← returned.board.lookup (r 0)
    let second ← returned.board.lookup (r 1)
    return first.creatureStats == some ⟨2,2⟩ && second.creatureStats == some ⟨4,4⟩) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 302.6, 702.26d. A real control change caused by a returning static
ability does not give the acquired creature continuous turn-start control. -/
theorem returning_static_control_records_acquisition : (do
    let source := field {forest with abilities := [.continuous {selector := .ref (r 1), change := .gainControl}]}
    let victim := field grizzlyBears .two
    let initial : State Text := {cards := [source, victim], upkeepsStarted := ⟨3, 2⟩}
    let hidden := initial.applyPhasing book [r 0] []
    guard ((hidden.board.lookup (r 1)).any (·.values.controller == some .two))
    let returned := beginTurn hidden .one 7 book
    let creature ← returned.board.lookup (r 1)
    return creature.values.controller == some .one && creature.card.controlAcquired.one == some 3 &&
      !creature.canUseCreatureSymbols .one) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 603.10b. A spell phases out its bound target. The permanent's own
phase-out trigger captures its pre-event characteristics and can resolve
while the source is still phased out. -/
theorem phase_out_trigger_reads_last_known_power : (do
    let watcher := field {grizzlyBears with abilities := [
      .text (.triggered (.phases .out) {instructions := [
        .adjustLife .controller .gain (.powerOf .source)]})]}
    let body := AbilityBody.withTarget (.object (.hasType .creature)) fun target =>
      [.phaseOut (.target target)]
    let spell : Card Text := {
      owner := .one
      place := .hand
      printed := {name := "Phase out", types := [.instant], cost := some {}, abilities := [.text (.spell body)]}}
    let initial : State Text := {cards := [watcher, spell]}
    let cast ← play? book initial (.act .one (.cast (r 1) [.object (r 0)]))
    let hidden ← replay book cast [.act .one .pass, .act .two .pass]
    let queued ← hidden.waiting.head?
    guard (hidden.board.lookup (r 0) == none && queued.source == r 0 &&
      (queued.lastKnown.lookup (r 0)).isSome)
    let stacked ← play? book hidden (.stackTriggers .one [.plain queued.id []])
    let done ← replay book stacked [.act .one .pass, .act .two .pass]
    return done.life.one == 22 && done.board.lookup (r 0) == none) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 723.3c. The permanent's designation survives while its exile copy
loses permission. Phasing in creates a fresh copy and the old one stays invalid. -/
theorem preparation_recreates_exile_copy : (do
    let face : Face Text := {name := "Prepare", types := [.instant], cost := some {}}
    let source := {field grizzlyBears with inset := some ⟨.preparation, face⟩}
    let initial : State Text := {cards := [source]}
    let prepared := initial.setPreparation (r 0) true
    let hidden := prepared.applyPhasing book [r 0] []
    guard ((hidden.cards[0]?).any (·.preparedSpell == some (r 1)) &&
      (pending hidden book).contains (.ceaseCopy (r 1)))
    let ceased ← stateBasedRound hidden [] (book := book)
    let returned := beginTurn ceased .one 3 book
    let original ← returned.board.lookup (r 0)
    let copy ← returned.board.lookup (r 2)
    let immediate := hidden.applyPhasing book [] [r 0]
    return original.card.preparedSpell == some (r 2) && returned.board.lookup (r 1) == none &&
      copy.values.face == face && (copy.preparedSource? returned.board).map (·.ref) == some (r 0) &&
      (pending immediate book).contains (.ceaseCopy (r 1))) = some true := by decide +kernel

end Qedh.Tests.Phasing
