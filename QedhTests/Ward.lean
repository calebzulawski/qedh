import Qedh.Play
import QedhTests.XMage.Snapshot
import Qedh.Rules.CR702Ward

namespace Qedh.Tests.Ward
open Cards

private def r (slot : Nat) (generation : Nat := 0) : Ref := ⟨slot, generation⟩
private def card (face : Face Text) (p : Player) (place : Place) : Card Text :=
  {printed := face, owner := p, place}
private def bear (p : Player) (abilities : List (Ability Text) := []) : Card Text :=
  card {grizzlyBears with abilities} p (.battlefield p)
private def instant (body : AbilityBody) (extra : List (Ability Text) := []) : Face Text :=
  {name := "Test spell", types := [.instant], cost := some {}, abilities := .text (.spell body) :: extra}
private def oneTarget : AbilityBody := AbilityBody.withTarget creatureSlot fun _ => []
private def twoTargets : AbilityBody := AbilityBody.withTargets [creatureSlot, creatureSlot] fun _ _ => []
private def passes (p : Player := .one) := [Move.act p .pass, .act p.opponent .pass]
private def stackFor (s : State Text) (p : Player) : Option (State Text) :=
  let ids := ((s.triggersToPlace.filter (·.controller == p)).map (fun a => TriggerChoice.plain a.id))
  play? book s (.stackTriggers p ids)
private def targeting (s : State Text) := s.waiting.filterMap (·.origin.targetingObject?)
private def manaWard (n : Nat) : Ability Text := .ward (.resources {mana.generic := n})

theorem ward_distinct_relationships_and_instances : (do
    let initial : State Text := {cards :=
      [card (instant twoTargets) .one .hand, bear .two [manaWard 1, manaWard 2], bear .two [manaWard 1]]}
    let duplicate ← play? book initial (.act .one (.cast (r 0) [.object (r 1), .object (r 1)]))
    let separate ← play? book initial (.act .one (.cast (r 0) [.object (r 1), .object (r 2)]))
    let self ← play? book {initial with cards := [card (instant oneTarget) .one .hand, bear .one [manaWard 1]]}
      (.act .one (.cast (r 0) [.object (r 1)]))
    return duplicate.waiting.map (·.index) == [0, 1] &&
      targeting duplicate == [.spell (r 0 1), .spell (r 0 1)] &&
      separate.waiting.map (·.source) == [r 1, r 1, r 2] && self.waiting.isEmpty) = some true := by decide +kernel

theorem ward_samples_x_at_resolution_and_retains_payer : (do
    let green := Mana.colored .green
    let scaled := Ability.ward (.resources {mana.symbols := [.variable]} (.powerOf .source))
    let initial : State Text := {
      cards := [card (instant oneTarget) .one .hand, bear .two [scaled]]
      mana := ⟨[green, green, green], []⟩}
    let cast ← play? book initial (.act .one (.cast (r 0) [.object (r 1)]))
    let stacked ← stackFor cast .two
    let grown := changeCounterBatch book stacked.board stacked [⟨.object (r 1), .plusOne, 1, some .two, true⟩]
    let changed := grown.observeGameTransition {grown with effects := [{
      selector := .ref (r 0 1), layer := .control, change := .setController .two,
      timestamp := grown.nextEffectTimestamp}]} book
    let left := exileTogether book changed [r 1]
    let asked ← replay book left (passes)
    let offer ← asked.resolutionOffer? book
    guard (offer.actor == some .one && offer.request == .payCost .optional (.resources {mana.symbols := [.variable]} 3))
    let rejected ← play? book asked (.answerCost .one none)
    let paid ← play? book asked (.answerCost .one (some {spent := [green, green, green]}))
    return rejected.stack.isEmpty && (rejected.board.lookup (r 0 2)).any (·.zone == .graveyard .one) &&
      paid.stack.map (·.controller) == [.two] && paid.mana.one.isEmpty) = some true := by decide +kernel

theorem ward_counters_activation_and_accepts_zone_cost : (do
    let ability : Ability Text := .text (.activated {} oneTarget)
    let price := ResolutionCost.zonePayments (slots := []) [.choose .discard .any]
    let initial : State Text := {cards := [bear .one [ability], bear .two [.ward price], card forest .one .hand]}
    let announced ← play? book initial (.act .one (.activate (r 0) 0 [.object (r 1)]))
    guard (targeting announced == [.ability 0] && announced.waiting.map (·.id) == [1])
    let stacked ← stackFor announced .two
    let asked ← replay book stacked (passes)
    let countered ← play? book asked (.answerCost .one none)
    let paid ← play? book asked (.answerCost .one (some {}) (zonePayments := [(0, r 2)]))
    return countered.stack.isEmpty && (countered.board.lookup (r 2)).any (·.zone == .hand .one) &&
      paid.stack.map StackObject.id == [.ability 0] &&
      (paid.board.lookup (r 2 1)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem ward_respects_uncounterable : (do
    let protection : Ability Text := .text (.staticRules {prohibitions := [.counterSelf]})
    let initial : State Text := {cards := [card (instant oneTarget [protection]) .one .hand, bear .two [manaWard 1]]}
    let cast ← play? book initial (.act .one (.cast (r 0) [.object (r 1)]))
    let stacked ← stackFor cast .two
    let asked ← replay book stacked (passes)
    let left ← play? book asked (.answerCost .one none)
    return left.stack.map StackObject.id == [.spell (r 0 1)] && left.resolutionPrompt.isNone) =
    some true := by decide +kernel

theorem retargeting_uses_set_difference : (do
    let initial : State Text := {cards := [
      card (instant twoTargets) .one (.stack .one [.object (r 1), .object (r 2)]),
      bear .two [manaWard 1], bear .two [manaWard 1], bear .two [manaWard 1]]}
    let item := StackId.spell (r 0)
    let swapped ← changeStackTargets? book initial item .chooseNew [.object (r 2), .object (r 1)]
    let new ← changeStackTargets? book swapped item .chooseNew [.object (r 2), .object (r 3)]
    let returned ← changeStackTargets? book new item .chooseNew [.object (r 2), .object (r 1)]
    return swapped.waiting.isEmpty && new.waiting.map (·.source) == [r 3] &&
      returned.waiting.map (·.source) == [r 3, r 1] && targeting returned == [item, item]) =
    some true := by decide +kernel

theorem ward_observes_a_resolving_retarget : (do
    let redirect := instant (AbilityBody.withTarget (.stackObject .any) fun item => [.changeTargets item .chooseNew true])
    let initial : State Text := {cards := [
      card (instant oneTarget) .one (.stack .one [.object (r 1)]),
      bear .two, bear .two [manaWard 1], card redirect .one .hand]}
    let cast ← play? book initial (.act .one (.cast (r 3) [.object (r 0)]))
    let asked ← replay book cast (passes)
    let unchanged ← play? book asked (.changeTargets .one none)
    let changed ← play? book asked (.changeTargets .one (some [.object (r 2)]))
    return unchanged.waiting.isEmpty && targeting changed == [.spell (r 0)] &&
      changed.stack.map (·.targets) == [[.object (r 2)]] &&
      changed.priorityCheckpoint? book == some (.stackTriggers .two)) = some true := by decide +kernel

theorem copies_establish_their_final_targets : (do
    let initial : State Text := {cards := [card (instant oneTarget) .one (.stack .one [.object (r 1)]),
      bear .two [manaWard 1], bear .two [manaWard 1]]}
    let first ← copyStackSpell? book initial (r 0) .one
    let second ← copyStackSpell? book first (r 0) .one (some [.object (r 2)])
    let theirCopy ← copyStackSpell? book second (r 0) .two
    let ability : Ability Text := .text (.activated {} oneTarget)
    let fromAbility : State Text := {cards := [bear .one [ability], bear .two [manaWard 1]]}
    let activated ← play? book fromAbility (.act .one (.activate (r 0) 0 [.object (r 1)]))
    let copied ← copyStackObject? book activated (.ability 0) .one
    return theirCopy.waiting.map (·.source) == [r 1, r 2] &&
      targeting theirCopy == [.spell (r 3), .spell (r 4)] &&
      targeting copied == [.ability 0, .ability 2]) = some true := by decide +kernel

private def activePlacement : Option (State Text) := do
  let first : Ability Text := .text (.triggered (.begins .controller (.step .upkeep)) oneTarget)
  let witness : Ability Text := .text (.triggered (.becomesTarget .any) {})
  let second : Ability Text := .text (.triggered (.begins .everyone (.step .upkeep)) {})
  let initial : State Text := {cards := [bear .one [first, witness], bear .two [second, manaWard 1]]}
  let upkeep := beginUpkeep book initial
  play? book upkeep (.stackTriggers .one [.plain 0 [.object (r 1)]])

theorem targeting_during_placement_waits_for_the_next_batch : (do
    let active ← activePlacement
    guard (active.placingTriggerIds == [1] && active.waiting.map (·.id) == [1, 2, 3] &&
      active.priorityCheckpoint? book == some (.stackTriggers .two) &&
      (play? book active (.stackTriggers .two [.plain 1, .plain 3])).isNone)
    let opponent ← stackFor active .two
    let laterActive ← stackFor opponent .one
    let laterOpponent ← stackFor laterActive .two
    let offered ← replay book laterOpponent (passes)
    let declined ← play? book offered (.answerCost .one none)
    return laterOpponent.placingTriggerIds.isEmpty && laterOpponent.stack.map StackObject.id ==
      [.ability 3, .ability 2, .ability 1, .ability 0] &&
      declined.stack.map StackObject.id == [.ability 2, .ability 1]) = some true := by decide +kernel

#guard (do
  let active ← activePlacement
  let saved ← (XMage.roundTripState active).toOption
  return saved == active && saved.triggersToPlace.map (·.id) == [1] &&
    targeting saved == [.ability 0, .ability 0] &&
    stackFor saved .two == stackFor active .two) == some true

theorem royal_role_triggers_before_it_is_sacrificed_to_cast : (do
    let create := instant {instructions := [
      .createAttachedTokens (.one .controller) (.predefined .royalRole) 1 (.object (.specific (r 1)))]}
    let additional : Ability Text := .text (.staticRules {costRules :=
      [{onlySelf := true, change := .additionalZone .sacrifice (.hasType .enchantment) false}]})
    let initial : State Text := {cards := [card create .one (.stack .one), bear .two,
      card (instant oneTarget [additional]) .one .hand]}
    let attached ← replay book initial (passes)
    let bearer ← attached.board.lookup (r 1)
    let token ← attached.board.lookup (r 3)
    guard (bearer.creatureStats == some ⟨3, 3⟩ && token.values.face.name == "Royal" &&
      token.card.attachedTo == some (r 1) && token.card.isToken &&
      token.values.face.isRole && token.values.face.colors.isEmpty)
    let choices : AnnouncementChoices := {zonePayments := [(0, r 3)]}
    guard ((play? book attached (.act .one (.cast (r 2) [.object (r 1)]))).isNone)
    let move ← Play.prepareCast? book attached .one (r 2) [.object (r 1)] (choices := choices)
    let paid ← play? book attached move
    return targeting paid == [.spell (r 2 1)] && paid.waiting.map (·.source) == [r 1] &&
      (paid.board.lookup (r 3 1)).any (·.zone == .graveyard .one) &&
      (paid.board.lookup (r 1)).any (fun o => o.creatureStats == some ⟨2, 2⟩)) = some true := by decide +kernel

end Qedh.Tests.Ward
