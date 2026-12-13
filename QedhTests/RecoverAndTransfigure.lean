import Qedh.Game
import Qedh.Rules.CR702Recover
import Qedh.Rules.CR702Transfigure

namespace Qedh.Tests.RecoverAndTransfigure

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot, generation⟩

private def creature (name : String) (value : Nat := 2) : Face Unit :=
  {name, types := [.creature], cost := some {generic := value}, stats := some ⟨2, 3⟩}

private def card (face : Face Unit) (place : Place) (owner := Player.one) : Card Unit :=
  {printed := face, owner, place}

private def passes : List Move := [.act .one .pass, .act .two .pass]

theorem transfigure_checks_creature_and_last_mana_value : (do
    let .scoped _ (.activated cost body .asSorcery) := AbilityText.transfigure {} | none
    let (.search spec _) :: _ := body.instructions | none
    let original := card (creature "Source") (.battlefield .one)
    let after := card (creature "Source" 4) .graveyard
    let s : State Unit := {cards := [{after with generation := 1}]}
    let receipt : CostDeclaration := ⟨none, [], {}, {}, .asProduced,
      [⟨0, .sacrifice, r 0, .battlefield, .graveyard .one⟩], [], [], []⟩
    let ability : AbilityInstance Unit := {
      id := 0, source := r 0, index := 0, key := none
      controller := .one, origin := .activation cost, program := .fixed body
      declaredCost := some receipt, lastKnown := [original.baseObject 0]}
    let targets ← TargetBindings.ofList? body.targetSlots []
    let (_, plan) ← spec.resolve? s (.ability ⟨ability, [], 0, []⟩) targets
    return plan.quality) = some (.matching (.both (.hasType .creature) (.manaValue 2))) := by decide

#guard (do
    let face := {creature "Source" 4 with abilities := [.text (.transfigure {})]}
    let same := card (creature "Creature") .library
    let wrongType := card {creature "Artifact" with types := [.artifact], stats := none} .library
    let wrongValue := card (creature "Other creature" 4) .library
    let s : State Unit := {
      cards := [card face (.battlefield .one), same, {wrongType with position := 1}, {wrongValue with position := 2}]
      effects := [{
        layer := .copy
        selector := .ref (r 0)
        timestamp := 1
        change := .copyFace {face with cost := some {generic := 2}}}]}
    let activate := Action.activate (r 0) 0 []
    guard (!isLegal .empty {s with step := .upkeep} .one activate &&
      !isLegal .empty (s.moveToTop (r 0) .hand) .one (.activate (r 0 1) 0 []))
    let paid ← play? .empty s (.act .one activate)
    guard ((paid.board.lookup (r 0 1)).any (fun o => o.zone == .graveyard .one && o.manaValue == 4))
    let search ← replay .empty paid passes
    let options ← search.searchOptionsFor? .one
    guard (options.candidates == [r 1] && (play? .empty search (.findCards .one [r 2])).isNone)
    let shuffled ← play? .empty search (.findCards .one [r 1])
    let finished ← play? .empty shuffled (.shuffleOutcome [r 3, r 2])
    return finished.library .one == [r 3, r 2] &&
      (finished.board.lookup (r 1 1)).any (fun o => o.zone == .battlefield && o.values.controller == some .one)) =
    some true

private def recoverCard : Card Unit := card
  {name := "Recover", types := [.instant], abilities := [.text (.recover (.resources {life := 2}))]} .graveyard

theorem recover_uses_destination_and_look_back :
    let s : State Unit := {cards := [recoverCard, card (creature "Mine") (.battlefield .two),
      card (creature "Theirs") (.battlefield .one) .two]}
    let mine := recordCardDepartures .empty s (s.moveToTop (r 1) .graveyard) [r 1]
    let theirs := recordCardDepartures .empty s (s.moveToTop (r 2) .graveyard) [r 2]
    let exiled := recordCardDepartures .empty s (s.moveToTop (r 1) .exile) [r 1]
    let sourceInHand := s.edit (r 0) (fun c => {c with place := .hand})
    let noRecover := recordCardDepartures .empty sourceInHand (sourceInHand.moveToTop (r 1) .graveyard) [r 1]
    mine.waiting.map (·.source) == [r 0] && theirs.waiting.isEmpty && exiled.waiting.isEmpty &&
      noRecover.waiting.isEmpty := by decide

#guard (do
    let s : State Unit := {cards := [recoverCard, card (creature "Mine") (.battlefield .one)]}
    let buried := recordCardDepartures .empty s (s.moveToTop (r 1) .graveyard) [r 1]
    let [trigger] := buried.waiting | none
    let waiting ← replay .empty buried (.stackTriggers .one [.plain trigger.id []] :: passes)
    let accept := Move.answer (some .one) (.answerCost (some {}))
    let decline := Move.answer (some .one) (.answerCost none)
    let saved ← play? .empty waiting accept
    let refused ← play? .empty waiting decline
    let reentered := (waiting.moveToTop (r 0) .exile).moveToTop (r 0 1) .graveyard
    let unaffected ← play? .empty reentered decline
    return saved.life.one == 18 && saved.cards[0]?.any (·.place == .hand) &&
      refused.life.one == 20 && refused.cards[0]?.any (·.place == .exile) &&
      unaffected.cards[0]?.any (fun c => c.place == .graveyard && c.generation == 2)) = some true

end Qedh.Tests.RecoverAndTransfigure
