import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ColorChoices
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face,place,owner}
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def faces : List ColorChoice := [.color .white,.color .blue,.color .black,.color .red,.color .green]
private def link : AbilityLink := ⟨"Protection color",none⟩
private def other : AbilityLink := ⟨"Other color",none⟩
private def selectColor (owner : Player) (color : Color) : Move := .chooseColor owner (.color color)

private def guardFace : Face Text :=
  {grizzlyBears with abilities := [.linked link (.staticRules {chooseColorAsEnters := true}),
    .keyword (.protection (.chosenColor link))]}

private def queuedEntry : Option (State Text) :=
  let face := {guardFace with abilities := (.linked other (.staticRules {chooseColorAsEnters := true})) ::
    guardFace.abilities}
  let s : State Text := {cards := [card face (.stack .one)]}
  replay book s passes

/-- CR 105.4, 607.2d and 614.1c. Two prompted choices stay distinct.
Neither the old zone nor the beneficiary's protection changes before entry. -/
theorem entry_colors_are_linked : (do
    let waiting ← queuedEntry
    guard (Play.decision waiting book == .chooseColor .one faces &&
      (waiting.board.lookup (r 0)).any (fun o => o.zone == .stack && o.card.chosenColors.isEmpty) &&
      (play? book waiting (selectColor .two .white)).isNone &&
      (play? book waiting (.chooseColor .one .artifacts)).isNone)
    let next ← play? book waiting (selectColor .one .black)
    guard (Play.decision next book == .chooseColor .one faces && (next.board.lookup (r 0 1)).isNone)
    let entered ← play? book next (selectColor .one .green)
    let ward ← entered.board.lookup (r 0 1)
    return (ward.card.colorFor (some other),ward.card.colorFor (some link),
      ward.protections.map (fun (_,quality,_) => quality))) =
    some (some .black,some .green,[.characteristic (.hasColor .green)]) := by decide +kernel

#guard (do
  let s ← queuedEntry
  let partialChoice ← play? book s (selectColor .one .red)
  return (XMage.roundTripState partialChoice).toOption == some partialChoice) == some true

/-- CR 608.2d. A color branch can depend on an already rechecked target.
An alternative is offered alongside the colors only when the instruction declares it. -/
theorem choose_color_or_artifacts : (do
    let body := AbilityBody.withTarget creatureSlot fun target =>
      let grant := fun q => Instruction.untilEndOfTurn (.target target) (.keyword (.protection q))
      [.chooseAmongColors .controller (fun c => grant (.characteristic (.hasColor c)))
        (some (grant (.characteristic (.hasType .artifact)))),.changeLife .controller 1]
    let spell : Face Text := {name := "Protection choice witness",types := [.instant],abilities := [.text (.spell body)]}
    let s : State Text := {cards := [card spell (.stack .one [.object (r 1)]),card grizzlyBears (.battlefield .one)]}
    let waiting ← replay book s passes
    guard (Play.decision waiting book == .chooseColor .one (faces ++ [.artifacts]) && waiting.life.one == 20)
    let colored ← play? book waiting (selectColor .one .white)
    let colorless ← play? book waiting (.chooseColor .one .artifacts)
    let qual := fun (result : State Text) => (result.board.lookup (r 1)).map fun o =>
      o.protections.map (fun (_,quality,_) => quality)
    return (qual colored,qual colorless,colored.life.one,colorless.life.one,
      (colored.endAt .cleanup).effects.isEmpty)) =
    some (some [.characteristic (.hasColor .white)],some [.characteristic (.hasType .artifact)],21,21,true) :=
  by decide +kernel

/-- CR 400.7 and 607.2d. Returning a permanent to the battlefield needs a
new choice and the answer only affects the new incarnation. -/
theorem new_incarnation_requires_color : (do
    let initial : State Text := {cards := [(card guardFace (.battlefield .one)).rememberColor (some link) .black]}
    let away := initial.moveToTop (r 0) .exile
    let waiting ← away.cards[0]?
    guard (waiting.chosenColors.isEmpty && (enterBattlefield? book away (r 0 1) .one).isNone &&
      (enterBattlefield? book away (r 0 1) .one (colors := [.red,.blue])).isNone)
    let back ← enterBattlefield? book away (r 0 1) .one (colors := [.blue])
    let ward ← back.board.lookup (r 0 2)
    return (ward.card.colorFor (some link),(initial.board.lookup (r 0)).bind (·.card.colorFor (some link)))) =
    some (some .blue,some .black) := by decide +kernel

/-- CR 103.6a, 116.2a and 614.1c. Opening and land entries can declare
color witnesses along with the action that immediately commits the entrant. -/
theorem opening_and_land_color_witnesses : (do
    let land := {forest with abilities := .opening .beginOnBattlefield :: guardFace.abilities}
    let s : State Text := {cards := [card land .hand]}
    let pregame : Pregame Text := ⟨s,[.one],[],.both []⟩
    guard ((play? book s (.act .one (.playLand (r 0)))).isNone)
    let played ← play? book s (.act .one (.playLand (r 0) (colors := [.blue])))
    let started ← pregame.step? book (.useCard .one (r 0) .beginOnBattlefield (colors := [.red]))
    let color := fun (st : State Text) => (st.board.lookup (r 0 1)).bind (·.card.colorFor (some link))
    return (color played,color started.state,played.landsPlayed.one,started.state.landsPlayed.one)) =
    some (some .blue,some .red,1,0) := by decide +kernel

/-- CR 610.3a. A witnessed return has a fresh choice and no intervening
prompt. The checked choice is installed on the actual arriving object. -/
theorem return_witness_installs_choice : (do
    let s : State Text := {cards := [card guardFace .exile]}
    let claim : ZoneReturn := ⟨r 10,r 0,.battlefield .one⟩
    guard ((applyZoneReturns book s [claim]).returnInputs.isNone)
    let input : ReturnEntryChoice := {object := r 0,player := .one,colors := [.white]}
    let entered := applyZoneReturns book {s with returnInputs := some [input]} [claim]
    let token ← entered.board.lookup (r 0 1)
    return (token.card.colorFor (some link),entered.returnInputs)) =
    some (some .white,some []) := by decide +kernel

/-- CR 707, 101.4a. Copied entrants get independent color choices, collected
in active-player order, before either token is committed. -/
theorem token_copies_choose_independently : (do
    let body := AbilityBody.withTarget creatureSlot fun target =>
      [.createTokenCopy .eachPlayer target 1,.changeLife .controller 1]
    let spell : Face Text := {name := "Token copy witness",types := [.instant],abilities := [.text (.spell body)]}
    let s : State Text := {cards := [card spell (.stack .one [.object (r 1)]),
      (card guardFace (.battlefield .one)).rememberColor (some link) .black]}
    let first ← replay book s passes
    guard (first.cards.length == 2 && Play.decision first book == .chooseColor .one faces)
    let second ← play? book first (selectColor .one .white)
    guard (second.cards.length == 2 && second.life.one == 20 && Play.decision second book == .chooseColor .two faces)
    let done ← play? book second (selectColor .two .red)
    let tokens := done.board.filter (·.card.isToken)
    return (tokens.map (fun o => (o.controllerOrOwner,o.protections.map (fun (_,quality,_) => quality))),done.life.one)) =
    some ([(.one,[.characteristic (.hasColor .white)]),(.two,[.characteristic (.hasColor .red)])],21) :=
  by decide +kernel

end Qedh.Tests.ColorChoices
