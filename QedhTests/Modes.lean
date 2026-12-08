import QedhTests.XMage

namespace Qedh.Tests.Modes
open Cards

private def r (i : Nat) (generation := 0) : Ref := ⟨i,generation⟩
private def modeSpell (group : ModalAbility) : Face Text :=
  {name := "Modal spell",types := [.instant],cost := some {},abilities := [.text (.modalSpell group)]}
private def start (group : ModalAbility) : State Text := {cards := [{printed := modeSpell group,owner := .one,place := .hand}]}
private def spell := r 0 1
private def life (op : Instruction []) : SpellMode := {body := {instructions := [op]}}
private def setLife := life (.adjustLife .controller .set (.constant 7))
private def gain := life (.changeLife .controller 2)
private def targeted : SpellMode := {body := AbilityBody.withTarget .player fun p => [.changeLife (.target p) (-1)]}
private def group : ModalAbility := {first := setLife,second := gain,further := [targeted],limit := .count 1 3}
private def cast (s : State Text) (choices : ModeChoices) (ts : List Target := []) : Option (State Text) := do
  play? book s (← Play.prepareCast? book s .one (r 0) ts (modes := choices))
private def finish (s : State Text) := replay book s [.act .one .pass,.act .two .pass]

-- A noncommuting pair distinguishes printed order from the order of announcement.
theorem resolution_order :
    (cast (start group) [[1,0]]).any (fun s =>
      (s.cards[0]?).any (·.chosenModes == [[0,1]]) &&
      (finish s).any (fun t => t.life .one == 9 && (t.cards[0]?).any (·.chosenModes.isEmpty))) := by decide +kernel

#guard (do
  let s ← cast (start group) [[1,0]]
  let t ← (XMage.roundTripState s).toOption
  return t == s && (finish t).any (fun u => u.life .one == 9)) == some true

theorem mode_targets :
    let s := start group
    (cast s [[0]]).isSome ∧ (cast s [[0]] [.player .two]).isNone ∧
    (cast s [[2]]).isNone ∧ (cast s [[2]] [.player .two]).isSome ∧
    (cast s []).isNone ∧ (cast s [[]]).isNone ∧ (cast s [[3]]).isNone ∧
    (cast s [[1],[0]]).isNone ∧ (cast s [[2,2]] [.player .one,.player .two]).isNone := by decide +kernel

theorem repeat_targets_and_copy :
    let s := start {group with allowRepeats := true}
    (cast s [[2,2]] [.player .two,.player .two]).any (fun t =>
      (copyStackSpell? book t spell .two (some [.player .two])).isNone &&
      (copyStackSpell? book t spell .two (some [.player .one,.player .two])).any (fun u =>
        u.stack.map StackObject.targets == [[.player .one,.player .two],[.player .two,.player .two]] &&
        (u.cards[1]?).any (·.chosenModes == [[2,2]]) &&
        (finish u >>= (play? book · (.stateBased [])) >>= finish).any (fun v => v.life .one == 19 && v.life .two == 17))) := by decide +kernel

theorem retarget_preserves_modes :
    (cast (start group) [[2]] [.player .two]).any (fun t =>
      (changeStackTargets? book t (.spell spell) .one []).isNone &&
      (changeStackTargets? book t (.spell spell) .one [.player .one]).any (fun u =>
        (u.cards[0]?).any (·.chosenModes == [[2]]) &&
        (finish u).any (fun v => v.life .one == 19 && v.life .two == 20))) := by decide +kernel

private def weighted : ModalAbility where
  first := setLife
  second := {gain with pawprints := 2}
  further := [{targeted with pawprints := 3}]
  limit := .pawprints 5
  allowRepeats := true

theorem weighted_modes :
    let s := start weighted
    (cast s [[]] >>= finish).any (fun t => t.life .one == 20) ∧
    (cast s [[2,1]] [.player .two] >>= finish).any (fun t => t.life .one == 22 && t.life .two == 19) ∧
    (cast s [[1,1,0]] >>= finish).any (fun t => t.life .one == 11) ∧
    (cast s [[1,1,1]]).isNone ∧ (cast s [[2,2]] [.player .one,.player .two]).isNone := by decide +kernel

private def priced : ModalAbility where
  first := {gain with additionalCost := some {mana := {generic := 1}}}
  second := {targeted with additionalCost := some {life := 3}}
  limit := .count 1 2

theorem costs_follow_modes :
    let s := start priced
    let funded := {s with mana := ⟨[.colorless],[]⟩}
    canProposeCast book s .one (r 0) [] (modes := [[0]]) ∧ (cast s [[0]]).isNone ∧
    (cast s [[1]] [.player .two]).any (fun t => t.life .one == 17) ∧
    (cast funded [[1,0]] [.player .two]).any (fun t => t.life .one == 17 && (t.mana .one).isEmpty &&
      (t.cards[0]?.bind Card.declaredCost).any (fun d => d.total == ⟨{generic := 1},3⟩ &&
        d.adjustments.map (·.origin.rule) == [0,1])) := by decide +kernel

-- Distinct modal paragraphs have independent local indices. An unconditional
-- instruction between them participates in the same resolution.
theorem multiple_paragraphs :
    let face := {modeSpell group with abilities := [.text (.modalSpell group),
      .text (.spell {instructions := [.changeLife .controller 3]}),.text (.modalSpell group)]}
    let s : State Text := {cards := [{printed := face,owner := .one,place := .hand}]}
    (cast s [[0],[1]] >>= finish).any (fun t => t.life .one == 12) ∧ (cast s [[0]]).isNone := by decide +kernel

theorem casting_a_card_copy_chooses_its_own_modes : (do
    let borrow := AbilityBody.withTarget (.object (.inZone (.graveyard .two))) fun card =>
      [.offerCastCardCopy .controller card .withoutManaCost]
    let source := {modeSpell group with abilities := [.text (.spell borrow)]}
    let s : State Text := {cards := [
      {printed := source,owner := .one,place := .hand},
      {printed := modeSpell priced,owner := .two,place := .graveyard}]}
    let offered ← cast s [] [.object (r 1)] >>= finish
    guard ((play? book offered (.castCardCopy .one (some []) (modes := [[0]]))).isNone)
    guard ((play? book offered (.castCardCopy .one (some [.player .two]))).isNone)
    let castCopy ← play? book offered (.castCardCopy .one (some [.player .two]) (modes := [[1]]))
    let .spell copy ← castCopy.stack.head? | none
    let done ← finish castCopy
    return (copy.card.chosenModes,done.life .one,done.life .two)) = some ([[1]],17,19) := by decide +kernel

theorem all_targets_gone : (do
    let objectMode : SpellMode := {body := AbilityBody.withTarget creatureSlot fun c =>
      [.putCountersBy (.target c) .plusOne (.constant 1)]}
    let s := start {group with second := objectMode}
    let s := {s with cards := s.cards ++ [{printed := grizzlyBears, owner := .two, place := .battlefield .two}]}
    let t ← cast s [[0,1]] [.object (r 1)]
    let u ← finish (t.moveToTop (r 1) .graveyard)
    return u.life .one) = some 20 := by decide +kernel

end Qedh.Tests.Modes
