import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Kindred
open Cards

private def kindred (other : List CardType) : Face Text :=
  {name := "Kindred card", types := .kindred :: other, subtypes := [.named "Merfolk"], cost := some {}}
private def card (f : Face Text) : Card Text := {printed := f, owner := .one, place := .hand}

/-- The restriction applies to the definition and registration, including a Limited
sideboard. Effects on a permanent can leave it with kindred as its only type. -/
theorem companion_type :
    TypeLine.parse? "Kindred — Merfolk" = none ∧ TypeLine.parse? "Kindred Kindred" = none ∧
    (kindred []).mainDeckEligible = false ∧ (kindred [.enchantment]).mainDeckEligible = true ∧
    ¬ (RegisteredDeck.mk (List.replicate 40 forest) [kindred []]).Valid (.limited (List.replicate 40 forest ++ [kindred []])) ∧
    let line := (kindred [.enchantment]).typeLine
    ((TypeLineChange.removeTypes [.enchantment]).apply line).types = [.kindred] := by decide

/-- CR 308.1. The same creature subtype on a kindred instant, enchantment or land
supplies no timing or stack behavior of its own. -/
theorem play_follows_companion : (do
    let instant := {kindred [.instant] with abilities := [.text (.spell {instructions := [.changeLife .controller 2]})]}
    let s : State Text := {cards := [card instant, card (kindred [.enchantment]), card (kindred [.land])]}
    let cast := fun i => Action.cast ⟨i,0⟩ []
    let endStep := {s with step := .endStep}
    guard (isLegal book endStep .one (cast 0) && !isLegal book endStep .one (cast 1) && !isLegal book s .one (cast 2))
    let land ← play? book s (.act .one (.playLand ⟨2,0⟩))
    guard (land.stack.isEmpty && land.landsPlayed.one == 1)
    let result ← replay book land [.act .one (cast 1),.act .one (cast 0),.act .one .pass,.act .two .pass,.act .one .pass,.act .two .pass]
    return (result.life.one, result.cards.map Card.place)) = some (22,[.graveyard,.battlefield .one,.battlefield .one]) := by decide +kernel

theorem creature_vocabulary (word : String) :
    ((kindred [.enchantment]).typeLine.families.contains .creature = true) ∧
    (TypeLine.mk [] [.kindred] []).subtype? word = (TypeLine.mk [] [.creature] []).subtype? word := ⟨by decide,rfl⟩

theorem printed_tribal :
    let line := TypeLine.mk [] [.kindred,.enchantment] [.named "Merfolk",.named "Wizard"]
    let print : CardPrinting Text := {
      oracle := (kindred [.enchantment]).withTypeLine line
      fields := [⟨.typeLine,"Tribal Enchantment — Merfolk Wizard",.belowIllustration⟩]}
    print.printedTypeLines.map TypeLine.parsePrinted? = [some line] ∧
    TypeLine.parse? "Kindred Enchantment — Merfolk Wizard" = some line ∧
    TypeLine.parse? "Tribal Enchantment — Merfolk Wizard" = none ∧
    (print.card .two .hand).printed.typeLine = line := by decide

end Qedh.Tests.Kindred
