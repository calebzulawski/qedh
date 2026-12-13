import Qedh.Game
import Qedh.Rules.CR700Qualities

namespace Qedh.Tests.ObjectQualities

private def card (name : String) (types : List CardType) (place : Place) (subtypes : List Subtype := []) : Card Unit :=
  {printed := {name, types, subtypes}, owner := .one, place}

private def crew (place : Place) (types : List String) : Card Unit :=
  {card "Creature" [.creature] place (types.map (Subtype.classified .creature)) with printed.stats := some ⟨2, 2⟩}

/-- A two-type creature must fill Rogue here to leave Cleric available.
A noncreature Rogue card and a card in hand cannot fill a party role. -/
theorem party_maximum : (do
    let flexible := crew (.battlefield .one) ["Cleric", "Rogue"]
    let cleric := crew (.battlefield .one) ["Cleric"]
    let warrior := crew (.battlefield .one) ["Warrior"]
    let wizard := crew (.battlefield .one) ["Wizard"]
    let kindred := card "Kindred" [.kindred, .enchantment] (.battlefield .one) [.classified .creature "Rogue"]
    let inHand := crew .hand ["Rogue"]
    let opponent := crew (.battlefield .two) ["Rogue"]
    let spell := card "Count the party" [.instant] (.stack .one)
    let spell := {spell with printed.abilities := [.text (.spell {
      instructions := [.adjustLife .controller .gain (.partySize .controller)]})]}
    let start : State Unit := {cards := [flexible, cleric, warrior, wizard, kindred, inHand, opponent, spell]}
    let missing := start.moveToTop ⟨0,0⟩ .graveyard
    guard (start.board.hasFullParty .one && start.board.partySize .two == 1 &&
      !missing.board.hasFullParty .one && missing.board.partySize .one == 3)
    let after ← replay .empty start [.act .one .pass, .act .two .pass]
    return after.life.one) = some 24 := by decide

private def qualifies (filter : ObjectFilter) (s : State Unit) (ref : Ref) :=
  (s.board.lookup ref).any (filter.matches s.board)

theorem historic_outlaw_and_worthy :
    let legend := {crew (.battlefield .one) ["Rogue"] with
      printed.supertypes := [.legendary], printed.colors := [.red]}
    let villain := {legend with printed.subtypes := [.classified .creature "Villain"]}
    let artifact := card "Artifact" [.artifact] .hand
    let saga := card "Saga" [.enchantment] .graveyard [.classified .enchantment "Saga"]
    let kindred := card "Kindred" [.instant, .kindred] .hand [.classified .creature "Warlock"]
    let s : State Unit := {cards := [legend, villain, artifact, saga, kindred]}
    qualifies .historic s ⟨0,0⟩ && qualifies .historic s ⟨2,0⟩ && qualifies .historic s ⟨3,0⟩ &&
      !qualifies .historic s ⟨4,0⟩ && qualifies .outlaw s ⟨0,0⟩ && qualifies .outlaw s ⟨4,0⟩ &&
      !qualifies (ObjectDescription.permanent.select .outlaw) s ⟨4,0⟩ &&
      qualifies .worthy s ⟨0,0⟩ && !qualifies .worthy s ⟨1,0⟩ := by decide

theorem modified_by_current_attachment_or_counter :
    let subject := crew (.battlefield .one) []
    let equipment := card "Equipment" [.artifact] (.battlefield .two) [.classified .artifact "Equipment"]
    let aura := card "Aura" [.enchantment] (.battlefield .two) [.classified .enchantment "Aura"]
    let host : Ref := ⟨0,0⟩
    let link := some ({target := .object host} : Attachment)
    let position := fun attachments => ({cards := subject :: attachments} : State Unit)
    let hostile := position [{aura with attachment := link}]
    let friendly := position [{aura with attachment := link, place := .battlefield .one}]
    let equipped := position [{equipment with attachment := link}]
    let marked := hostile.edit host fun c => {c with counters := [.stun]}
    !qualifies .modified hostile host && qualifies .modified friendly host && qualifies .modified equipped host &&
      qualifies .modified marked host && !qualifies .modified (equipped.moveToTop ⟨1,0⟩ .graveyard) host := by decide

end Qedh.Tests.ObjectQualities
