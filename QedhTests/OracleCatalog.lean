import Qedh.Oracle.Overrides
import Qedh.Oracle.Reviewed
import Qedh.Cards.Library
import Qedh.Play

namespace Qedh.Tests.OracleCatalog
open Cards Oracle

private abbrev childOfNight := Builtin.cardChildOfNightEntry

private def record (face : FaceEntry) : Entry :=
  {id := "printing", oracleId := some "oracle", name := face.characteristics.name, layout := "normal",
    faces := [face]}

#guard (record childOfNight).playableFace?.any fun face =>
  face.keywords == [.lifelink] && face.subtypes == [.classified .creature "Vampire"]

private def withPendingWard : FaceEntry :=
  {childOfNight with abilities := [
    .translated (.keyword .flying), .pending "Ward" "ward {2}", .translated (.keyword .lifelink)]}

#guard withPendingWard.draft.keywords == [.flying, .lifelink]
#guard withPendingWard.gaps == [.ability "Ward" "ward {2}"]
#guard (record withPendingWard).playableFace?.isNone
#guard ({record childOfNight with layout := "transform"} : Entry).playableFace?.isNone

#guard Library.playableFace? "Child of Night" == some Builtin.cardChildOfNight
#guard (Library.playableFace? "Mox Sapphire").isSome
#guard Library.draftFace? "Black Lotus" == some Builtin.cardBlackLotus
#guard (Library.playableFace? "Black Lotus").isNone
#guard Library.draftFace? "Shrine of Boundless Growth" == some Builtin.cardShrineOfBoundlessGrowth
#guard (Library.playableFace? "Shrine of Boundless Growth").isNone
#guard (Library.draftFace? "Tavern Ruffian").any (·.keywords.contains .daybound)
#guard (Library.draftFace? "Tavern Smasher").any (·.keywords.contains .nightbound)
#guard (Library.draftFace? "Sudden Shock").any (·.keywords.contains .splitSecond)
#guard (Library.playableFace? "Fleshwrither").any fun face =>
  face.abilities.contains (.text (.transfigure {mana := {generic := 1, exact := [.colored .black, .colored .black]}}))
#guard (Library.draftFace? "Grim Harvest").any fun face =>
  face.abilities.contains (.text (.recover (.resources {mana := {generic := 2, exact := [.colored .black]}})))
#guard (Library.draftFace? "Garza's Assassin").any fun face =>
  face.abilities.contains (.text (.recover (.repeated (.resources {life := 1}) (.divide (.lifeTotal .controller) 2 .up))))

private def tavernRuffian : Card Text :=
  {printed := Builtin.cardTavernRuffian, owner := .one, place := .hand}

#guard (Library.book.physicalBack? tavernRuffian).any (·.name == "Tavern Smasher")

theorem catalogued_daybound_enters_transformed :
    let tavernBook : Rulebook Text := {Rulebook.empty with oracleCardFaces := [
      ⟨.transformingDoubleFaced, Builtin.cardTavernRuffian, Builtin.cardTavernSmasher⟩]}
    let s : State Text := {cards := [tavernRuffian], dayNight := some .night}
    Builtin.cardTavernRuffian.keywords.contains .daybound &&
      ((enterBattlefield tavernBook s ⟨0, 0⟩ .one).board.lookup ⟨0, 1⟩).any
        (fun o => o.values.face.name == "Tavern Smasher" && o.values.face.keywords.contains .nightbound &&
          o.manaValue == 4 && o.card.faceChanges == 0) := by decide

#guard reviewedAbilities [.keyword .lifelink] 0 withPendingWard.abilities == withPendingWard.abilities
#guard reviewedAbilities [.keyword .lifelink] 1 withPendingWard.abilities ==
  [.translated (.keyword .lifelink)]

private def thragtuskLeavesByBounce : Option Bool := do
  let ref : Ref := ⟨0, 0⟩
  let start : State Text := {cards := [
    {printed := Builtin.cardThragtusk, owner := .one, place := .battlefield .one},
    {printed := Builtin.cardBoomerang, owner := .one, place := .stack .one [.object ref]}]}
  let passes : List Move := [.act .one .pass, .act .two .pass]
  let returned ← replay book start passes
  let [trigger] := returned.waiting | none
  let stacked ← play? book returned (.stackTriggers .one [.plain trigger.id []])
  let resolved ← replay book stacked passes
  return (resolved.board.lookup ref.next).any (·.zone == .hand .one) &&
    (resolved.board.inZone .battlefield).any fun token =>
      token.values.face.subtypes == [.classified .creature "Beast"] &&
      token.creatureStats == some ⟨3, 3⟩

#guard thragtuskLeavesByBounce == some true

end Qedh.Tests.OracleCatalog
