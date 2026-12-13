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
