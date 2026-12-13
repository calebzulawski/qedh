import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.TypeLine
open Cards

private def r (n : Nat) (gen := 0) : Ref := ⟨n,gen⟩
private def card (f : Face Text) (place := Place.battlefield .one) (owner := Player.one) : Card Text :=
  {printed := f, owner, place}
private def t (name : String) := Subtype.classified .creature name

theorem all_card_types (c : CardType) : c ∈ CardType.all ∧ CardType.all.Nodup ∧ CardType.all.length = 15 := by
  cases c <;> decide

theorem all_supertypes (s : Supertype) : s ∈ Supertype.all ∧ Supertype.all.Nodup ∧ Supertype.all.length = 5 := by
  cases s <;> decide

set_option maxRecDepth 2000 in
theorem edition_families :
    SubtypeFamily.all.map (·.names.length) = [24,13,17,87,5,367,82,1,1] ∧
    CardType.creature.subtypeFamily? = CardType.kindred.subtypeFamily? ∧
    CardType.instant.subtypeFamily? = CardType.sorcery.subtypeFamily? ∧
    [CardType.phenomenon,.scheme,.vanguard,.conspiracy].all (·.subtypeFamily?.isNone) := by decide

set_option maxHeartbeats 1500000 in
/-- Printed examples from CR 205.3b/c and the distinct meanings of Spacecraft. -/
theorem printed_lines :
    TypeLine.parse? "Basic Land — Mountain" = some ⟨[.basic],[.land],[.mountain]⟩ ∧
    TypeLine.parse? "Creature — Goblin Wizard" = some ⟨[],[.creature],[t "Goblin",t "Wizard"]⟩ ∧
    TypeLine.parse? "Artifact — Equipment" = some ⟨[],[.artifact],[.classified .artifact "Equipment"]⟩ ∧
    TypeLine.parse? "Land Creature — Forest Dryad" = some ⟨[],[.land,.creature],[.forest,t "Dryad"]⟩ ∧
    TypeLine.parse? "Legendary Creature — Time Lord Doctor" =
      some ⟨[.legendary],[.creature],[t "Time Lord",t "Doctor"]⟩ ∧
    TypeLine.parse? "Plane — New Phyrexia" = some ⟨[],[.plane],[.classified .plane "New Phyrexia"]⟩ ∧
    TypeLine.parse? "Plane — New Earth Phyrexia" = none ∧ TypeLine.parse? "Creature — Swamp" = none ∧
    TypeLine.parse? "Artifact — Spacecraft" ≠ TypeLine.parse? "Plane — Spacecraft" ∧
    TypeLine.parse? "Scheme — Case" = none ∧ TypeLine.parse? "Land Basic" = none := by decide

theorem printed_type_line :
    let p : CardPrinting Text := ⟨grizzlyBears,
      [⟨.typeLine,"Summon Bears",.belowIllustration⟩,⟨.illustration,"",.upperHalf⟩],none,none,{}⟩
    p.printedTypeLines = ["Summon Bears"] ∧ (p.card .one .hand).printed.typeLine =
      ⟨[],[.creature],[t "Bear"]⟩ := by decide

theorem changing_families :
    let grove : TypeLine := ⟨[.legendary],[.artifact,.land,.creature],[.forest,t "Dryad"]⟩
    let line := (TypeLineChange.setTypes [.kindred]).apply grove
    let fixed := (TypeLineChange.setSubtypes .creature [t "Frog"]).apply grove
    line = ⟨[.legendary],[.kindred],[t "Dryad"]⟩ ∧
    fixed = {grove with subtypes := [.forest,t "Frog"]} ∧
    ((TypeLineChange.addSubtypes [.island,t "Goblin",.classified .creature "Truck"]).apply line).subtypes =
      [t "Dryad",t "Goblin"] ∧
    ((TypeLineChange.setTypes [.artifact]).apply ⟨[],[.sorcery],[.classified .spell "Arcane"]⟩) =
      ⟨[],[.artifact,.sorcery],[.classified .spell "Arcane"]⟩ ∧
    ((TypeLineChange.removeTypes [.creature]).apply grove).subtypes = [.forest] := by decide

theorem whole_family_subtypes :
    let grove : Face Text := {forest with
      types := [.land,.creature], subtypes := [.forest,t "Dryad"], abilities := [.keyword .reach]}
    let allLands := TypeLineChange.setAllSubtypes .land
    let after := grove.changeTypeLine allLands
    after = grove.changeTypeLine (.setSubtypes .land SubtypeFamily.land.members) ∧
      after.subtypes = t "Dryad" :: SubtypeFamily.land.members ∧ after.abilities = [] ∧
      grizzlyBears.changeTypeLine allLands = grizzlyBears ∧
      grizzlyBears.typeLine.subtypeOperands [allLands] = [] := by decide

theorem artifact_creature_wording :
    let old : TypeLine := ⟨[.snow],[.land,.creature],[.forest,t "Dryad"]⟩
    let apply := fun ops => List.foldl (fun l c => TypeLineChange.apply c l) old ops
    apply (TypeLineChange.artifactCreature []) =
      ⟨[.snow],[.land,.creature,.artifact],[.forest,t "Dryad"]⟩ ∧
    apply (TypeLineChange.artifactCreature [t "Golem"]) =
      ⟨[.snow],[.land,.creature,.artifact],[.forest,t "Golem"]⟩ ∧
    ((TypeLineChange.removeSupertypes [.snow]).apply
      ((TypeLineChange.addSupertypes [.legendary]).apply old)) =
      {old with supertypes := [.legendary]} := by decide

theorem persistent_marks :
    let marked := {card grizzlyBears with counters := [.plusOne],damage := 1}
    let e : Effect Text := {
      layer := .typeLine,timestamp := 1,selector := .ref (r 0),
      change := .setTypes [.artifact], duration := .untilEndOfTurn}
    let s : State Text := {cards := [marked],effects := [e]}
    (s.board.lookup (r 0)).any (fun o => o.card == marked && o.values.face.types == [.artifact] &&
      o.values.face.subtypes.isEmpty) ∧ ((finishCleanup s).board.lookup (r 0)).any
      (fun o => o.values.face.subtypes == [t "Bear"] && o.card.counters == [.plusOne]) := by decide

theorem noncard_types :
    let f := {grizzlyBears with types := [.creature,.artifact]}
    [ObjectKind.token,.cardCopy,.spellCopy].all (fun k =>
      let o := ({card f with kind := k}.baseObject 0)
      (ObjectFilter.hasType .artifact).matches [] o && (ObjectFilter.hasType .creature).matches [] o) := by decide

theorem snow_supertype :
    let named := {forest with name := "Snow-Covered Forest"}
    let snow := {forest with name := "Grove", supertypes := [.snow]}
    !((card named).baseObject 0).isSnowPermanent ∧ ((card snow).baseObject 0).isSnowPermanent ∧
      !((card snow .hand).baseObject 0).isSnowPermanent := by decide

theorem legendary_casting :
    let spell : Face Text := {name := "Witness",types := [.sorcery],supertypes := [.legendary],cost := some {}}
    let legend := {grizzlyBears with supertypes := [.legendary]}
    let s : State Text := {cards := [card spell .hand,card legend (.battlefield .two) .two]}
    let allowed : State Text := {s with cards := s.cards ++ [card legend]}
    !canProposeCast book s .one (r 0) [] ∧ (Play.prepareCast? book s .one (r 0)).isNone ∧
    Legal book allowed .one (.cast (r 0) []) ∧
    (commitCast book s .one (r 0) [] {} (.byInstruction .withoutManaCost)).isNone ∧
    s.board.allowsLegendarySpell .one {spell with types := [.creature]} ∧
    !s.board.allowsLegendarySpell .one {spell with types := [.instant]} ∧
    (({s with cards := s.cards ++ [card {legend with types := [.planeswalker]}]}).board).allowsLegendarySpell .one spell := by decide

theorem world_tenure :
    worldRuleVictims [(r 0,1),(r 1,3),(r 2,2)] = [r 0,r 2] ∧
    worldRuleVictims [(r 0,1),(r 1,3),(r 2,3)] = [r 0,r 1,r 2] ∧
    worldRuleVictims [(r 0,1)] = [] := by decide

private def simultaneous_world_entry : Bool := (do
    let f : Face Text := {name := "World", types := [.enchantment], supertypes := [.world]}
    let s : State Text := {cards := [card f,card f .hand .two]}
    let entered ← enterBattlefield? book s (r 1) .two
    guard (pending entered == [.die (r 0) .worldRule])
    let settled ← play? book entered (.stateBased [])
    guard ((settled.board.inZone .battlefield).map Object.ref == [r 1 1])
    let both := createTokenFaces book settled [.one] f 2
    let deaths := [r 1 1,r 2,r 3]
    guard (pending both == deaths.map (fun ref => .die ref .worldRule))
    let ended ← play? book both (.stateBased [3,2])
    return (ended.board.inZone .battlefield).isEmpty) == some true

#guard simultaneous_world_entry

theorem world_regained :
    let f : Face Text := {name := "World",types := [.enchantment],supertypes := [.world]}
    let hide : Effect Text := {
      layer := .typeLine,timestamp := 8,selector := .ref (r 0),
      change := .typeLine [.removeSupertypes [.world]],duration := .untilEndOfTurn}
    let initial : State Text := {cards := [card f,card f], worldTenures := [(r 0,2),(r 1,5)]}
    let lost := initial.observeWorld {initial with effects := [hide]}
    let regained := finishCleanup lost
    (pending lost).isEmpty ∧ pending regained = [.die (r 1) .worldRule] := by decide

set_option maxHeartbeats 1000000 in
theorem subtype_choice : (do
    let creature := {grizzlyBears with abilities := [.text (.activated {}
      {instructions := [.chooseSubtype .controller .creature .source]})]}
    let s : State Text := {cards := [card creature]}
    let q ← replay book s [.act .one (.activate (r 0) 0 []),.act .one .pass,.act .two .pass]
    let choices := Play.decision q book
    guard (choices == .chooseSubtype .one .creature)
    guard ((play? book q (.chooseSubtype .two "Bear")).isNone && (play? book q (.chooseSubtype .one "Swamp")).isNone &&
      (play? book q (.chooseSubtype .one "Merfolk Wizard")).isNone)
    let next ← play? book q (.chooseSubtype .one "Bear")
    let source ← next.board.lookup (r 0)
    return source.card.chosenSubtypes == [t "Bear"] && (ObjectFilter.subtypeChosenBy (r 0)).matches next.board source
      && (source.card.enter .graveyard).chosenSubtypes.isEmpty) = some true := by decide

/-- New snapshots retain identity and choices. Old named subtypes use their face's family. -/
private def snapshot_type_state : Bool := (do
  let c := {card forest with chosenSubtypes := [.classified .creature "Bear"]}
  let s : State Text := {cards := [c], worldTenures := [(r 0,4)]}
  guard ((← (Lean.fromJson? (α := State Text) (Lean.toJson s)).toOption) == s)
  for kind in [CardType.artifact,.plane] do
    let face := {grizzlyBears with types := [kind],subtypes := [.unclassified "Spacecraft"]}
    guard ((← (Lean.fromJson? (α := Face Text) (Lean.toJson face)).toOption) == face)
    let named := Lean.Json.mkObj [("named",Lean.Json.mkObj [("name",Lean.toJson "Spacecraft")])]
    let legacy := (Lean.toJson face).setObjVal! "subtypes" (.arr #[named])
    let migrated ← (Lean.fromJson? (α := Face Text) legacy).toOption
    guard (migrated.subtypes == [.classified (← kind.subtypeFamily?) "Spacecraft"])
  return true) == some true

#guard snapshot_type_state

end Qedh.Tests.TypeLine
