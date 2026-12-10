import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.StaticAbilities
open Cards

private def card (face : Face Text) (place : Place) : Card Text :=
  {printed := face, owner := .one, place}

private def elf := Subtype.classified .creature "Elf"

private def definedFace : Face Text where
  name := "Defined creature"
  types := [.creature]
  cost := some {exact := [.colored .red]}
  abilities := [.keyword .devoid, .defines (.subtypes .creature (.exactly [elf])),
    .defineStats (.both (.constant 3))]

/-- The red mana symbol still contributes to the cost. The characteristic
queries used in play and when choosing a card name both see a colorless Elf. -/
theorem defined_characteristics :
    let s : State Text := {cards := [card definedFace .hand]}
    let outside := definedFace.outsideGameCharacteristics .one []
    (s.board.lookup ⟨0,0⟩).any (fun o => o.values.face.colors.isEmpty && o.values.face.subtypes == [elf] &&
        o.powerToughness == some ⟨3,3⟩) ∧
      outside.colors = [] ∧ outside.subtypes = [elf] ∧ outside.stats = some ⟨3,3⟩ ∧
      FaceCriterion.accepts definedFace (.both (.neg (.hasColor .red)) (.hasSubtype elf)) := by decide

theorem granted_and_copied_definitions (d : CharacteristicDefinition) (time : Nat) :
    let printed : Ability Text := .defines d
    let granted := printed.asGranted (some time)
    granted.characteristicDefinition? = none ∧
      granted.definitionAt (.zone .battlefield) = some (d,some time) ∧
      granted.definitionAt .outsideGame = none ∧
      (granted.copyLinks (some time)).characteristicDefinition? = some d := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem defining_keywords :
    (Ability.keyword (α := Text) .changeling).definition? = some (.keyword .changeling,none) ∧
      (CharacteristicDefinition.keyword .changeling).earlyEffect? (α := Text) =
        some (.typeLine,.typeLine [.setSubtypes .creature SubtypeFamily.creature.members]) ∧
      (Ability.keyword (α := Text) .devoid).definition? = some (.keyword .devoid,none) ∧
      (CharacteristicDefinition.keyword .devoid).earlyEffect? (α := Text) = some (.color,.setColors []) :=
  ⟨rfl,rfl,rfl,rfl⟩

private def flyingAt (s : State Text) (slot : Nat) :=
  (s.board.lookup ⟨slot,0⟩).any (·.values.face.keywords.contains .flying)

/-- One Island suffices only if the owner of the graveyard ability controls
it. Changing control or moving the source immediately changes the result. -/
theorem conditional_graveyard_ability :
    let rule : ContinuousRule := {
      sourceScope := .only [.graveyard], selector := .hasType .creature, controllers := .controller,
      condition := some (.existsObject (.both (.inZone .battlefield) (.subtype .island)) (some .controller)),
      change := .keyword .flying}
    let source := card {grizzlyBears with abilities := [.continuous rule]} .graveyard
    let island := card {forest with subtypes := [.island]} (.battlefield .one)
    let s : State Text := {cards := [source, island, card grizzlyBears (.battlefield .one),
      card grizzlyBears (.battlefield .two)]}
    flyingAt s 2 ∧ flyingAt s 3 = false ∧
      flyingAt {s with cards := s.cards.set 1 {island with place := .battlefield .two}} 2 = false ∧
      flyingAt {s.moveToTop ⟨0,0⟩ .hand with resolutionDepartures := s.board} 2 = false := by decide

/-- This two-layer effect applies only to cards in graveyards, where a
card has an owner but no controller. Losing the source restores both values. -/
theorem graveyard_recipients :
    let rule : ContinuousRule := {
      recipientScope := .only [.graveyard], selector := .hasType .creature,
      change := .setColors [.red], additional := [.removeAbilities]}
    let body := {grizzlyBears with abilities := [.keyword .reach]}
    let s : State Text := {cards := [card {forest with abilities := [.continuous rule]} (.battlefield .one),
      card body .graveyard, card body .hand]}
    let qualities := fun (state : State Text) (slot : Nat) =>
      (state.board.lookup ⟨slot,0⟩).map (fun o => (o.values.face.colors, o.values.face.abilities.isEmpty))
    qualities s 1 = some ([.red],true) ∧ qualities s 2 = some ([.green],false) ∧
      qualities (s.moveToTop ⟨0,0⟩ .graveyard) 1 = some ([.green],false) := by decide

theorem play_this_land :
    let allowed := {forest with abilities := [.text (.staticRules {
      playLandsFrom := [{zone := .ofActor .graveyard, onlySelf := true}]})]}
    let forbidden := {forest with abilities := [.text (.staticRules {prohibitions := [.playLand .sameObject]})]}
    let s : State Text := {cards := [card allowed .graveyard, card forest .graveyard,
      card allowed .exile, card forbidden .hand, card forest .hand]}
    (List.range 5).map (fun slot => isLegal book s .one (.playLand ⟨slot,0⟩)) =
      [true,false,false,false,true] ∧
      (play? book s (.act .one (.playLand ⟨0,0⟩))).any (fun next =>
        next.landsPlayed .one == 1 && (next.board.lookup ⟨0,1⟩).any (·.zone == .battlefield)) := by decide

theorem self_permission_preserves_origin :
    let face : Face Text := {
      name := "Spell", types := [.sorcery], cost := some {},
      abilities := [.text (.staticRules {castPermissions := [{condition := .sameObject, timing := .withPriority}]})]}
    let s : State Text := {step := .upkeep, cards := [card face .hand, card face .exile, card face .graveyard,
      card face (.stack .one), {card face .hand with owner := .two}]}
    (List.range 5).map (fun slot => isLegal book s .one (.cast ⟨slot,0⟩ [])) =
      [true,false,false,false,false] := by decide

/-- Two independent abilities allow the graveyard cast on the opponent's turn.
The object on the stack retains its printed keywords and the price of its origin grant. -/
theorem independent_cast_permissions : (do
    let price := CastPrice.alternative {mana := {generic := 1}}
    let origin : CastPermission := {condition := .inZone .spell (.ofActor .graveyard), price}
    let enchantment (rules : StaticRules) : Face Text :=
      {name := "Permission", types := [.enchantment], abilities := [.text (.staticRules rules)]}
    let timing := enchantment {castAsThoughFlash := [
      .both (.controlledByActor .source) (.proposedSpell (.both (.hasColor .green) (.hasType .creature)))]}
    let s : State Text := {active := .two, step := .beginCombat, mana := ⟨[.colorless],[]⟩, cards := [
      card (enchantment {castPermissions := [origin]}) (.battlefield .one),
      card timing (.battlefield .one), card grizzlyBears .graveyard]}
    let spell := Ref.mk 2 0
    let route := CastMethod.granted ⟨0,0⟩ 0 0 price .asProduced
    let prepare := fun state => Play.prepareCast? book state .one spell [] route
    guard ((Play.prepareCast? book s .one spell).isNone && (prepare {s with mana := ⟨[],[]⟩}).isNone)
    guard ((prepare (s.moveToTop ⟨1,0⟩ .exile)).isNone && (prepare (s.moveToTop ⟨0,0⟩ .exile)).isNone)
    let red := {grizzlyBears with colors := [.red], cost := some {exact := [.colored .red]}}
    guard ((prepare {s with cards := s.cards.set 1 (card timing (.battlefield .two))}).isNone &&
      (prepare {s with cards := s.cards.set 2 (card red .graveyard)}).isNone)
    guard ((prepare {s with window := .priority .two}).isNone && (prepare {s with window := .resolving}).isNone)
    let stacked ← play? book s (← prepare s)
    let o ← stacked.board.lookup ⟨2,1⟩
    guard (!o.values.face.keywords.contains .flash && o.card.castingChoice == some (.byAction route) &&
      o.card.manaSpentToCast == [.colorless])
    let done ← replay book stacked [.act .one .pass, .act .two .pass]
    return (done.board.lookup ⟨2,2⟩).map Object.zone) = some (some .battlefield) := by decide

/-- A self-permission can carry its own alternative cost in a separately opened
zone. Two methods each requiring their own alternative price cannot be combined. -/
theorem self_method_uses_open_origin : (do
    let price := CastPrice.alternative {life := 2}
    let face := {grizzlyBears with abilities := [.text (.staticRules {castPermissions := [
      {condition := .sameObject, timing := .withPriority, price}]})]}
    let position := fun originPrice => ({step := .upkeep, cards := [
      card face .graveyard, card {forest with abilities := [.text (.staticRules {castPermissions := [
        {condition := .inZone .spell (.ofActor .graveyard), price := originPrice}]})]} (.battlefield .one)]} : State Text)
    let route := CastMethod.granted ⟨0,0⟩ 0 0 price .asProduced
    let cast := fun s => Play.prepareCast? book s .one ⟨0,0⟩ [] route
    let s := position .printed
    guard ((cast (position .withoutManaCost)).isNone && (cast (s.moveToTop ⟨1,0⟩ .graveyard)).isNone &&
      (Play.prepareCast? book s .one ⟨0,0⟩).isNone)
    let stacked ← play? book s (← cast s)
    return (stacked.life.one, stacked.stack.map StackObject.id)) = some (18,[.spell ⟨0,1⟩]) := by decide

end Qedh.Tests.StaticAbilities
