import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Battles
open Cards Oracle.Builtin

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def field (f : Face Text) (p : Player) : Card Text :=
  {printed := f, owner := p, place := .battlefield p, controlledSinceTurnBegan := some p}
private def siege (p : Player) (n : Nat) : Card Text :=
  {field cardInvasionOfBelenon p with protector := some p.opponent, counters := List.replicate n .defense}
private def pos (cards : List (Card Text)) : State Text :=
  {cards, step := .attackers, window := .turnAction}
private def passes : List Move := [.act .one .pass,.act .two .pass]

/-- CR 310.9a/b and 310.12a. A typeless battle and a Siege use different
protectors. The defending player for a dual-typed permanent is its protector. -/
theorem duel_protectors (p : Player) :
    cardInvasionOfBelenon.duelProtector? p = some p.opponent ∧
    ({cardInvasionOfBelenon with subtypes := []} : Face Text).duelProtector? p = some p := by cases p <;> decide

theorem legal_defenders :
    let hybrid := {cardInvasionOfBelenon with types := [.battle,.planeswalker,.creature]}
    let s := pos [field grizzlyBears .one, siege .one 5,
      {siege .two 5 with printed := hybrid}, field grizzlyBears .two]
    s.attackDestinations = [.player .two, .object (r 1)] ∧
    isLegal Cards.Library.book s .one (.attackDefenders [⟨r 0,.object (r 1)⟩]) = true ∧
    isLegal Cards.Library.book s .one (.attackDefenders [⟨r 0,.object (r 2)⟩]) = false ∧
    canBlock {s with attackers := [r 0]} s.board ⟨r 2,r 0⟩ = false := by decide

private def combat : State Text :=
  {pos [field grizzlyBears .one,siege .one 5,field grizzlyBears .two] with
   step := .blockers, window := .priority .one, attackers := [r 0], attackedPermanents := [⟨r 0,r 1,false⟩]}

theorem change_control_during_combat : (do
    let stolen := combat.observeTransition {combat with effects := [
      {layer := .control, timestamp := 1, selector := .ref (r 1), change := .setController .two}]}
    guard (stolen.attackingCreatures == [r 0] && (defendingTarget stolen stolen.board (r 0)).isNone)
    guard (canBlock stolen stolen.board ⟨r 2,r 0⟩)
    guard (pending stolen Cards.Library.book == [.designateProtector (r 1) .one])
    let fixed ← play? Cards.Library.book stolen (.stateBased [])
    let o ← fixed.board.lookup (r 1)
    return (o.values.controller,o.card.protector,(defendingTarget fixed fixed.board (r 0)).isNone,
      (pending fixed Cards.Library.book).isEmpty)) = some (some .two,some .one,true,true) := by decide

theorem protector_repair_and_copy :
    let s := {combat with cards := [field grizzlyBears .one,{siege .one 5 with protector := none},field grizzlyBears .two]}
    let unattended := {s with attackers := []}
    let copied := {unattended with effects := [
      {layer := .copy,timestamp := 5,selector := .ref (r 1),change := .copyFace grizzlyBears}]}
    let original := {combat with effects := copied.effects}
    (pending s Cards.Library.book).isEmpty = true ∧ pending unattended Cards.Library.book = [.designateProtector (r 1) .two] ∧
    pending copied Cards.Library.book = [] ∧ ((original.board.lookup (r 1)).bind (·.card.protector)) = some .two := by decide

/-- CR 506.4e. A defender that was both types can retain either role, but
remaining just a planeswalker requires being controlled by the protector. -/
theorem dual_defender_retention :
    let test := fun owner protector types =>
      let f := {cardInvasionOfBelenon with types := [.battle,.planeswalker]}
      let dual := {siege owner 5 with printed := f, protector := some protector}
      let old := {combat with cards := [field grizzlyBears .one,dual]}
      let new := old.observeTransition {old with cards := [field grizzlyBears .one,{dual with printed := {f with types}}]}
      defendingTarget new new.board (r 0)
    test .one .two [.planeswalker] = none ∧ test .two .two [.planeswalker] = some (.object (r 1)) ∧
    test .one .two [.battle] = some (.object (r 1)) ∧ test .one .two [] = none := by decide

theorem battle_type_line :
    SubtypeFamily.battle.names = ["Siege"] ∧
    TypeLine.parse? "Battle — Siege" = some ⟨[],[.battle],[.classified .battle "Siege"]⟩ := by decide

theorem battle_cast_timing : (do
    let f := {cardInvasionOfBelenon with cost := some {}, abilities := []}
    let s : State Text := {cards := [{printed := f, owner := .one, place := .hand}]}
    let cast := Move.act .one (.cast (r 0) [])
    guard ((play? Cards.Library.book {s with step := .upkeep} cast).isNone &&
      (play? Cards.Library.book {s with active := .two} cast).isNone &&
      (play? Cards.Library.book {s with window := .priority .two} cast).isNone)
    let t ← play? Cards.Library.book s cast
    guard (t.stack.map StackObject.id == [.spell (r 0 1)])
    let resolved ← replay Cards.Library.book t passes
    let battle ← resolved.board.lookup (r 0 2)
    return (battle.zone,battle.values.controller,battle.card.protector)) =
      some (.battlefield,some .one,some .two) := by decide

theorem protecting_blocker :
    canBlock combat combat.board ⟨r 2,r 0⟩ = true ∧
    canBlock combat combat.board ⟨r 0,r 0⟩ = false := by decide

theorem battle_attachment : (do
    let equipment := {cardInvasionOfBelenon with
      types := [.battle,.artifact]
      subtypes := cardInvasionOfBelenon.subtypes ++ [.classified .artifact "Equipment"]}
    let attached := {siege .one 5 with printed := equipment, attachment := some ⟨.object (r 1),false⟩}
    let s : State Text := {cards := [attached,field grizzlyBears .two]}
    let o ← s.board.lookup (r 0)
    guard (!o.canAttachArtifact s.board (.object (r 1)) && !o.canAttachArtifact s.board (.player .one))
    guard (pending s Cards.Library.book == [.unattach (r 0)])
    let fixed ← play? Cards.Library.book s (.stateBased [])
    return (fixed.cards[0]?.bind (·.attachment)).isNone) = some true := by decide

private def defeat : Option (State Text) := do
  let s : State Text := {cards := [siege .one 1]}
  let damaged := dealDamage Cards.Library.book s [⟨r 0,s.board.lookup (r 0),.object (r 0),3,false⟩]
  guard ((pending damaged Cards.Library.book).isEmpty)
  let [a] := damaged.waiting | none
  play? Cards.Library.book damaged (.stackTriggers .one [.plain a.id []])

theorem protector_operand : (do
    let s ← defeat
    let [origin] := s.stack | none
    let bindings : TargetBindings [] := ⟨[],rfl⟩
    let read := fun (st : State Text) => SinglePlayer.resolve st origin bindings (.protectorOf .source)
    let gone := s.moveToTop (r 0) .graveyard
    return (read s,read gone)) = some (some .two,some .two) := by decide

theorem countering_defeat : (do
    let stacked ← defeat
    let [a] := stacked.stack | none
    guard ((pending stacked Cards.Library.book).isEmpty)
    let stopped := counterStackObject Cards.Library.book stacked a.id
    guard (pending stopped Cards.Library.book == [.die (r 0) .zeroDefense])
    let t ← play? Cards.Library.book stopped (.stateBased [])
    return t.cards[0]?.map (·.place)) = some (some .graveyard) := by decide

theorem defeat_cast_and_decline : (do
    let stacked ← defeat
    let offer ← replay Cards.Library.book stacked passes
    guard (Play.decision offer Cards.Library.book == .castFromExile .one (r 0 1) .transformed .withoutManaCost)
    guard ((play? Cards.Library.book offer (.castFromExile .two (some []))).isNone)
    let declined ← play? Cards.Library.book offer (.castFromExile .one none)
    guard ((declined.board.lookup (r 0 1)).any fun o => o.zone == .exile && o.values.face.name == cardInvasionOfBelenon.name)
    let cast ← play? Cards.Library.book offer (.castFromExile .one (some []))
    let spell ← cast.board.lookup (r 0 2)
    guard (spell.zone == .stack && spell.manaValue == 3 && spell.values.face.name == cardBelenonWarAnthem.name)
    let permanent ← replay Cards.Library.book cast passes
    let anthem ← permanent.board.lookup (r 0 3)
    guard (anthem.zone == .battlefield && anthem.card.protector.isNone && anthem.manaValue == 3)
    let copy := createTokenCopies Cards.Library.book permanent [.one] anthem.ref 1
    let token ← copy.board.lookup (r 1)
    let moved := copy.moveToTop anthem.ref .hand
    let hand ← moved.board.lookup (r 0 4)
    return (token.values.face.name,token.manaValue,hand.values.face.name,hand.card.backFaceUp.isNone)) =
      some ("Belenon War Anthem",0,"Invasion of Belenon",true) := by decide +kernel

set_option maxRecDepth 12000 in
/-- CR 601.3e. This instruction casts an enchantment from a battle card in
exile. A prohibition can independently select its origin and its proposed type. -/
theorem restriction_on_announced_back : (do
    let offer ← defeat >>= (replay Cards.Library.book · passes)
    let forbid := fun kind => field {forest with abilities := [.text (.staticRules {prohibitions := [
      .cast (.both (.inZone .spell (.fixed .exile)) (.proposedSpell (.hasType kind)))]})]} .two
    let tryCast := fun kind => play? Cards.Library.book {offer with cards := offer.cards ++ [forbid kind]}
      (.castFromExile .one (some []))
    return ((tryCast .battle).isSome,(tryCast .enchantment).isSome)) = some (true,false) := by decide

set_option maxRecDepth 12000 in
/-- The triggered ability refers to the same permanent. Reentering before
resolution gives the card a new identity. A copy of a Siege on a single-faced
card has the trigger, and is exiled without receiving a transformed-cast offer. -/
theorem defeat_object_identity : (do
    let stacked ← defeat
    let blink := (stacked.moveToTop (r 0) .exile).moveToTop (r 0 1) (.battlefield .one)
    let blink := blink.edit (r 0 2) fun c => {c with counters := [.defense],protector := some .two}
    let finished ← replay Cards.Library.book blink passes
    guard (finished.resolutionPrompt.isNone && (finished.board.lookup (r 0 2)).any (·.zone == .battlefield))
    let ordinary := {siege .one 1 with printed := grizzlyBears}
    let s : State Text := {cards := [ordinary], effects := [
      {layer := .copy,timestamp := 0, selector := .ref (r 0),change := .copyFace cardInvasionOfBelenon}]}
    let hit := dealDamage Cards.Library.book s [⟨r 0,s.board.lookup (r 0),.object (r 0),1,false⟩]
    let [a] := hit.waiting | none
    let t ← replay Cards.Library.book hit (.stackTriggers .one [.plain a.id []] :: passes)
    return t.resolutionPrompt.isNone && (t.board.lookup (r 0 1)).any (·.zone == .exile)) = some true := by decide

-- Older snapshots contain only face and controller in the derived values.
-- A new snapshot may suspend at the choice to cast the other face.
#guard (do
  let old := Lean.Json.mkObj [("face",Lean.toJson cardInvasionOfBelenon),("controller",Lean.toJson Player.one)]
  let values ← (Lean.fromJson? (α := Values Text) old).toOption
  guard (values.manaValueBasis.isNone && values.controller == some .one)
  let stacked ← defeat
  let offer ← replay Cards.Library.book stacked passes
  let loaded ← (Lean.fromJson? (α := State Text) (Lean.toJson offer)).toOption
  let cast ← play? Cards.Library.book loaded (.castFromExile .one (some []))
  let reloaded ← (Lean.fromJson? (α := State Text) (Lean.toJson cast)).toOption
  return loaded == offer && cast == reloaded) == some true

end Qedh.Tests.Battles
