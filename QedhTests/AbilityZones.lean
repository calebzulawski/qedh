import Qedh.Cards
import Qedh.Play

namespace Qedh.Tests.AbilityZones
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot, generation⟩
private def card (f : Face Text) (p : Player) (place : Place) : Card Text := {printed := f, owner := p, place}
private def instant (body : AbilityBody) : Face Text :=
  {name := "Spell", types := [.instant], cost := some {}, abilities := [.text (.spell body)]}
private def passes (p : Player) : List Move := [.act p .pass, .act p.opponent .pass]

theorem stated_zones (zs : List ZoneKind) (z : ZoneKind) :
    (AbilityScope.only zs).includes (.zone z) = zs.contains z ∧
    (AbilityScope.except zs).includes (.zone z) = !(zs.contains z) ∧
    (AbilityScope.only zs).includes .outsideGame = false ∧ (AbilityScope.only zs).includes .beforeGame = false ∧
    (AbilityScope.except zs).includes .outsideGame = true ∧ (AbilityScope.except zs).includes .beforeGame = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem scoped_text (scope : AbilityScope) (loc : AbilityLocation) (ordinary : Bool) (text : AbilityText) :
    (AbilityText.scoped scope text).atLocation loc ordinary =
      (if scope.includes loc then text.atLocation loc true else none) := rfl

theorem four_ability_kinds (statics : StaticRules) (cost : ActivationCost) (condition : Trigger) (body : AbilityBody)
    (loc : AbilityLocation) :
    [AbilityText.staticRules statics, .activated cost body, .triggered condition body, .spell body].map
        (AbilityText.atLocation loc true) =
      [some (.staticRules statics), some (.activated cost body), some (.triggered condition body), some (.spell body)] := rfl

theorem location_preserves_category (text active : AbilityText) (loc : AbilityLocation) (ordinary : Bool)
    (enabled : text.atLocation loc ordinary = some active) : active.category = text.category := by
  induction text generalizing ordinary with
  | «scoped» scope text ih =>
    simp only [AbilityText.atLocation] at enabled
    split at enabled
    · exact ih _ enabled
    · contradiction
  | _ =>
    cases ordinary <;> simp_all [AbilityText.atLocation]

theorem stack_ability_identity (e : StackedAbility α) :
    (StackObject.ability e).id = .ability e.ability.id ∧
      (StackObject.ability e).sourceRef = e.ability.source ∧
      (StackObject.ability e).controller = e.ability.controller := ⟨rfl, rfl, rfl⟩

theorem spell_text_at_resolution (body : AbilityBody) (other : StaticRules) :
    let face := {instant body with abilities := [.text (.staticRules other), .text (.spell body),
      .text (.activated {} body), .text (.triggered .selfDies body)]}
    face.spellBodies book = [body] := rfl

private def graveOnly (text : AbilityText) : Ability Text := .text (.scoped (.only [.graveyard]) text)
private def gain : AbilityBody := {instructions := [.changeLife .controller 1]}

theorem explicit_activation_zone : (do
    let face := {grizzlyBears with abilities := [graveOnly (.activated {} gain)]}
    let start : State Text := {cards := [card face .two .graveyard], window := .priority .two}
    let action := Action.activate (r 0) 0 []
    guard (!(isLegal book {start with window := .priority .one} .one action))
    guard (!(isLegal book {start with cards := [card face .two (.battlefield .two)]} .two action))
    let next ← play? book start (.act .two action)
    guard (next.stack.map StackObject.controller == [.two] && next.stack.map StackObject.sourceRef == [r 0])
    let result ← replay book next (passes .two)
    return result.life) = some ⟨20,21⟩ := by decide

set_option maxRecDepth 8000 in
/-- CR 113.6m's printed Reassembling Skeleton example. The declared effect
itself determines the zone from which the ability may be activated. -/
theorem cr113_6m_reassembling_skeleton : (do
    let mana := [Mana.colorless, .colored .black]
    let face := Oracle.Builtin.cardReassemblingSkeleton
    let position := fun place => ({cards := [card face .two place], window := .priority .two, mana := ⟨[],mana⟩} : State Text)
    let action := Action.activate (r 0) 0 []
    guard (![Place.hand, .battlefield .two, .exile, .library].any (fun place => isLegal book (position place) .two action))
    let stacked ← play? book (position .graveyard) (.act .two action {spent := mana})
    guard (stacked.mana.two.isEmpty && stacked.stack.map StackObject.id == [.ability 0])
    let result ← replay book stacked (passes .two)
    let skeleton ← result.board.lookup (r 0 1)
    let moved := (stacked.moveToTop (r 0) .exile).moveToTop (r 0 1) .graveyard
    let stale ← replay book moved (passes .two)
    return (skeleton.zone, skeleton.values.controller, skeleton.card.tapped,
      (stale.board.inZone (.graveyard .two)).map Object.ref)) =
    some (.battlefield, some .two, true, [r 0 2]) := by decide +kernel

private def veto : AbilityText := .staticRules {prohibitions := [.cast .sameObject]}

theorem default_and_explicit_cast_scopes :
    let canCast := fun (a : Ability Text) =>
      let face := {grizzlyBears with cost := some {}, abilities := [a]}
      isLegal book {cards := [card face .one .hand]} .one (.cast (r 0) [])
    canCast (.text veto) = false ∧ canCast (.text (.scoped (.only [.hand]) veto)) = false ∧
    canCast (.text (.scoped (.except [.hand]) veto)) = false ∧
    canCast (.text (.scoped (.only [.stack]) veto)) = false ∧
    canCast (.text (.scoped (.except [.hand,.stack]) veto)) = true := by decide

/-- The printed CR 113.2a example prohibits every block by this creature. -/
theorem cr113_2a_cannot_block :
    let block := fun (abilities : List (Ability Text)) =>
      let state : State Text := {
        cards := [card grizzlyBears .one (.battlefield .one),
        card {grizzlyBears with abilities} .two (.battlefield .two)], attackers := [r 0], step := .blockers, window := .turnAction}
      isLegal book state .two (.block [⟨r 1, r 0⟩])
    block [] = true ∧ block [.combatRestriction (.cannotBlock .any)] = false := by decide

private def onCast := Trigger.casts .controller (.inZone .stack)
private def waitingInfo (s : State Text) := s.waiting.map fun a => (a.source, a.index, a.id, a.controller)

theorem independent_triggers_and_owner : (do
    let trigger := graveOnly (.triggered onCast gain)
    let face := {grizzlyBears with abilities := [trigger, trigger, .text (.triggered onCast gain)]}
    let start : State Text := {cards := [card face .two .graveyard, card (instant {}) .two .hand], window := .priority .two}
    let next ← play? book start (.act .two (.cast (r 1) []))
    guard (waitingInfo next == [(r 0,0,0,.two),(r 0,1,1,.two)])
    let stacked ← play? book next (.stackTriggers .two [.plain 1 [],.plain 0 []])
    guard (stacked.stack.map StackObject.id == [.ability 0,.ability 1,.spell (r 1 1)])
    let result ← replay book stacked (passes .two ++ passes .one)
    return result.life) = some ⟨20,22⟩ := by decide

private def stackSlot := TargetSlot.object (.inZone .stack)
private def response (copy : Bool) := instant (AbilityBody.withTarget stackSlot fun target =>
  if copy then [.copySpell target true] else [.counterTargetSpell target])

private def respond (restrictions : List Prohibition) (copy : Bool) : Option (State Text) := do
  let targeted := AbilityBody.withTarget .player fun p => [.changeLife (.target p) 1]
  let face := {instant targeted with abilities := [.text (.spell targeted), .text (.staticRules {prohibitions := restrictions})]}
  let start : State Text := {cards := [card face .one .hand, card (response copy) .two .hand]}
  replay book start ([.act .one (.cast (r 0) [.player .one]), .act .one .pass,
    .act .two (.cast (r 1) [.object (r 0 1)])] ++ passes .two)

theorem stack_protections :
    (respond [.counterSelf] false).any (fun s => s.stack.map StackObject.id == [.spell (r 0 1)]) ∧
    (respond [.copySelf] true).any (fun s => s.resolutionPrompt.isNone && s.stack.map StackObject.id == [.spell (r 0 1)]) ∧
    (respond [.copySelf] false).any (fun s => s.stack.isEmpty) ∧
    (respond [.counterSelf] true).any (fun s => s.resolutionPrompt.isSome) := by decide

/-- CR 113.10a. A granted activated ability retains its entire cost,
body, and activation timing. The grant supplies its own timestamp. -/
theorem granted_activation_preserves_instructions (v : Values α) (cost : ActivationCost)
    (body : AbilityBody) (timing : ActionTiming) (time : Option Nat) :
    ((Modification.grantAbilities [.text (.activated cost body timing)]).apply v time).face.abilities =
      v.face.abilities ++ [.text (.activated cost body timing) time] := rfl

theorem emblem_characteristics (d : EmblemDefinition α) (p : Player) (slot : Nat) :
    let c := d.object p
    c.kind = .emblem ∧ c.printed =
      {name := d.name.getD "", types := [], abilities := d.first :: d.additional} ∧
      c.owner = p ∧ c.baseController = some p ∧ c.place = .command ∧
      (ObjectFilter.isCard.matches [] (c.baseObject slot)) = false ∧
      (ObjectDescription.permanent.select .any).matches [] (c.baseObject slot) = false ∧
      c.printed.abilityZone c.kind = .command := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem nameless_objects :
    let face := {grizzlyBears with name := "", supertypes := [.legendary]}
    let nameless := card face .one (.battlefield .one)
    let named := card {face with name := "Legend"} .one (.battlefield .one)
    let check := fun a b => pending ({cards := [a,b]} : State Text)
    face.rulesName? = none ∧ check nameless nameless = [] ∧ check nameless named = [] ∧
      check named named = [.legend .one "Legend" [r 0,r 1]] := by decide

theorem give_emblem (s : State α) (p : Player) (d : EmblemDefinition α) :
    (s.giveEmblem p d).cards.getLast? = some (d.object p) ∧
      (s.giveEmblem p d).cards.length = s.cards.length + 1 := by
  simp [State.giveEmblem, State.makeRoomAtTop]

theorem command_emblem_cannot_be_destroyed (d : EmblemDefinition α) (p : Player) (slot : Nat) :
    ((d.object p).baseObject slot).canBeDestroyed = false := rfl

private def emblem : EmblemDefinition Text := {
  first := .text (.triggered (.gainsLife .controller) {instructions := [.drawCards .controller 1]})
  additional := [.text (.activated {} gain), .text (.staticRules {lifeRestrictions := [(.opponents,.gain)]})] }

theorem emblem_from_effect : (do
    let library := card forest .two .library
    let maker := instant (AbilityBody.withTarget .player fun target => [.getEmblem (.target target) "draw"])
    let start : State Text := {cards := [card maker .one .hand, library]}
    let b := {book with emblems := [("draw",emblem)]}
    let granted ← replay b start ([.act .one (.cast (r 0) [.player .two])] ++ passes .one)
    let source ← granted.board.lookup (r 2)
    guard (source.card == emblem.object .two && source.values.controller == some .two)
    guard (granted.board.blocksLife b .one .gain && !(granted.board.blocksLife b .two .gain))
    guard (!(isLegal b granted .one (.activate (r 2) 1 [])))
    let triggered ← replay b granted ([.act .one .pass,.act .two (.activate (r 2) 1 [])] ++ passes .two)
    guard (waitingInfo triggered == [(r 2,0,1,.two)])
    let result ← replay b triggered ([.stackTriggers .two [.plain 1 []]] ++ passes .one)
    return (result.life, (result.board.inZone (.hand .two)).map Object.ref,
      (result.board.inZone .command).map Object.ref)) = some (⟨20,21⟩,[r 1 1],[r 2]) := by decide

theorem command_zone_controllers (p : Player) :
    [CardType.scheme, .vanguard, .conspiracy].map (fun t => (card {name := "", types := [t]} p .command).baseController)
      = [some p, some p, some p] := rfl

theorem loyalty_window : (do
    let face := {grizzlyBears with abilities := [.text (.activated {loyalty := some 0} {}), .text (.activated {loyalty := some 1} {})]}
    let start : State Text := {cards := [card face .one (.battlefield .one)]}
    let act := Action.activate (r 0) 0 []
    guard (!(isLegal book {start with step := .upkeep} .one act) && !(isLegal book {start with active := .two} .one act))
    let stacked ← play? book start (.act .one act)
    guard (!(isLegal book stacked .one (.activate (r 0) 1 [])))
    let quiet ← replay book stacked (passes .one)
    guard (!(isLegal book quiet .one (.activate (r 0) 1 [])))
    let later := {quiet with turn := quiet.turn + 1}
    return isLegal book later .one (.activate (r 0) 1 [])) = some true := by decide

end Qedh.Tests.AbilityZones
