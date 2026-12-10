import Qedh.Rules.CR405Stack

namespace Qedh

def Target.damageSource? : Target → Option DamageSourceChoice
  | .object r => some (.object r)
  | .ability id => some (.ability id)
  | .player _ => none

private def ObjectFilter.references : ObjectFilter → List Ref
  | .ref r => [r]
  | .refs rs => rs
  | .both a b | .either a b => a.references ++ b.references
  | .neg f | .existsOnBoard f => f.references
  | _ => []

private def DamageObjectMatch.references (origin : Ref) : DamageObjectMatch → List Ref
  | .thisObject => [origin]
  | .matching condition _ => condition.references
  | .any => []

private def DamageRule.references (origin : Ref) (rule : DamageRule) : List Ref :=
  rule.pattern.dealer.references origin ++ match rule.pattern.recipient with
    | .permanent which => which.references origin
    | _ => []

private def SpellOrAbilityInfo.references (item : SpellOrAbilityInfo) : List DamageSourceChoice :=
  match item.subject with
  | .spell r | .tapForMana r _ | .triggeredMana _ r _ => [.object r]
  | .activated id source .. | .triggered id source .. | .delayed id source .. => [.ability id, .object source]

private def GameEvent.references : GameEvent → List DamageSourceChoice
  | .resolved event => event.references
  | .spellCountered fact => .object fact.spell :: fact.cause.toList.flatMap SpellOrAbilityInfo.references
  | .cardsMilled _ cards | .cardsLeftGraveyards cards | .cardsDiscarded _ cards => cards.map fun c => .object c.card
  | .blocking fact =>
    let defender := match fact with | .attacksUnblocked _ t => t.bind Target.damageSource? | _ => none
    .object fact.subject :: fact.opponent?.toList.map .object ++ defender.toList
  | .attackersDeclared _ declared => declared.flatMap fun a => .object a.attacker :: a.defender.damageSource?.toList
  | .attachmentChanged _ r host => .object r :: (host.ref?.toList.map .object)
  | .crews creature vehicle => [.object creature,.object vehicle]
  | .becameCrewed vehicle crew => .object vehicle :: crew.map .object
  | .chaosEnsued planes _ => planes.map .object
  | .countersChanged e => match e.holder with | .object r => [.object r] | .player _ => []
  | .stickerPlaced _ r .. | .leftBattlefield r .. | .sacrificed _ r .. | .revealed _ r | .cardDrawn _ r _ | .enteredBattlefield r | .died r | .untapped r | .spellCast _ r | .tokenCreated _ r
  | .tappedForMana _ r _ | .gainedLife _ _ r | .lostLife _ _ (.effect r) => [.object r]
  | .lostLife _ _ (.damage sources) => sources.map (fun (r,_) => .object r)
  | .damageDealt hits | .excessDamageDealt _ _ hits =>
    hits.flatMap fun h => .object h.source :: h.target.damageSource?.toList
  | .libraryShuffled e => match e.cause with | .spell r => [.object r] | .ability i => [.ability i]
  | .scried .. | .searched .. | .stepBegan .. | .lostLife _ _ .payment => []

/-- CR 120.7, 609.7a. Permanents qualify even with zero power. A reference
on the stack or in a waiting prevention or replacement can outlive its
object. The represented command-zone objects are face up. -/
def State.damageSourceChoices [DecidableEq α] (s : State α) (book : Rulebook α := .empty) : List DamageSourceChoice := Id.run do
  let board := s.board
  let visible := board.filterMap fun o =>
    if o.zone == .battlefield || o.zone == .stack || o.zone == .command then some (.object o.ref) else none
  let referenced := s.stack.flatMap fun entry =>
    let trigger := match entry with
      | .ability a => match a.ability.origin with | .trigger _ event _ => event.references | _ => []
      | _ => []
    .object entry.sourceRef :: entry.targets.filterMap Target.damageSource? ++ trigger
  let shields := s.damageRules.flatMap fun effect =>
    if effect.rule.kind == .prevent then
      effect.chosen.toList ++ (effect.permanent.toList ++ effect.rule.references effect.origin).map DamageSourceChoice.object
    else []
  let staticRefs := board.flatMap fun o => o.values.face.abilities.flatMap fun a =>
    match o.activeText? book a with
    | some (.staticRules rules) =>
      let prevention := (rules.damageRules.filter (·.kind == .prevent)).flatMap (DamageRule.references o.ref)
      prevention ++ rules.damageMultipliers.flatMap (·.sourceFilter.references)
    | _ => []
  return (visible ++ referenced ++ shields ++ staticRefs.map DamageSourceChoice.object).eraseDups

end Qedh
