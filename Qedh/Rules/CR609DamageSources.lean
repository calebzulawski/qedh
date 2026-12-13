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
  | .neg f | .existsOnBoard f | .attachedTo f | .hasAttached f _ => f.references
  | _ => []

private def DamageObjectMatch.references (origin : Ref) : DamageObjectMatch → List Ref
  | .thisObject => [origin]
  | .matching condition _ => condition.references
  | .any => []

private def DamageRecipientMatch.references (origin : Ref) : DamageRecipientMatch → List Ref
  | .permanent which => which.references origin
  | .either a b => a.references origin ++ b.references origin
  | _ => []

private def DamageRule.references (origin : Ref) (rule : DamageRule) : List Ref :=
  let destination := match rule.kind with
    | .redirect (.fixed (.object target)) _ => [target]
    | .redirect .source _ => [origin]
    | _ => []
  rule.pattern.dealer.references origin ++ rule.pattern.recipient.references origin ++ destination

private def DamageRuleKind.isReplacement : DamageRuleKind → Bool
  | .cannotPrevent | .cannotRedirect => false
  | _ => true

private def SpellOrAbilityInfo.references (item : SpellOrAbilityInfo) : List DamageSourceChoice :=
  match item.subject with
  | .spell r | .tapForMana r _ | .triggeredMana _ r _ => [.object r]
  | .activated id source .. | .triggered id source .. | .delayed id source .. => [.ability id, .object source]

def GameEvent.references : GameEvent → List DamageSourceChoice
  | .resolved event => event.references
  | .roomDoorsChanged event => [.object event.room]
  | .changedZones changes => changes.flatMap fun change =>
    if change.destination.isPublic then [.object change.previous, .object change.arrival] else [.object change.previous]
  | .phased _ object _ => [.object object]
  | .faceChanged _ object => [.object object]
  | .dayNightChanged .. => []
  | .becameTarget item target => item.references ++ target.damageSource?.toList
  | .spellCountered fact => .object fact.spell :: fact.cause.toList.flatMap SpellOrAbilityInfo.references
  | .cardsMilled _ cards | .cardsLeftGraveyards cards | .cardsDiscarded _ cards _ => cards.map fun c => .object c.card
  | .blocking fact =>
    let defender := match fact with | .attacksUnblocked _ t => t.bind Target.damageSource? | _ => none
    .object fact.subject :: fact.opponent?.toList.map .object ++ defender.toList
  | .attackersDeclared _ declared => declared.flatMap fun a => .object a.attacker :: a.defender.damageSource?.toList
  | .attachmentChanged _ r host => .object r :: (host.ref?.toList.map .object)
  | .crews creature vehicle => [.object creature,.object vehicle]
  | .tappedForSpellCost r cause => [.object r, .object cause.spell]
  | .becameCrewed vehicle crew => .object vehicle :: crew.map .object
  | .chaosEnsued planes _ => planes.map .object
  | .countersChanged e => match e.holder with | .object r => [.object r] | .player _ => []
  | .loreAdvanced advance => [.object advance.saga]
  | .stickerPlaced _ r .. | .leftBattlefield r .. | .sacrificed _ r .. | .revealed _ r | .cardDrawn _ r _ | .enteredBattlefield r | .died r | .tapped r | .untapped r | .spellCast _ r _ | .spellCopied _ r | .tokenCreated _ r
  | .tappedForMana _ r _ | .castingManaSpent _ r .. | .gainedLife _ _ r | .lostLife _ _ (.effect r) => [.object r]
  | .lostLife _ _ (.damage sources) => sources.map (fun (r,_) => .object r)
  | .damageDealt hits | .excessDamageDealt _ _ hits =>
    hits.flatMap fun h => .object h.source :: h.target.damageSource?.toList
  | .damagePrevented receipt =>
    .object receipt.provider :: receipt.prevented.flatMap (fun h => .object h.source :: h.target.damageSource?.toList)
  | .libraryShuffled e => match e.cause with | .spell r => [.object r] | .ability i => [.ability i]
  | .scried .. | .searched .. | .stepBegan .. | .lostLife _ _ .payment | .reflexiveActionOmitted => []
  | .surveilled _ _ refs => refs.map DamageSourceChoice.object
  | .explored event => .object event.object :: (event.revealed.card?.toList.map DamageSourceChoice.object)
  | .connived event => [.object event.object]
  | .evolved r => [.object r]
  | .amassed event => event.army.toList.map DamageSourceChoice.object
  | .proliferated event => event.holders.filterMap fun
    | .object r => some (.object r)
    | .player _ => none
  | .resolvingCost .. => []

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
    if effect.rule.kind.isReplacement then
      effect.chosen.toList ++ (effect.permanent.toList ++ effect.rule.references effect.origin).map DamageSourceChoice.object ++
        (effect.recipient.bind Target.damageSource?).toList
    else []
  let staticRefs := board.flatMap fun o => o.values.face.abilities.flatMap fun a =>
    match o.activeText? book a with
    | some (.staticRules rules) =>
      let replacements := (rules.damageRules.filter (·.kind.isReplacement)).flatMap (DamageRule.references o.ref)
      replacements ++ rules.damageMultipliers.flatMap (·.sourceFilter.references)
    | _ => []
  return (visible ++ referenced ++ shields ++ staticRefs.map DamageSourceChoice.object).eraseDups

end Qedh
