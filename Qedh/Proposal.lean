import Qedh.Rules.CR115Targets
import Qedh.Rules.CR601Announcement
import Qedh.Rules.CR701Detain
import Qedh.Rules.CR702SplitSecond

namespace Qedh

inductive SpecialAction
  | playLand (card : Ref) (names : List String := []) (forms : List Nat := []) (startingLore : Option Nat := none)
      (colors : List Color := [])
  | fromAbility (source : Ref) (index : Nat) (prospectiveX : Nat := 0) (price : ManaCostChoice := {})
  | unlockDoor (room : Ref) (door : Door) (price : ManaCostChoice := {})
  deriving DecidableEq, Repr

inductive Action
  | pass | special (action : SpecialAction)
  | cast (spell : Ref) (targets : List Target) (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {})
      (modes : ModeChoices := []) (face : CastFace := .front)
  | tapForMana (source : Ref) (mana : Mana)
  | activate (source : Ref) (index : Nat) (targets : List Target) (choices : AnnouncementChoices := {}) (mode : Nat := 0) (modes : Option (List Nat) := none)
  | attack (creatures : List Ref) (costs : List CombatCostChoice := []) (order : List CombatPaymentPart := [])
  | attackDefenders (attacks : List Attack) (costs : List CombatCostChoice := []) (order : List CombatPaymentPart := [])
  | block (assignments : List Block) (costs : List CombatCostChoice := []) (order : List CombatPaymentPart := [])
  | damage (assignment : List Hit) | discard (cards : List Ref)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Action.playLand (card : Ref) (names : List String := []) (forms : List Nat := [])
    (startingLore : Option Nat := none) (colors : List Color := []) : Action :=
  .special (.playLand card names forms startingLore colors)

def ZoneExpr.eval (p : Player) : ZoneExpr → Zone
  | .fixed z => z
  | .ofActor z => z.ofPlayer p
  | .actorsHand => .hand p
  | .actorsLibrary => .library p

def CastCondition.test (v : Situation α) (source spell : Object α) (proposed : ProposedSpell α) (link : Option AbilityLink := none) : CastCondition → Bool
  | .proposedSpell f => f.matches proposed.board proposed.spell
  | .atTiming timing => timing.allows v
  | .sameObject => source.ref == spell.ref
  | .namedBySource => (source.card.namesFor link).any proposed.spell.values.face.hasName
  | .inZone subject z =>
    (match subject with | .source => source | .spell => spell).zone == z.eval v.actor
  | .controlledByActor subject =>
    (match subject with | .source => source | .spell => spell).values.controller == some v.actor
  | .duringFirstOwnTurns n => v.actor == v.game.active && v.game.currentTurnRecord.taken v.actor ≤ n
  | .afterUpkeep whoseTurn => whoseTurn.includes v.actor v.game.active && v.game.turnPhases.completedUpkeeps v.game.step > 0
  | .afterBlockDeclaration => CombatTiming.afterBlockers.holds v.game v.actor
  | .combatTime when => when.holds v.game v.actor
  | .usingAlternative kind => proposed.spell.card.stackAlternative?.any (·.kind == kind)
  | .searchingOwnLibrary => v.game.window == .searching v.actor v.actor
  | .both l r => l.test v source spell proposed link && r.test v source spell proposed link
  | .neg c => !c.test v source spell proposed link

def CastCondition.eval (v : Situation α) (source spell : Object α) (condition : CastCondition)
    (proposed : ProposedSpell α := ⟨v.board, spell⟩) (link : Option AbilityLink := none) : Bool :=
  condition.test v source spell proposed link

abbrev NormalCastTiming (v : Situation α) (o : Object α) : Prop :=
  HasPriority v ∧
    (.instant ∈ o.values.face.types ∨ .flash ∈ o.values.face.keywords ∨ MainTiming v)

/-- A restricted search permits a search-time cast only from the examined
portion. A bare searching window represents an unrestricted library search. -/
def State.searchIncludes (s : State α) (r : Ref) : Bool :=
  match s.resolutionPrompt.map ResolutionPrompt.question with
  | some (.findCards search _) => search.portion.all (·.contains r)
  | some (.findCardGroups search) => search.portion.all (·.contains r)
  | _ => true

def CastTiming.allows (v : Situation α) (spell : Object α) : CastTiming → Bool
  | .normal => decide (NormalCastTiming v spell)
  | .withPriority => ActionTiming.asInstant.allows v
  | .duringOwnSearch => v.game.window == .searching v.actor v.actor && v.game.searchIncludes spell.ref

def CastPermission.availableFrom (grant : CastPermission) (scope : PlayRuleScope)
    (actor : Player) (spell : Object α) (otherOrigin : Unit → Bool := fun _ => false) : Bool :=
  scope.admits grant.condition.requiresThisCard &&
    (!grant.condition.requiresThisCard || spell.zone == .hand actor || grant.condition.specifiesOrigin || otherOrigin ())

/-- CR 609.4a. Independent flash timing can satisfy the usual timing of a
casting permission. A window specified by the permission still has to be open. -/
def CastTiming.allowsWith (timing : CastTiming) (v : Situation α) (spell : Object α)
    (flashTiming : Unit → Bool) : Bool :=
  timing.allows v spell || (timing == .normal && flashTiming ())

def StaticRules.grantsCast (text : StaticRules) (v : Situation α) (source spell : Object α)
    (proposed : ProposedSpell α := ⟨v.board, spell⟩) (link : Option AbilityLink := none)
    (scope := PlayRuleScope.ordinary) (flashTiming otherOrigin : Unit → Bool := fun _ => false) : Bool :=
  text.castPermissions.any fun grant => grant.availableFrom scope v.actor spell otherOrigin &&
    grant.price == .printed && grant.condition.test v source spell proposed link &&
    grant.timing.allowsWith v (spell.forCastTiming proposed.spell) flashTiming

def Situation.hasScopedAbilityRule [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (test : Object α → StaticRules → Option AbilityLink → Bool) : Bool :=
  v.board.any fun src => src.values.face.abilities.any fun a => match src.activeText? book a with
    | some (.staticRules rules) => test src rules a.link?
    | _ => false

def Situation.hasAbilityRule [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (test : Object α → StaticRules → Bool) : Bool :=
  v.hasScopedAbilityRule book fun src rules _ => test src rules

/-- CR 602.5, 701.35a, 702.61a. Check restrictions before beginning the
announcement. Explicit prohibitions can also apply to mana activations. -/
def Situation.forbidsActivation [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (object : Object α) (isMana : Bool) : Bool :=
  object.card.isDetained || (!isMana && v.board.hasSplitSecond) ||
    v.hasAbilityRule book fun source rules => rules.prohibitions.any fun
      | .activate objects players includingMana => (includingMana || !isMana) &&
          players.includes source.controllerOrOwner v.actor && objects.matches v.board object
      | _ => false

def Situation.hasPlayRule [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (test : Object α → StaticRules → PlayRuleScope → Option AbilityLink → Bool) : Bool :=
  v.board.any fun source => source.values.face.abilities.any fun ability =>
    (source.playRules? book ability).any fun (rules,scope) => test source rules scope ability.link?

def Situation.forbidsCast [DecidableEq α] (v : Situation α) (book : Rulebook α) (original : Object α)
    (proposed : ProposedSpell α) : Bool :=
  let prohibits := fun source (rules : StaticRules) (scope : PlayRuleScope) link => rules.prohibitions.any fun
    | .cast condition => scope.admits condition.requiresThisCard && condition.eval v source original proposed link
    | _ => false
  v.board.hasSplitSecond || original.forbidsAftermath proposed.spell.values.face ||
    (original.card.preparedFrom.isSome && !original.canCastPreparedCopy v.board v.actor) ||
    v.hasPlayRule book prohibits || {v with board := proposed.board}.hasPlayRule book fun source rules scope link =>
    let identified := if source.ref == proposed.spell.ref then {source with ref := original.ref} else source
    prohibits identified rules scope link

def vetoed [DecidableEq α] (v : Situation α) (book : Rulebook α) : Action → Bool
  | .cast r targets method choices modes face =>
    (v.board.lookup r).any fun original =>
      ((v.announceCast? book original targets (.byAction method) choices modes face).bind
        (·.proposedSpell? r)).any (v.forbidsCast book original)
  | .tapForMana r _ => (v.board.lookup r).any fun object => v.forbidsActivation book object true
  | _ => false

/-- Lift a predicate to a possibly missing object, or a possibly absent cost. -/
def Present (x : Option β) (P : β → Prop) : Prop :=
  match x with | none => False | some y => P y

instance (x : Option β) (P : β → Prop) [DecidablePred P] : Decidable (Present x P) := by
  cases x <;> unfold Present <;> infer_instance

end Qedh
