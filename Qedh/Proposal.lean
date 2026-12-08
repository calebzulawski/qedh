import Qedh.Rules.CR115Targets
import Qedh.Rules.CR601Announcement

namespace Qedh

inductive SpecialAction
  | playLand (card : Ref) (names : List String := []) (forms : List Nat := [])
  | fromAbility (source : Ref) (index : Nat) (prospectiveX : Nat := 0) (price : ManaCostChoice := {})
  deriving DecidableEq, Repr

inductive Action
  | pass | special (action : SpecialAction) | cast (spell : Ref) (targets : List Target) (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {}) (modes : ModeChoices := [])
  | tapForMana (source : Ref) (mana : Mana)
  | activate (source : Ref) (index : Nat) (targets : List Target) (choices : AnnouncementChoices := {}) (mode : Nat := 0) (modes : Option (List Nat) := none)
  | attack (creatures : List Ref) | attackDefenders (attacks : List Attack) | block (assignments : List Block)
  | damage (assignment : List Hit) | discard (cards : List Ref)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Action.playLand (card : Ref) (names : List String := []) (forms : List Nat := []) : Action := .special (.playLand card names forms)

def ZoneExpr.eval (p : Player) : ZoneExpr → Zone
  | .fixed z => z
  | .ofActor z => z.ofPlayer p
  | .actorsHand => .hand p
  | .actorsLibrary => .library p

def CastCondition.test (v : Situation α) (source spell : Object α) (proposed : ProposedSpell α) : CastCondition → Bool
  | .proposedSpell f => f.matches proposed.board proposed.spell
  | .atTiming timing => timing.allows v
  | .sameObject => source.ref == spell.ref
  | .namedBySource => source.card.chosenCardNames.any proposed.spell.values.face.hasName
  | .inZone subject z =>
    (match subject with | .source => source | .spell => spell).zone == z.eval v.actor
  | .controlledByActor subject =>
    (match subject with | .source => source | .spell => spell).values.controller == some v.actor
  | .afterBlockDeclaration => v.game.afterBlockers
  | .searchingOwnLibrary => v.game.window == .searching v.actor v.actor
  | .both l r => l.test v source spell proposed && r.test v source spell proposed
  | .neg c => !c.test v source spell proposed

def CastCondition.eval (v : Situation α) (source spell : Object α) (condition : CastCondition)
    (proposed : ProposedSpell α := ⟨v.board, spell⟩) : Bool :=
  condition.test v source spell proposed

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

def StaticRules.grantsCast (text : StaticRules) (v : Situation α) (source spell : Object α)
    (proposed : ProposedSpell α := ⟨v.board, spell⟩) : Bool :=
  text.castPermissions.any fun grant => grant.price == .printed && grant.condition.test v source spell proposed && grant.timing.allows v spell

def Situation.hasAbilityRule [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (test : Object α → StaticRules → Bool) : Bool :=
  v.board.any fun src => src.values.face.abilities.any fun a => match src.activeText? book a with
    | some (.staticRules rules) => test src rules
    | _ => false

def Situation.forbidsCast [DecidableEq α] (v : Situation α) (book : Rulebook α) (original : Object α)
    (proposed : ProposedSpell α) : Bool :=
  let prohibits := fun source (rules : StaticRules) => rules.prohibitions.any fun
    | .cast condition => condition.eval v source original proposed
    | _ => false
  v.hasAbilityRule book prohibits || {v with board := proposed.board}.hasAbilityRule book fun source rules =>
    -- A rule on the arriving spell can still refer to "this card".
    let identified := if source.ref == proposed.spell.ref then {source with ref := original.ref} else source
    prohibits identified rules

def vetoed [DecidableEq α] (v : Situation α) (book : Rulebook α) : Action → Bool
  | .cast r targets method choices modes =>
    (v.board.lookup r).any fun original =>
      ((v.announce r targets (.byAction method) choices.x (modes := modes) (targetCounts := choices.targetCounts) (divisions := choices.divisions)).proposedSpell? r).any
        (v.forbidsCast book original)
  | _ => false

/-- Lift a predicate to a possibly missing object, or a possibly absent cost. -/
def Present (x : Option β) (P : β → Prop) : Prop :=
  match x with | none => False | some y => P y

instance (x : Option β) (P : β → Prop) [DecidablePred P] : Decidable (Present x P) := by
  cases x <;> unfold Present <;> infer_instance

end Qedh
