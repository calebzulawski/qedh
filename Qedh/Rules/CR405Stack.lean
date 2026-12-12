import Qedh.Rules.CR109Objects
import Qedh.Rules.CR400Zones

namespace Qedh

def StackObject.id : StackObject α → StackId
  | .spell o => .spell o.ref
  | .ability e => .ability e.ability.id

/-- CR 405.1/4. Only a spell supplies a card's characteristics to stack
predicates. The source of an ability can still be identified independently. -/
def StackObject.spell? : StackObject α → Option (Object α)
  | .spell card => some card
  | .ability _ => none

def StackObject.abilityLink? : StackObject α → Option AbilityLink
  | .ability e => e.ability.link
  | .spell _ => none

def StackObject.sourceRef : StackObject α → Ref
  | .spell o => o.ref
  | .ability e => e.ability.source

def StackObject.controller : StackObject α → Player
  | .spell o => o.controllerOrOwner
  | .ability e => e.ability.controller

def StackObject.bodies? [DecidableEq α] (book : Rulebook α) : StackObject α → Option (List AbilityBody)
  | .spell o => (o.selectedSpell? book).map SelectedSpell.bodies
  | .ability e => e.ability.program.bodies?

def StackObject.bodies [DecidableEq α] (book : Rulebook α) (o : StackObject α) : List AbilityBody :=
  (o.bodies? book).getD []

def StackObject.position : StackObject α → Nat
  | .spell o => o.card.position
  | .ability e => e.position

def StackObject.targets : StackObject α → List Target
  | .spell o => match o.card.place with
    | .stack _ ts => ts
    | _ => []
  | .ability e => e.targets

def StackObject.divisions : StackObject α → List TargetDivision
  | .spell o => o.card.divisions
  | .ability e => e.ability.divisions

def StackObject.targetCounts : StackObject α → List Nat
  | .spell o => o.card.targetCounts
  | .ability e => e.ability.targetCounts

def StackObject.spellOrAbilityInfo (obj : StackObject α) : SpellOrAbilityInfo :=
  let subject : ResolutionSubject := match obj with
    | .spell o => .spell o.ref
    | .ability e => match e.ability.origin with
      | .activation _ mode => .activated e.ability.id e.ability.source e.ability.index mode
      | .trigger .. => match e.ability.delayed with
        | some d => .delayed e.ability.id e.ability.source d.creator
        | none => .triggered e.ability.id e.ability.source e.ability.index
      | .stateTrigger .. => .triggered e.ability.id e.ability.source e.ability.index
  ⟨subject, obj.controller, obj.targets⟩

abbrev StackObject.resolutionEvent (obj : StackObject α) := obj.spellOrAbilityInfo

theorem StackObject.resolutionEvent_id (obj : StackObject α) :
    obj.resolutionEvent.subject.stackId? = some obj.id := by
  cases obj with
  | spell => rfl
  | ability e => cases h : e.ability.origin <;> cases d : e.ability.delayed <;> simp [resolutionEvent, spellOrAbilityInfo, h, d, ResolutionSubject.stackId?, id]

/-- All stack objects in resolution order, including their bound choices.
Spells use their live derived characteristics. -/
def State.stack (s : State α) : List (StackObject α) :=
  let spells := s.board.filterMap fun o => match o.card.place with
    | .stack .. => some (StackObject.spell o)
    | _ => none
  orderedBy (fun x y => x.position ≤ y.position) (spells ++ s.stackAbilities.map StackObject.ability)

def State.pushAbility (s : State α) (a : AbilityInstance α) (targets : List Target)
    (revealedCards : List Ref := []) : State α :=
  let raised := s.makeRoomAtTop .stack
  { raised with stackAbilities := ⟨a, targets, 0, revealedCards⟩ :: raised.stackAbilities }

end Qedh
