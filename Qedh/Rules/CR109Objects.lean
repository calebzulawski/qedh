import Qedh.Model

namespace Qedh

/-- CR 108.4a, 109.5. An instruction that asks for a controller uses
the owner if this object has none. This does not give it a controller. -/
def Object.controllerOrOwner (o : Object α) : Player := o.values.controller.getD o.card.owner

/-- CR 109.2. Disambiguate an object description before evaluating its
characteristics. A reference to a source captures a particular generation. -/
inductive ObjectDescription
  | permanent
  | cardIn (zone : Zone)
  | spell
  | source (ref : Ref)
  | thisScheme (ref : Ref)
  deriving DecidableEq, Repr

def ObjectDescription.select (domain : ObjectDescription) (properties : ObjectFilter) : ObjectFilter :=
  let scope := match domain with
    | .permanent => ObjectFilter.inZone .battlefield
    | .cardIn z => .both .isCard (.inZone z)
    | .spell => .inZone .stack
    | .source r => .ref r
    | .thisScheme r => .both (.ref r) (.both (.inZone .command) (.hasType .scheme))
  .both scope properties

/-- CR 110.4. These properties concern the type line. A permanent already
on the battlefield remains a permanent even if its type line becomes empty. -/
def CardType.permanent : CardType → Bool
  | .artifact | .battle | .creature | .enchantment | .land | .planeswalker => true
  | _ => false

def Face.isPermanentCard (f : Face α) : Bool := f.types.any CardType.permanent

def Face.isPermanentSpell (f : Face α) : Bool :=
  f.isPermanentCard && !f.types.any [CardType.land, .instant, .sorcery].contains

def ControllerCondition.holds (before : Board α) (controller : Player) (condition : ControllerCondition) : Bool :=
  let count (f : ObjectFilter) := (before.filter fun o => o.zone == .battlefield &&
    o.values.controller == some controller && f.matches before o).length
  match condition with
  | .always => true
  | .controlsAtLeast n f => decide (count f ≥ n)
  | .controlsAtMost n f => decide (count f ≤ n)

end Qedh
