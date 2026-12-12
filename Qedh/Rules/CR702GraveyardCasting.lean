import Qedh.Proposal
import Qedh.Rules.CR118TapPayments

namespace Qedh

/-- CR 702.34a, 702.81a, 702.133a, 702.138a. Retrace and jump-start add a
discard. Flashback and escape can include zone payments in the alternative. -/
def GraveyardCast.zoneCosts : GraveyardCast → List ZoneCost
  | .retrace => [.choose .discard (.hasType .land)]
  | .jumpStart => [.choose .discard .any]
  | .beamMeUp _ => [.choose (.returnToHand .beamUp) (.hasType .creature)]
  | .flashback _ moves | .escape _ moves => moves
  | .flashbackManaCost | .harmonize _ | .mayhem _ | .aftermath => []

def GraveyardCast.accepts (permission : GraveyardCast) (f : Face α) : Bool :=
  match permission with
  | .flashback .. | .flashbackManaCost | .jumpStart | .beamMeUp _ => f.types.any [CardType.instant, .sorcery].contains
  | .aftermath => f.hasAftermath
  | .retrace | .escape .. | .harmonize _ | .mayhem _ => true

def Object.discardedIntoGraveyard (card : Object α) (p : Player) (turn : Nat) : Bool :=
  card.zone == .graveyard p && card.card.owner == p && card.card.discardedOn == some turn

/-- CR 702.187c. Costless mayhem opens this object's graveyard as a play
origin. Ordinary land or spell timing and prices still apply. -/
def Object.mayPlayByMayhem (card : Object α) (p : Player) (turn : Nat) : Bool :=
  card.discardedIntoGraveyard p turn &&
    card.values.face.abilities.any (fun a => a.graveyardCast? == some (.mayhem none))

def Object.graveyardCastMethods (card : Object α) (p : Player) : List CastMethod :=
  if card.zone != .graveyard p then [] else
    card.values.face.abilities.zipIdx.filterMap fun (a, i) =>
      a.graveyardCast?.map (.fromGraveyard i)

/-- Check the exact occurrence in the pre-announcement graveyard and
the spell's derived qualities at proposal. -/
def GraveyardCast.permits (permission : GraveyardCast) (p : Player) (turn i : Nat)
    (card spell : Object α) : Bool :=
  card.zone == .graveyard p && card.card.owner == p && permission.accepts spell.values.face &&
    (match permission with | .mayhem _ => card.discardedIntoGraveyard p turn | _ => true) &&
    (card.card.splitRight.isNone || spell.values.face.abilities.any (fun a => a.graveyardCast? == some permission)) &&
    (card.values.face.abilities[i]?.bind Ability.graveyardCast?) == some permission

/-- The cast method contributes components even after the graveyard
permission has ceased to function. Each refers to its own occurrence. -/
def Object.graveyardCostOccurrences (spell : Object α) : List CostOccurrence :=
  match spell.card.castingChoice with
  | some (.byAction (.fromGraveyard i permission)) =>
    permission.zoneCosts.zipIdx.map fun (cost, index) =>
      ⟨⟨spell.ref, i, index⟩, .additionalMove cost⟩
  | _ => []

/-- CR 702.180a–b. The first tap component belongs to the announced
harmonize method. Lock the creature's power with the mana cost and leave
its tap for the later payment step. -/
def Object.harmonizeCostOccurrences? (spell : Object α) (board : Board α) (payer : Player)
    (choices : CostChoices) : Option (List CostOccurrence) := do
  let some (.byAction (.fromGraveyard i (.harmonize price))) := spell.card.castingChoice | return []
  let tap : TapGroupCost := {objects := .hasType .creature, count := .upTo 1}
  let chosen := (choices.spellTapPayments.lookup 0).getD []
  let creatures ← tap.members? board payer spell.ref chosen
  let reduction := creatures.head?.filter fun _ =>
    spell.values.face.abilities.any (fun a => a.graveyardCast? == some (.harmonize price))
  let reduction := reduction.toList.map fun o =>
    let power := ((o.stat? .power .current).getD 0).toNat
    CostOccurrence.mk ⟨spell.ref, i, 1⟩ (.reduce (.single (.generic power)))
  return ⟨⟨spell.ref, i, 0⟩, .spellTap {group := tap}⟩ :: reduction

end Qedh
