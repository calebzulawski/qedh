import Qedh.World

namespace Qedh

def ZoneMovePattern.matches (pattern : ZoneMovePattern) (board : Board α)
    (controller : Player) (moving : Object α) : Bool :=
  pattern.owner.includes controller moving.card.owner &&
    pattern.fromZone.all (· == moving.zone.kind) && pattern.object.matches board moving

/-- CR 614.1, 614.4. Read each source's functioning ability and the moving
object's characteristics immediately before the proposed graveyard event. -/
def Board.exilesInstead (board : Board α) (moving : Object α) : Bool :=
  moving.zone != .graveyard moving.card.owner && board.any fun source => source.zone.kind == source.values.face.abilityZone source.card.kind &&
    source.values.face.abilities.any fun
      | .exileInsteadOfGraveyard pattern => pattern.matches board source.controllerOrOwner moving
      | _ => false

/-- CR 122.1h. A finality counter replaces this permanent's graveyard move. -/
def Card.counterDestination (card : Card α) (to : Place) : Place :=
  if card.place.zone card.owner == .battlefield && to == .graveyard && card.counters.contains .finality
    then .exile else to

/-- CR 614.5–6, 122.1h. The proposed graveyard event has one actual destination.
Once a replacement has sent the object to exile, none of these graveyard rules
can apply again. Finality works even if the permanent has lost its abilities. -/
def Board.graveyardDestination (board : Board α) (r : Ref) : Place :=
  if (board.lookup r).any (fun o =>
      (o.card.counterDestination .graveyard == .exile) || board.exilesInstead o)
    then .exile else .graveyard

theorem Board.graveyardDestination_of_replacement (board : Board α) (moving : Object α)
    (live : board.lookup moving.ref = some moving) (applies : board.exilesInstead moving = true) :
    board.graveyardDestination moving.ref = .exile := by simp [graveyardDestination,live,applies]

/-- Only the proposed graveyard destination can be replaced by this family.
The optional board fixes the characteristics for all moves in the same event. -/
def State.destinationAfterReplacements (s : State α) (r : Ref) (to : Place) (before : Option (Board α)) : Place :=
  match to with
  | .graveyard => (match before with | some board => board | none => s.board).graveyardDestination r
  | other => other

theorem State.destinationAfterReplacements_idempotent (s : State α) (r : Ref) (to : Place)
    (before : Option (Board α)) :
    s.destinationAfterReplacements r (s.destinationAfterReplacements r to before) before =
      s.destinationAfterReplacements r to before := by
  cases to <;> try rfl
  simp only [destinationAfterReplacements, Board.graveyardDestination]
  split <;> simp_all

end Qedh
