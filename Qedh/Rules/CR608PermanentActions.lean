import Qedh.Rules.CR603Events
import Qedh.Rules.CR102Players

namespace Qedh

/-- CR 608.2h. Consult the live battlefield incarnation first, then the
resolution's departures and the objects retained by the resolving item. -/
def StackObject.battlefieldInformation? (origin : StackObject α) (s : State α) (r : Ref) : Option (Object α) :=
  let captured := match origin with
    | .ability entry => entry.lastKnown? s r
    | .spell _ => (s.paymentObjects origin.sourceRef).lookup r
  let battlefield := fun (object : Object α) => object.zone == .battlefield
  (s.board.lookup r).filter battlefield <|>
    (s.resolutionDepartures.lookup r).filter battlefield <|> captured.filter battlefield

/-- CR 608.2f, 701.44d, 701.50c. The first eligible player in APNAP order
chooses from objects they currently control or last controlled. -/
def State.permanentActionChoices? (s : State α) (origin : StackObject α) (remaining : List Ref) :
    Option (Player × List Ref) :=
  let controllers := remaining.filterMap fun r =>
    (origin.battlefieldInformation? s r).map fun object => (r,object.controllerOrOwner)
  (duelSeating.apnap s.active).findSome? fun player =>
    let options := (controllers.filter (·.2 == player)).map Prod.fst
    if options.isEmpty then none else some (player,options)

/-- Each action finishes before the next selection. The engine retains only
the chosen action's bound instruction when it suspends for a player. -/
def runPermanentActionBatch (origin : StackObject α)
    (perform : State α → Ref → List Ref → State α) (resume : Ref → List Ref → BoundInstruction) :
    Nat → State α → List Ref → State α
  | 0, s, _ => s
  | fuel+1, s, remaining => Id.run do
    let some (player,options) := s.permanentActionChoices? origin remaining | return s
    if let [one] := options then
      let later := remaining.erase one
      let next := perform s one later
      if next.resolutionPrompt.isSome || next.outcome.isSome then return next
      return runPermanentActionBatch origin perform resume fuel next later
    let menu := options.map fun r => (r, ChoiceContinuation.instructions [resume r (remaining.erase r)])
    return {s with resolutionPrompt := some ⟨player,.instructionChoice (.recordedObject ⟨menu⟩),origin,[]⟩}

/-- CR 122.1. The action's counter placement requires the same permanent
to be live. Its controller is the player instructed to place the counters. -/
def placePermanentActionCounters [DecidableEq α] (book : Rulebook α) (s : State α)
    (permanent : Ref) (player : Player) (amount : Nat) : State α :=
  let board := s.board
  if amount != 0 && (board.lookup permanent).any (·.zone == .battlefield) then
    changeCounterBatch book board s [⟨.object permanent,.plusOne,amount,some player,true⟩]
  else s

end Qedh
