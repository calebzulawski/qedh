import QedhTests.XMage.Snapshot

namespace Qedh.Tests.OneShotEffects
open Cards

private def r (slot : Nat) (gen := 0) : Ref := ⟨slot,gen⟩
private def card (f : Face Text) (p : Player) (place : Place) : Card Text := {printed := f,owner := p,place}
private def temporary (s : State Text) (target holder : Ref) (under : Option Player := none) :=
  moveUntilDeparture book s target .exile holder under

/-- CR 610.3b. Returning the Priest to the battlefield before its first
trigger resolves cannot restore the original interval. -/
theorem departed_and_returned :
    let s : State Text := {cards := [card grizzlyBears .one (.battlefield .one),card grizzlyBears .two (.battlefield .two)]}
    let later := (s.moveToTop (r 0) .hand).moveToTop (r 0 1) (.battlefield .one)
    temporary later (r 1) (r 0) = (later,none) := by decide

/-- Every declaration that omits the return controller uses the same zone rule. -/
theorem default_return_controller [DecidableEq α] (rules : Rulebook α) (s : State α)
    (origin : StackObject α) (env : TargetBindings slots) (card boundary : ObjectOperand slots)
    (destination : MoveDestination) (obj : Object α) (holder : ObjectReference α)
    (live : card.live? s origin env = some obj) (named : boundary.reference? s origin env = some holder) :
    (ObjectOperation.moveUntilLeaves card destination boundary).run rules s origin env =
      moveUntilDeparture rules s obj.ref destination holder.ref none := by
  simp [ObjectOperation.run,live,named]

private def twoReturns : Option (State Text) := do
  let observer := {grizzlyBears with abilities := [.text (.triggered (.otherObject (.enters (.hasType .creature))) {})]}
  let s : State Text := {cards := [card grizzlyBears .one (.battlefield .one),card grizzlyBears .two (.battlefield .two),
    card observer .one (.battlefield .two),card observer .two (.battlefield .one)]}
  let (first,a) := temporary s (r 2) (r 0)
  let (second,b) := temporary first (r 3) (r 1)
  guard (a == some (r 2 1) && b == some (r 3 1) && second.zoneReturns.length == 2)
  let lethal := [r 0,r 1].foldl (fun st ref => st.edit ref fun c => {c with damage := 2}) second
  play? book lethal (.stateBased [])

set_option maxRecDepth 5000 in
/-- CR 610.3d. Both holders die in one state-based action batch. Each returned
creature is controlled by its owner and triggers for the other's entry. -/
theorem simultaneous_returns : twoReturns.any (fun s =>
    let sawEntry := fun observer entrant => s.waiting.any fun a => a.source == observer &&
      a.origin == .trigger (.otherObject (.enters (.hasType .creature))) (.enteredBattlefield entrant)
    (s.board.lookup (r 2 2)).any (fun o => o.zone == .battlefield && o.values.controller == some .one) &&
    (s.board.lookup (r 3 2)).any (fun o => o.zone == .battlefield && o.values.controller == some .two) &&
    sawEntry (r 2 2) (r 3 2) && sawEntry (r 3 2) (r 2 2) &&
    s.waiting.length == 2 && s.stack.isEmpty && s.zoneReturns.isEmpty) = true := by decide

/-- A returning card is identified by the result of the first move. Sending a
later incarnation to exile never gives the older claim a new object. -/
theorem no_second_return :
    let s : State Text := {cards := [card forest .one (.battlefield .one),card grizzlyBears .two .hand]}
    let moved := (temporary s (r 1) (r 0)).1
    let other := (moved.moveToTop (r 1 1) .graveyard).moveToTop (r 1 2) .exile
    let result := returnToHandTogether book other [r 0]
    (result.board.lookup (r 1 3)).any (·.zone == .exile) ∧ result.zoneReturns = [] := by decide

/-- A state-based action can end the interval. Primal Clay's controller
chooses its entry form during that move, before either player gets priority. -/
private def clay : State Text :=
  let s : State Text := {cards := [card grizzlyBears .one (.battlefield .one),card primalClay .two (.battlefield .two)]}
  let moved := (temporary s (r 1) (r 0) (some .one)).1
  moved.edit (r 0) fun c => {c with damage := 2}

private def chooseClay (p : Player) (form : Nat) : Move :=
  .withReturnEntries [{object := r 1 1,player := p,forms := [form]}] (.stateBased [])

set_option maxRecDepth 5000 in
theorem choose_return_entry :
    (play? book clay (.stateBased [])).isNone ∧ (play? book clay (chooseClay .two 2)).isNone ∧
    (play? book clay (chooseClay .one 3)).isNone ∧
    (play? book clay (chooseClay .one 2)).any (fun next => next.returnInputs == some [] &&
      next.zoneReturns.isEmpty && (next.board.lookup (r 1 2)).any (fun o =>
        o.values.controller == some .one && o.powerToughness == some ⟨1,6⟩ && o.values.face.keywords.contains .defender)) := by decide

#guard (XMage.roundTripState clay).toOption == some clay

end Qedh.Tests.OneShotEffects
