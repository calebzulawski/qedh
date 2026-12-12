import Qedh.Rules.CR400Zones

namespace Qedh

/-- CR 723.3c. The copy's ordinary face is the inset captured from the board. -/
private def State.createPreparedCopy (s : State α) (r : Ref) (controller : Player) (face : Face α) : State α :=
  let id : Ref := ⟨s.cards.length, 0⟩
  let copy : Card α := {printed := face, owner := controller, place := .exile, kind := .cardCopy, preparedFrom := some r}
  let next := (s.makeRoomAtTop .exile).edit r fun c => {c with preparedSpell := some id}
  {next with cards := next.cards ++ [copy]}

/-- CR 723.3a–c. The prepared incarnation and its new exile copy identify
each other. -/
def State.setPreparation (s : State α) (r : Ref) (prepared : Bool) : State α := Id.run do
  let some o := s.board.lookup r | return s
  let some controller := o.values.controller | return s
  if o.zone != .battlefield then return s
  if !prepared then
    return if o.card.preparedSpell.isSome then s.edit r (fun c => {c with preparedSpell := none}) else s
  let some inset := o.values.inset | return s
  if inset.kind != .preparation || o.card.preparedSpell.isSome then return s
  return s.createPreparedCopy r controller inset.face

/-- CR 723.3c. Keep the designation as the old copy loses its link. A
permanent that phases in prepared uses its then-current prepare spell. -/
def State.reissuePreparedCopy (s : State α) (r : Ref) : State α := Id.run do
  let some o := s.board.lookup r | return s
  let some old := o.card.preparedSpell | return s
  let cleared := s.edit old fun c =>
    if c.preparedFrom == some r then {c with preparedFrom := none} else c
  let some inset := o.values.inset | return cleared
  let some controller := o.values.controller | return cleared
  if inset.kind != .preparation then return cleared
  return cleared.createPreparedCopy r controller inset.face

end Qedh
