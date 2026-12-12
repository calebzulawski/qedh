import Qedh.Rules.CR712DoubleFaced
import Qedh.Legality
import Qedh.ResourcePayment
import Qedh.Rules.CR115TargetEvents

namespace Qedh

variable {α : Type} [DecidableEq α]

def activatePaymentSources? (book : Rulebook α) (p : Player) (paying : State α)
    (taps : List (Ref × Mana)) : Option (State α) :=
  taps.foldlM (init := paying) fun st (src, mana) => do
    guard (isLegal book st p (.tapForMana src mana))
    return produceMana st p src mana book

/-- CR 106.4a. Sample the remainder after activating mana abilities and
spending the chosen units, before the enclosing action continues. -/
def payManaReporting (book : Rulebook α) (paying : State α) (p : Player) (cost : Cost)
    (payment : Payment) : Option (ManaPaymentReport × State α) := do
  -- CR 118.2, 601.2g. A locked cost of zero has no mana payment window.
  guard (payment.ordinary && (payment.taps.isEmpty || cost != {}))
  let funded ← activatePaymentSources? book p paying payment.taps
  payFromPool? book funded p cost payment.spent

def payMana (book : Rulebook α) (paying : State α) (p : Player) (cost : Cost)
    (payment : Payment) : Option (State α) := (payManaReporting book paying p cost payment).map Prod.snd

private def applyCardCastEffect (s : State α) (p : Player) (spell : Ref)
    (fromInstruction : Option (StackObject α × CardCastEffect)) : State α := Id.run do
  let some (origin, .grantKeywordWhileControlled filter keyword) := fromInstruction | return s
  let board := s.board
  let some o := board.lookup spell | return s
  if !filter.matches board o || o.values.controller != some p then return s
  let effect : Effect α := {
    layer := .ability, selector := .ref spell, change := .grantKeyword keyword
    timestamp := s.nextEffectTimestamp, duration := .asLongAs (.controls spell p), resolvedFrom := some origin }
  return {s with effects := s.effects ++ [effect]}

def commitCast (book : Rulebook α) (s : State α) (p : Player) (r : Ref)
    (targets : List Target) (payment : Payment) (choice : CastingChoice := .byAction .ordinary) (choices : AnnouncementChoices := {}) (face : CastFace := .front) (modes : ModeChoices := [])
    (fromInstruction : Option (StackObject α × CardCastEffect) := none) : Option (State α) := do
  let v : Situation α := ⟨s, s.board, p⟩
  let original ← v.board.lookup r
  let announced ← v.announceCast? book original targets choice choices modes face
  let spell := { r with generation := r.generation + 1 }
  let proposed ← announced.proposedSpell? r
  if fromInstruction.isSome then
    if let .byAction (.usingAlternative location permission _) := choice then
      guard (permission.allowsInstructedCast v location original proposed)
  let o := proposed.spell
  guard (choices.tappedForCost.isEmpty && !v.forbidsCast book original proposed)
  guard (spellType o.values.face && announced.board.allowsLegendarySpell p o.values.face)
  let targetCounts ← spellTargetCounts? announced book o targets
  let declared ← announced.spellCost? book o choice.price choices.toCostChoices choice.spending
  let locked := announced.lockSpell book o declared targetCounts (some (s,r))
  guard (payment.taps.isEmpty || declared.total.mana != {})
  let locked := recordTargetAcquisitions book locked (StackObject.spell o).spellOrAbilityInfo
  let funded ← activatePaymentSources? book p locked payment.taps
  let paid ← declared.orderedSpellPayment? book funded p spell payment
  let paid := match original.preparedSource? v.board with
    | some source => paid.edit source.ref fun c =>
      if c.preparedSpell == some r then {c with preparedSpell := none} else c
    | none => paid
  let paid := applyCardCastEffect paid p spell fromInstruction
  let prior := paid.spellsCastThisTurn
  let counted := {paid with spellsCastThisTurn := prior.set p (prior.get p + 1)}
  let placed := recordCastArrival book v.board counted r
  let cast := recordEvent book placed (.spellCast p spell prior)
  return match s.window with
    | .searching .. => {cast with window := s.window}
    | _ => cast

end Qedh
