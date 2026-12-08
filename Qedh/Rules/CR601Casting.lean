import Qedh.Rules.CR712DoubleFaced
import Qedh.Legality
import Qedh.ResourcePayment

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
  guard (payment.taps.isEmpty || cost != {})
  let funded ← activatePaymentSources? book p paying payment.taps
  payFromPool? book funded p cost payment.spent

def payMana (book : Rulebook α) (paying : State α) (p : Player) (cost : Cost)
    (payment : Payment) : Option (State α) := (payManaReporting book paying p cost payment).map Prod.snd

def commitCast (book : Rulebook α) (s : State α) (p : Player) (r : Ref)
    (targets : List Target) (payment : Payment) (choice : CastingChoice := .byAction .ordinary) (choices : AnnouncementChoices := {}) (face : CastFace := .front) (modes : ModeChoices := []) : Option (State α) := do
  let back ← match face with
    | .front => pure none
    | .transformed => do
      let o ← s.board.lookup r
      pure (some (← book.transformingBack? o.card))
  let announced := (Situation.mk s s.board p).announce r targets choice choices.x back modes choices.targetCounts choices.divisions
  let spell := { r with generation := r.generation + 1 }
  let proposed ← announced.proposedSpell? r
  let o := proposed.spell
  let original ← s.board.lookup r
  guard (choices.tappedForCost.isEmpty && !(Situation.mk s s.board p).forbidsCast book original proposed)
  guard (spellType o.values.face && announced.board.allowsLegendarySpell p o.values.face)
  let targetCounts ← spellTargetCounts? announced book o targets
  let declared ← announced.spellCost? book o choice.price choices.toCostChoices choice.spending
  let moved := recordCardDepartures book s announced.game [r]
  let locked := moved.edit spell fun c => {c with declaredCost := some declared, targetCounts}
  let locked := locked.watchDurations (fun _ => announced.board) (.spell spell) spell p (o.values.face.spellBodies book o.card.chosenModes)
  let funded ← payMana book {locked with window := .manaPayment p} p declared.manaToSpend payment
  let paid ← payLife? book funded p declared.total.life
  let paid := paid.edit spell fun c => {c with manaSpentToCast := payment.spent}
  let cast := recordEvent book paid (.spellCast p spell)
  return match s.window with
    | .searching .. => {cast with window := s.window}
    | _ => cast

end Qedh
