import Qedh.Proposal
import Qedh.Rules.CR302Creatures

namespace Qedh

variable {α : Type} [DecidableEq α]

def canUseTapSymbol (p : Player) (o : Object α) : Bool :=
  o.canUseCreatureSymbols p

def canTapSource (p : Player) (o : Object α) : Bool := !o.card.tapped && canUseTapSymbol p o

/-- The choices on one permanent share its single tap cost, including when it
has multiple basic land types. CR 302.6 also applies to animated lands. -/
def availableOutputs (v : Situation α) (o : Object α) : List Mana :=
  if o.zone == .battlefield && o.values.controller == some v.actor && canTapSource v.actor o then
    o.values.face.tapMana
  else []

def permittedOutputs (v : Situation α) (book : Rulebook α) (src : Object α) : List Mana :=
  (availableOutputs v src).filter fun m => !vetoed v book (.tapForMana src.ref m)

/-- Eligible permanents and their available one-unit outputs, in board order. -/
def fundingPermanents (v : Situation α) (book : Rulebook α) : List (Ref × List Mana) :=
  v.board.filterMap fun src =>
    let outputs := permittedOutputs v book src
    if outputs.isEmpty then none else some (src.ref, outputs)

def fundingSources (v : Situation α) (book : Rulebook α) : List (List Mana) :=
  (fundingPermanents v book).map Prod.snd

end Qedh
