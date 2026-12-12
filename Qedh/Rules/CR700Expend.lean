import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 700.14. The mana component of a spell cost contributes only
the actual units spent. Match thresholds before proceeding to other costs. -/
def State.recordCastingMana [DecidableEq α] (s : State α) (book : Rulebook α) (p : Player)
    (spell : Ref) (spent : List Mana) : State α :=
  if spent.isEmpty then s else
    let prior := s.manaSpentCastingThisTurn.get p
    let noted := s.edit spell fun c => {c with manaSpentToCast := spent}
    let counted := {noted with manaSpentCastingThisTurn := s.manaSpentCastingThisTurn.set p (prior + spent.length)}
    recordEvent book counted (.castingManaSpent p spell prior spent)

end Qedh
