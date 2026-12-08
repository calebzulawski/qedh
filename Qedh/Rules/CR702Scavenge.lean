import Qedh.Abilities

namespace Qedh

/-- CR 702.97a. The exiled card supplies its power as it last existed in the
graveyard. Exiling it is a cost, paid before the opponent can respond. -/
def AbilityText.scavenge (price : PrintedManaCost) : AbilityText :=
  .scoped (.only [.graveyard]) (.activated {mana := price, zoneCosts := [.source (.exileFrom .graveyard)]}
    (AbilityBody.withTarget (.object (.both (.inZone .battlefield) (.hasType .creature))) fun creature =>
      [.putCountersBy (.target creature) .plusOne (.powerOf (.mentioned (.zonePayment 0 .before)))]) .asSorcery)

end Qedh
