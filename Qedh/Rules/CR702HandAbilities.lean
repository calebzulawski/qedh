import Qedh.Abilities

namespace Qedh

private def discardActivation (price : ResourcePrice) (body : AbilityBody)
    (payment : ZoneCostAction := .discard) (timing : ActionTiming := .asInstant) : AbilityText :=
  .scoped (.only [.hand])
    (.activated {mana := price.mana, life := price.life, zoneCosts := [.source payment]} body timing)

private def searchAndShuffle (quality : SearchQuality []) : AbilityBody :=
  let chosen : ObjectSelection [.objectsResult] := .bound .boundObjects
  {instructions := [
    .search {quality} (.withRevealed .controller chosen fun revealed => .returnToHand revealed),
    .shuffleLibrary .controller .controller]}

/-- CR 702.29a/e. Both kinds of cycling pay the same tagged discard.
Typecycling searches, reveals, moves the result and then shuffles. -/
def AbilityText.cycling (price : ResourcePrice) (searchFor : Option ObjectFilter) : AbilityText :=
  let body := match searchFor with
    | none => {instructions := [.drawCards (.one .controller) 1]}
    | some filter => searchAndShuffle (.matching filter)
  discardActivation price body .cycle

/-- CR 702.29c. The trigger follows the new object to its discard destination. -/
def AbilityText.whenCycled (body : AbilityBody) : AbilityText :=
  .scoped (.except []) (.triggered .selfCycles body)

/-- CR 400.7j, 702.53a. Read the discarded card through the result
bound by the discard payment. -/
def AbilityText.transmute (price : ResourcePrice) : AbilityText :=
  discardActivation price (searchAndShuffle (.sameManaValueAs (.mentioned (.zonePayment 0 .after))))
    (timing := .asSorcery)

/-- CR 702.77a. The creature is a target of the announced activation. -/
def AbilityText.reinforce (amount : Nat) (price : ResourcePrice) : AbilityText :=
  discardActivation price (AbilityBody.withTarget
    (.object (.both (.inZone .battlefield) (.hasType .creature))) fun creature =>
      [.putCounters (.target creature) .plusOne amount])

end Qedh
