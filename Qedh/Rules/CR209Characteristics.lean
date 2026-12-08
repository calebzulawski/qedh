import Qedh.Rules.CR200CardParts

namespace Qedh

def CounterCharacteristic.part : CounterCharacteristic → CardPart
  | .loyalty => .loyalty | .defense => .defense

/-- CR 209–210. Read the physical printing independently of the current counter total. -/
def CardPrinting.counterBox (print : CardPrinting α) (which : CounterCharacteristic) :=
  print.textAt which.part .lowerRight

theorem Object.characteristic_on_battlefield (o : Object α) (which : CounterCharacteristic)
    (zone : o.zone = .battlefield) (typed : which.cardType ∈ o.values.face.types) :
    o.counterCharacteristic? which = some (o.card.counters.count which.counter) := by
  simp [Object.counterCharacteristic?, guard, typed, zone]

theorem Object.characteristic_off_battlefield (o : Object α) (which : CounterCharacteristic)
    (zone : o.zone ≠ .battlefield) (typed : which.cardType ∈ o.values.face.types) :
    o.counterCharacteristic? which = some ((o.values.face.startingNumber which).eval
      (if o.zone == .stack then o.card.announcedX else 0)) := by
  simp [Object.counterCharacteristic?, guard, typed, zone]

theorem Object.characteristic_absent (o : Object α) (which : CounterCharacteristic)
    (untyped : which.cardType ∉ o.values.face.types) :
    o.counterCharacteristic? which = none := by simp [Object.counterCharacteristic?, guard, untyped]

end Qedh
