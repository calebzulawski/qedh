import Qedh.Model

namespace Qedh

/-- CR 700.4. The old zone and the destination after replacements determine
whether a permanent died. Creaturehood is a separate look-back question. -/
def Zone.diesTo (old dest : Zone) : Bool := old == .battlefield && dest.kind == .graveyard

theorem Zone.diesTo_iff (old dest : Zone) : old.diesTo dest = true ↔
    old = .battlefield ∧ ∃ owner, dest = .graveyard owner := by
  cases dest <;> simp [diesTo, Zone.kind]

/-- A sacrifice supplies its own departure receipt. The ordinary route emits a
death receipt alongside the battlefield-exit event. Count each old identity once. -/
def permanentGraveyardArrivals (events : List GameEvent) : List Ref :=
  (events.filterMap fun
    | .died r => some r
    | .sacrificed _ r dest _ => if Zone.battlefield.diesTo dest then some r else none
    | _ => none).eraseDups

def creatureDeathsIn (before : Board α) (events : List GameEvent) : Nat :=
  (permanentGraveyardArrivals events).countP fun r => (before.lookup r).any fun o =>
    o.zone == .battlefield && o.values.face.types.contains .creature

end Qedh
