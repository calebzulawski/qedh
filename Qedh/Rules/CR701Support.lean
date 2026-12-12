import Qedh.Rules.CR109Objects

namespace Qedh

/-- Which kind of source bears a support instruction (CR 701.41a). -/
inductive SupportSource | permanent | instantOrSorcery
  deriving DecidableEq, Repr

/-- CR 701.41a. The one target group accepts up to the stated number. -/
def SupportSource.targetSlot (source : SupportSource) (maximum : Nat) : TargetSlot :=
  let creature := ObjectDescription.permanent.select (.hasType .creature)
  .objectGroup (.upTo maximum) (match source with
    | .permanent => .otherObject creature
    | .instantOrSorcery => .object creature)

/-- CR 701.41a. Each remaining legal target receives one counter in the same batch. -/
def AbilityBody.support (source : SupportSource) (maximum : Nat) : AbilityBody :=
  AbilityBody.withTargets [source.targetSlot maximum] fun recipients =>
    [.putCounters (.bound recipients) .plusOne 1]

end Qedh
