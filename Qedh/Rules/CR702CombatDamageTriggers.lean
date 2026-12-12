import Qedh.Model

namespace Qedh

/-- CR 702.70a, 702.112a, 702.115a. Group the actual combat damage from
this source by recipient so the resolving ability can read that player. -/
def Trigger.selfDealsCombatDamageToPlayer : Trigger :=
  .damage {dealer := .thisObject, recipient := .player .everyone, combat := some true} .byPair

/-- CR 702.70a–b. Each occurrence puts its own ability on the stack. -/
def Ability.poisonous (amount : Nat) : Ability α :=
  .text (.triggered .selfDealsCombatDamageToPlayer
    {instructions := [.givePlayerCounters (.one .triggeringPlayer) .poison amount]})

/-- CR 702.115a–b. The damage recipient exiles the top card at resolution. -/
def Ability.ingest : Ability α :=
  .text (.triggered .selfDealsCombatDamageToPlayer
    {instructions := [.moveGroups [(.topOfLibrary .triggeringPlayer (.constant 1), .exile)]]})

end Qedh
