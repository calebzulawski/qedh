import Qedh.OracleBuiltin
import Qedh.Legality
import Qedh.Rules.CR611Effects

namespace Qedh.Cards

/-- The searching window denotes the open search, before any cards are found. -/
def duringOwnSearch : StaticRules where
  castPermissions := [{condition := .both .sameObject (.inZone .spell .actorsLibrary), timing := .duringOwnSearch}]

theorem duringOwnSearch_iff (v : Situation α) (source spell : Object α) (proposed : ProposedSpell α) :
    duringOwnSearch.grantsCast v source spell proposed = true ↔ source.ref = spell.ref ∧
      spell.zone = .library v.actor ∧ v.game.window = .searching v.actor v.actor ∧ v.game.searchIncludes spell.ref = true := by
  simp [duringOwnSearch, StaticRules.grantsCast, CastPermission.availableFrom, PlayRuleScope.admits,
    CastCondition.requiresThisCard, CastCondition.specifiesOrigin, CastCondition.test, CastTiming.allowsWith, CastTiming.allows, ZoneExpr.eval, and_assoc]

def opponentsCastFromHand : StaticRules where
  prohibitions := [.cast (.both (.inZone .source (.fixed .battlefield))
    (.both (.neg (.controlledByActor .source)) (.neg (.inZone .spell .actorsHand))))]


def creatureSlot : TargetSlot := .permanent (.hasType .creature)

def growthEffect (target : Ref) (timestamp : Nat) : Effect α :=
  modifyUntilEndOfTurn target ⟨3, 3⟩ timestamp

def growthBody : AbilityBody := AbilityBody.withTarget creatureSlot fun creature =>
  [.untilEndOfTurn (.target creature) (.stats ⟨3, 3⟩)]

/-- The old opponents are bound before removal. The attacker is chosen
during resolution, after those that qualify have become unblocked. -/
def balduvianWarlordAbility : AbilityText :=
  .activated {tapSource := true} (AbilityBody.withTarget .blockingCreature fun target =>
    let blocker := ObjectOperand.object (target.weaken .objectsResult)
    let afterChoice := ObjectOperand.object ((target.weaken .objectsResult).weaken .objectsResult)
    [.bindSelection (.blockedBy (.object target) true) .all fun former =>
      .sequence (.removeFromCombat (.one blocker)) (.sequence (.becomeUnblocked former)
        (.bindSelection .attacking (.chooseOne .controller) fun opponent =>
          .assignBlocks (.one afterChoice) opponent))]) (.duringStep .blockers)

abbrev voidWinnower := Oracle.Builtin.cardVoidWinnower
abbrev blaze := Oracle.Builtin.cardBlaze
abbrev cloudshift := Oracle.Builtin.cardCloudshift
abbrev forest := Oracle.Builtin.cardForest
abbrev crypticSpires := Oracle.Builtin.cardCrypticSpires
abbrev alphaMyr := Oracle.Builtin.cardAlphaMyr
abbrev ghostfireBlade := Oracle.Builtin.cardGhostfireBlade
abbrev holyStrength := Oracle.Builtin.cardHolyStrength
abbrev daybreakCoronet := Oracle.Builtin.cardDaybreakCoronet
abbrev primalClay := Oracle.Builtin.cardPrimalClay
abbrev tarmogoyf := Oracle.Builtin.cardTarmogoyf
abbrev lostOrderOfJarkeld := Oracle.Builtin.cardLostOrderOfJarkeld
abbrev grizzlyBears := Oracle.Builtin.cardGrizzlyBears
abbrev panglacialWurm := Oracle.Builtin.cardPanglacialWurm
abbrev drannithMagistrate := Oracle.Builtin.cardDrannithMagistrate
abbrev giantGrowth := Oracle.Builtin.cardGiantGrowth
abbrev yoreTillerNephilim := Oracle.Builtin.cardYoreTillerNephilim
abbrev windshaperPlanetar := Oracle.Builtin.cardWindshaperPlanetar
abbrev flashFoliage := Oracle.Builtin.cardFlashFoliage
abbrev balduvianWarlord := Oracle.Builtin.cardBalduvianWarlord
abbrev widespreadPanic := Oracle.Builtin.cardWidespreadPanic
abbrev avenMindcensor := Oracle.Builtin.cardAvenMindcensor
abbrev untamedWilds := Oracle.Builtin.cardUntamedWilds
abbrev firemindsForesight := Oracle.Builtin.cardFiremindsForesight
abbrev blizzardSpecter := Oracle.Builtin.cardBlizzardSpecter
abbrev subtleStrike := Oracle.Builtin.cardSubtleStrike
abbrev preordain := Oracle.Builtin.cardPreordain
abbrev curate := Oracle.Builtin.cardCurate

def book : Rulebook Text where
  entries := [
    (.duringOwnSearch, .staticRules duringOwnSearch),
    (.opponentsCastFromHand, .staticRules opponentsCastFromHand),
    (.growth, .spell growthBody)]
  unique := by decide
  oracleCards := Oracle.Builtin.faces
  oracleCardFaces := Oracle.Builtin.pairs

end Qedh.Cards
