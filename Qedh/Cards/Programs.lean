import Qedh.Cards.Vocabulary

namespace Qedh.Cards.Programs

/- Typed ability programs reused by the Oracle importer. Card characteristics
   and the assembly of published faces come from the generated catalog. -/

def cardAccordersShield : List (Ability Text) :=
  [Qedh.Ability.bearerBonus (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)) { power := 0, toughness := 3 },
   Qedh.Ability.bearerGrants
     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
     (Qedh.Ability.keyword (Qedh.Keyword.vigilance)),
   Qedh.Ability.attachmentActivation
     (Qedh.AttachmentAbility.equip (Qedh.ObjectFilter.any) false)
     { tapGroup := none,
       zoneCosts := [],
       mana := { toCost := { exact := [], generic := 3 }, symbols := [] },
       tapSource := false,
       untapSource := false,
       life := 0,
       spendCounters := [],
       removeCountersFromSource := [],
       loyalty := none,
       revealCosts := [] }]

def cardActOfTreason : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.gainControl))
                            []
                            (Qedh.Duration.untilEndOfTurn),
                          Qedh.Instruction.untapObjects (Qedh.ObjectSelection.target { index := 0, valid := by decide }),
                          Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.keyword (Qedh.Keyword.haste)))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardAgelessEntity : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.gainsLife (Qedh.RelativePlayers.controller))
       { targetSlots := [],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.source)
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.eventAmount)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardAlmsCollector : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flash),
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [{ affects := Qedh.RelativePlayers.opponents,
                                event := Qedh.DrawMatch.multiple 2,
                                when_ := Qedh.DrawCondition.always,
                                instead := [Qedh.DrawInstead.draw
                                              [Qedh.DrawPlayer.controller, Qedh.DrawPlayer.drawer]
                                              1] }],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardAngelicDestiny : List (Ability Text) :=
  [Qedh.Ability.enchant
     (Qedh.EnchantQuality.object
       (Qedh.ObjectFilter.both
         (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
       none
       none
       none),
   Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.hasType (Qedh.CardType.creature),
       change := Qedh.TemporaryChange.typeLine
                   [Qedh.TypeLineChange.addSubtypes [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Angel"]],
       controllers := Qedh.RelativePlayers.everyone,
       additional := [Qedh.TemporaryChange.stats { power := 4, toughness := 4 },
                      Qedh.TemporaryChange.keyword (Qedh.Keyword.flying),
                      Qedh.TemporaryChange.keyword (Qedh.Keyword.firstStrike)],
       onBearer := true,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.attachedPermanentLeaves
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
         (some (Qedh.ZoneKind.graveyard)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.withResult
                            (Qedh.ObjectOperation.move
                              (Qedh.ObjectOperand.enchantingAura (Qedh.ObjectOperand.source))
                              (Qedh.MoveDestination.ownersHand))
                            (Qedh.Instruction.nothing)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardAnimateLand : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.land))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed
                              (Qedh.TemporaryChange.typeLine [Qedh.TypeLineChange.addTypes [Qedh.CardType.creature]]))
                            [Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.setStats { power := 3, toughness := 3 })]
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardAnointedProcession : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [{ affects := Qedh.RelativePlayers.controller,
                                 matching := Qedh.FaceCriterion.any,
                                 change := Qedh.TokenCreationChange.copies 2 }],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardApostlesBlessing : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.controlledObject
                             (Qedh.RelativePlayers.controller)
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.either
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.artifact))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))))],
         instructions := [Qedh.Instruction.chooseColor
                            (Qedh.SinglePlayer.controller)
                            (Qedh.Instruction.continuous
                              (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                              (Qedh.ResolvingChange.fixed
                                (Qedh.TemporaryChange.keyword
                                  (Qedh.Keyword.protection
                                    (Qedh.ProtectionQuality.characteristic
                                      (Qedh.FaceCriterion.hasColor (Qedh.Color.white)))
                                    (Qedh.ProtectionAuraException.none))))
                              []
                              (Qedh.Duration.untilEndOfTurn))
                            (Qedh.Instruction.continuous
                              (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                              (Qedh.ResolvingChange.fixed
                                (Qedh.TemporaryChange.keyword
                                  (Qedh.Keyword.protection
                                    (Qedh.ProtectionQuality.characteristic
                                      (Qedh.FaceCriterion.hasColor (Qedh.Color.blue)))
                                    (Qedh.ProtectionAuraException.none))))
                              []
                              (Qedh.Duration.untilEndOfTurn))
                            (Qedh.Instruction.continuous
                              (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                              (Qedh.ResolvingChange.fixed
                                (Qedh.TemporaryChange.keyword
                                  (Qedh.Keyword.protection
                                    (Qedh.ProtectionQuality.characteristic
                                      (Qedh.FaceCriterion.hasColor (Qedh.Color.black)))
                                    (Qedh.ProtectionAuraException.none))))
                              []
                              (Qedh.Duration.untilEndOfTurn))
                            (Qedh.Instruction.continuous
                              (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                              (Qedh.ResolvingChange.fixed
                                (Qedh.TemporaryChange.keyword
                                  (Qedh.Keyword.protection
                                    (Qedh.ProtectionQuality.characteristic (Qedh.FaceCriterion.hasColor (Qedh.Color.red)))
                                    (Qedh.ProtectionAuraException.none))))
                              []
                              (Qedh.Duration.untilEndOfTurn))
                            (Qedh.Instruction.continuous
                              (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                              (Qedh.ResolvingChange.fixed
                                (Qedh.TemporaryChange.keyword
                                  (Qedh.Keyword.protection
                                    (Qedh.ProtectionQuality.characteristic
                                      (Qedh.FaceCriterion.hasColor (Qedh.Color.green)))
                                    (Qedh.ProtectionAuraException.none))))
                              []
                              (Qedh.Duration.untilEndOfTurn))
                            (Qedh.Instruction.continuous
                              (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                              (Qedh.ResolvingChange.fixed
                                (Qedh.TemporaryChange.keyword
                                  (Qedh.Keyword.protection
                                    (Qedh.ProtectionQuality.characteristic
                                      (Qedh.FaceCriterion.hasType (Qedh.CardType.artifact)))
                                    (Qedh.ProtectionAuraException.none))))
                              []
                              (Qedh.Duration.untilEndOfTurn))
                            true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardArcTrail : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget, Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 2,
                          Qedh.Instruction.damageTarget { index := 1, valid := by decide } 1],
         distinctSlots := [(⟨0, by decide⟩, ⟨1, by decide⟩)],
         divisionTotals := [] })
     none]

def cardArcaneMelee : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [{ change := Qedh.CostAdjustment.reduce (Qedh.ManaSymbol.single (Qedh.ManaComponent.generic 2)),
                         subject := Qedh.CostSubject.spell,
                         players := Qedh.RelativePlayers.everyone,
                         objects := Qedh.ObjectFilter.either
                                      (Qedh.ObjectFilter.hasType (Qedh.CardType.instant))
                                      (Qedh.ObjectFilter.hasType (Qedh.CardType.sorcery)),
                         sourceCondition := Qedh.ObjectFilter.any,
                         targeting := none,
                         onlySelf := false }],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardArcboundBruiser : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [{ kind := Qedh.CounterKind.powerToughness 1 1,
                          count := Qedh.ObjectQuantity.fixed 3,
                          placer := Qedh.EntryPlacer.controller }],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfLeaves (some (Qedh.ZoneKind.graveyard)) (Qedh.ObjectFilter.any))
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.both
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.artifact))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))))],
         instructions := [Qedh.Instruction.mayPutCountersBy
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.objectQuantity
                              (Qedh.ObjectOperand.source)
                              (Qedh.ObjectQuantity.counters (Qedh.CounterKind.powerToughness 1 1)))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardArcboundHybrid : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.haste),
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [{ kind := Qedh.CounterKind.powerToughness 1 1,
                          count := Qedh.ObjectQuantity.fixed 2,
                          placer := Qedh.EntryPlacer.controller }],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfLeaves (some (Qedh.ZoneKind.graveyard)) (Qedh.ObjectFilter.any))
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.both
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.artifact))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))))],
         instructions := [Qedh.Instruction.mayPutCountersBy
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.objectQuantity
                              (Qedh.ObjectOperand.source)
                              (Qedh.ObjectQuantity.counters (Qedh.CounterKind.powerToughness 1 1)))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardArchangelOfThune : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.keyword (Qedh.Keyword.lifelink),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.gainsLife (Qedh.RelativePlayers.controller))
       { targetSlots := [],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.controlled (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardAuntiesSnitch : List (Ability Text) :=
  [Qedh.Ability.combatRestriction (Qedh.CombatRestriction.cannotBlock (Qedh.ObjectFilter.any)),
   Qedh.Ability.stackAlternative
     (Qedh.StackCastAlternative.prowl
       { mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.black)], generic := 1 }, symbols := [] },
         life := 0 })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.scoped
       (Qedh.AbilityScope.only [Qedh.ZoneKind.graveyard])
       (Qedh.AbilityText.triggered
         (Qedh.Trigger.damage
           { dealer := Qedh.DamageObjectMatch.matching
                         (Qedh.ObjectFilter.both
                           (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                           (Qedh.ObjectFilter.either
                             (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Goblin"))
                             (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Rogue"))))
                         (Qedh.RelativePlayers.controller),
             recipient := Qedh.DamageRecipientMatch.player (Qedh.RelativePlayers.everyone),
             combat := some true }
           (Qedh.DamageGrouping.byPair))
         { targetSlots := [],
           instructions := [Qedh.Instruction.chooseBetween
                              (Qedh.SinglePlayer.controller)
                              (Qedh.Instruction.returnToHand (Qedh.ObjectSelection.source))
                              (Qedh.Instruction.nothing)],
           distinctSlots := [],
           divisionTotals := [] }
         (some (Qedh.RuleCondition.matches
            (Qedh.ObjectOperand.source)
            (Qedh.ObjectFilter.either
              (Qedh.ObjectFilter.inZone (Qedh.Zone.graveyard (Qedh.Player.one)))
              (Qedh.ObjectFilter.inZone (Qedh.Zone.graveyard (Qedh.Player.two))))))))
     none]

def cardAvenMindcensor : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flash),
   Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [(Qedh.RelativePlayers.opponents, 4)],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardAzogMoriasRuin : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.objectGroup
                           { minimum := 0, maximum := some 1 }
                           (Qedh.ObjectTargetCriterion.otherObject
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.sequence
                            (Qedh.Instruction.destroyObject
                              (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                              true)
                            (Qedh.Instruction.byPlayer
                              (Qedh.SinglePlayer.controllerOfObject
                                (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide }))
                              (Qedh.Instruction.sequence
                                (Qedh.Instruction.withAmassed
                                  (Qedh.SinglePlayer.specified (Qedh.Player.one))
                                  (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Goblin")
                                  (Qedh.NumberExpr.powerOf (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide }))
                                  (Qedh.Instruction.nothing))
                                (Qedh.Instruction.byPlayer
                                  (Qedh.SinglePlayer.controller)
                                  (Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1)
                                  (Qedh.Instruction.nothing)))
                              (Qedh.Instruction.sequence
                                (Qedh.Instruction.withAmassed
                                  (Qedh.SinglePlayer.specified (Qedh.Player.two))
                                  (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Goblin")
                                  (Qedh.NumberExpr.powerOf (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide }))
                                  (Qedh.Instruction.nothing))
                                (Qedh.Instruction.byPlayer
                                  (Qedh.SinglePlayer.controller)
                                  (Qedh.Instruction.nothing)
                                  (Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1))))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardAzusaLostButSeeking : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 2,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardBalduvianWarlord : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.oneObject (Qedh.ObjectTargetCriterion.blockingCreature)],
         instructions := [Qedh.Instruction.withSelection
                            (Qedh.ObjectSelection.blockedBy (Qedh.ObjectOperand.object { index := 0, valid := by decide }) true)
                            (Qedh.SelectionMode.all)
                            (Qedh.Instruction.sequence
                              (Qedh.Instruction.removeFromCombat
                                (Qedh.ObjectSelection.one (Qedh.ObjectOperand.object { index := 1, valid := by decide })))
                              (Qedh.Instruction.sequence
                                (Qedh.Instruction.becomeUnblocked (Qedh.ObjectSelection.bound { index := 0, valid := by decide }))
                                (Qedh.Instruction.withSelection
                                  (Qedh.ObjectSelection.attacking)
                                  (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.controller))
                                  (Qedh.Instruction.assignBlocks
                                    (Qedh.ObjectSelection.one (Qedh.ObjectOperand.object { index := 2, valid := by decide }))
                                    (Qedh.ObjectSelection.bound { index := 0, valid := by decide })))))],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.duringStep (Qedh.TurnStep.blockers)))
     none]

def cardBallLightning : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.trample),
   Qedh.Ability.keyword (Qedh.Keyword.haste),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.begins (Qedh.RelativePlayers.everyone) (Qedh.TurnBoundary.step (Qedh.TurnStep.endStep)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.sacrifice (Qedh.ObjectSelection.source) (Qedh.SinglePlayer.controller)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardBanisherPriest : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.controlledObject
                             (Qedh.RelativePlayers.opponents)
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.withResult
                            (Qedh.ObjectOperation.moveUntilLeaves
                              (Qedh.ObjectOperand.object { index := 0, valid := by decide })
                              (Qedh.MoveDestination.exile)
                              (Qedh.ObjectOperand.source)
                              none)
                            (Qedh.Instruction.nothing)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardBarbaraWright : List (Ability Text) :=
  [Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.enchantment) "Saga"),
       change := Qedh.TemporaryChange.keyword (Qedh.Keyword.readAhead),
       controllers := Qedh.RelativePlayers.controller,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardBasrisSolidarity : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.controlled (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardBattlegrowth : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardBelenonWarAnthem : List (Ability Text) :=
  [Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.hasType (Qedh.CardType.creature),
       change := Qedh.TemporaryChange.stats { power := 1, toughness := 1 },
       controllers := Qedh.RelativePlayers.controller,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardBenevolentBlessing : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flash),
   Qedh.Ability.enchant
     (Qedh.EnchantQuality.object
       (Qedh.ObjectFilter.both
         (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
       none
       none
       none),
   Qedh.Ability.linked
     { declaration := "Blessing color", acquiredAt := none }
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := true,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] }),
   Qedh.Ability.bearerGrants
     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
     (Qedh.Ability.keyword
       (Qedh.Keyword.protection
         (Qedh.ProtectionQuality.chosenColor { declaration := "Blessing color", acquiredAt := none })
         (Qedh.ProtectionAuraException.alreadyAttached (Qedh.RelativePlayers.controller))))]

def cardBirdsOfParadise : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.tapForMana
     (Qedh.Mana.colored (Qedh.Color.green))
     [Qedh.Mana.colored (Qedh.Color.white),
      Qedh.Mana.colored (Qedh.Color.blue),
      Qedh.Mana.colored (Qedh.Color.black),
      Qedh.Mana.colored (Qedh.Color.red)]]

def cardBlackcleaveCliffs : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [Qedh.ControllerCondition.controlsAtLeast
                              3
                              (Qedh.ObjectFilter.hasType (Qedh.CardType.land))] })
     none,
   Qedh.Ability.tapForMana (Qedh.Mana.colored (Qedh.Color.black)) [],
   Qedh.Ability.tapForMana (Qedh.Mana.colored (Qedh.Color.red)) []]

def cardBlizzardSpecter : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.modalTriggered
       (Qedh.Trigger.damage
         { dealer := Qedh.DamageObjectMatch.thisObject,
           recipient := Qedh.DamageRecipientMatch.player (Qedh.RelativePlayers.everyone),
           combat := some true }
         (Qedh.DamageGrouping.byRecipient))
       { first := { body := { targetSlots := [],
                              instructions := [Qedh.Instruction.withSelection
                                                 (Qedh.ObjectSelection.controlledBy
                                                   (Qedh.SinglePlayer.triggeringPlayer)
                                                   (Qedh.ObjectFilter.any)
                                                   none)
                                                 (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.triggeringPlayer))
                                                 (Qedh.Instruction.withResult
                                                   (Qedh.ObjectOperation.move
                                                     (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                                                     (Qedh.MoveDestination.ownersHand))
                                                   (Qedh.Instruction.nothing))],
                              distinctSlots := [],
                              divisionTotals := [] },
                    additionalCost := none,
                    pawprints := 1 },
         second := { body := { targetSlots := [],
                               instructions := [Qedh.Instruction.withSelection
                                                  (Qedh.ObjectSelection.cardsIn
                                                    (Qedh.PrivateZone.hand)
                                                    (Qedh.SinglePlayer.triggeringPlayer)
                                                    (Qedh.ObjectFilter.any))
                                                  (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.triggeringPlayer))
                                                  (Qedh.Instruction.discardCard
                                                    (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide }))],
                               distinctSlots := [],
                               divisionTotals := [] },
                     additionalCost := none,
                     pawprints := 1 },
         further := [],
         limit := Qedh.ModeLimit.count 1 1,
         allowRepeats := false }
       none)
     none]

def cardBloodArtist : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.dies (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.adjustLife
                            (Qedh.PlayerSelection.target { index := 0, valid := by decide })
                            (Qedh.LifeAdjustment.lose)
                            (Qedh.NumberExpr.constant 1),
                          Qedh.Instruction.adjustLife
                            (Qedh.PlayerSelection.controller)
                            (Qedh.LifeAdjustment.gain)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardBloodMoon : List (Ability Text) :=
  [Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.both
                     (Qedh.ObjectFilter.hasType (Qedh.CardType.land))
                     (Qedh.ObjectFilter.neg (Qedh.ObjectFilter.hasSupertype (Qedh.Supertype.basic))),
       change := Qedh.TemporaryChange.landTypes (Qedh.LandTypeChange.setBasic (Qedh.BasicLandType.mountain) []),
       controllers := Qedh.RelativePlayers.everyone,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardBloodScrivener : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [{ affects := Qedh.RelativePlayers.controller,
                                event := Qedh.DrawMatch.individual,
                                when_ := Qedh.DrawCondition.emptyHand,
                                instead := [Qedh.DrawInstead.draw [Qedh.DrawPlayer.drawer] 2,
                                            Qedh.DrawInstead.loseLife (Qedh.DrawPlayer.drawer) 1] }],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardBloodflowConnoisseur : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [Qedh.ZoneCost.choose
                         (Qedh.ZoneCostAction.sacrifice)
                         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.source)
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardBloodmarkMentor : List (Ability Text) :=
  [Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.both
                     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                     (Qedh.ObjectFilter.hasColor (Qedh.Color.red)),
       change := Qedh.TemporaryChange.keyword (Qedh.Keyword.firstStrike),
       controllers := Qedh.RelativePlayers.controller,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardBogWraith : List (Ability Text) :=
  [Qedh.Ability.keyword
     (Qedh.Keyword.landwalk (Qedh.FaceCriterion.hasSubtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.land) "Swamp")))]

def cardBojukaBog : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [Qedh.ControllerCondition.always] })
     none,
   Qedh.Ability.tapForMana (Qedh.Mana.colored (Qedh.Color.black)) [],
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.exileObjects
                            (Qedh.ObjectSelection.cardsIn
                              (Qedh.PrivateZone.graveyard)
                              (Qedh.SinglePlayer.target { index := 0, valid := by decide })
                              (Qedh.ObjectFilter.any))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardBoneSplinters : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [{ change := Qedh.CostAdjustment.additionalMove
                                     (Qedh.ZoneCost.choose
                                       (Qedh.ZoneCostAction.sacrifice)
                                       (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                                     false,
                         subject := Qedh.CostSubject.spell,
                         players := Qedh.RelativePlayers.everyone,
                         objects := Qedh.ObjectFilter.any,
                         sourceCondition := Qedh.ObjectFilter.any,
                         targeting := none,
                         onlySelf := true }],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.destroyTarget { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardBoomerang : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield)))],
         instructions := [Qedh.Instruction.returnToHand (Qedh.ObjectSelection.target { index := 0, valid := by decide })],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardBrainMaggot : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.relativePlayer (Qedh.RelativePlayers.opponents)],
         instructions := [Qedh.Instruction.withInspection
                            (Qedh.InspectionAccess.reveal (Qedh.SinglePlayer.target { index := 0, valid := by decide }))
                            (Qedh.ObjectSelection.hands (Qedh.PlayerSelection.target { index := 0, valid := by decide }))
                            (Qedh.Instruction.withSelection
                              (Qedh.ObjectSelection.cardsIn
                                (Qedh.PrivateZone.hand)
                                (Qedh.SinglePlayer.target { index := 1, valid := by decide })
                                (Qedh.ObjectFilter.neg (Qedh.ObjectFilter.hasType (Qedh.CardType.land))))
                              (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.controller))
                              (Qedh.Instruction.withResult
                                (Qedh.ObjectOperation.moveUntilLeaves
                                  (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                                  (Qedh.MoveDestination.exile)
                                  (Qedh.ObjectOperand.source)
                                  none)
                                (Qedh.Instruction.nothing)))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardBrindleBoar : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [Qedh.ZoneCost.source (Qedh.ZoneCostAction.sacrifice)],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.changeLife (Qedh.PlayerSelection.controller) 4],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardBurnBright : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.controlled (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := 2, toughness := 0 }))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardCanopyVista : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [Qedh.ControllerCondition.controlsAtMost
                              1
                              (Qedh.ObjectFilter.both
                                (Qedh.ObjectFilter.hasType (Qedh.CardType.land))
                                (Qedh.ObjectFilter.hasSupertype (Qedh.Supertype.basic)))] })
     none]

def cardChaliceOfTheVoid : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [{ kind := Qedh.CounterKind.named "charge",
                          count := Qedh.ObjectQuantity.announcedX,
                          placer := Qedh.EntryPlacer.controller }],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.castsEqual
         (Qedh.RelativePlayers.everyone)
         (Qedh.ObjectQuantity.manaValue)
         (Qedh.ObjectQuantity.counters (Qedh.CounterKind.named "charge")))
       { targetSlots := [],
         instructions := [Qedh.Instruction.counterSpellObject
                            (Qedh.ObjectOperand.mentioned (Qedh.AbilityMention.triggeringSpell))
                            (Qedh.MoveDestination.ownersGraveyard)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardChromaticLantern : List (Ability Text) :=
  [Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.hasType (Qedh.CardType.land),
       change := Qedh.TemporaryChange.tapForMana
                   (Qedh.Mana.colored (Qedh.Color.white))
                   [Qedh.Mana.colored (Qedh.Color.blue),
                    Qedh.Mana.colored (Qedh.Color.black),
                    Qedh.Mana.colored (Qedh.Color.red),
                    Qedh.Mana.colored (Qedh.Color.green)],
       controllers := Qedh.RelativePlayers.controller,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none,
   Qedh.Ability.tapForMana
     (Qedh.Mana.colored (Qedh.Color.white))
     [Qedh.Mana.colored (Qedh.Color.blue),
      Qedh.Mana.colored (Qedh.Color.black),
      Qedh.Mana.colored (Qedh.Color.red),
      Qedh.Mana.colored (Qedh.Color.green)]]

def cardClearAPath : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.both
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                 (Qedh.ObjectFilter.hasKeyword (Qedh.Keyword.defender)))))],
         instructions := [Qedh.Instruction.destroyTarget { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardCloudfinRaptor : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.entersControlled
         (Qedh.RelativePlayers.controller)
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.withCountersPlaced
                            (Qedh.ObjectSelection.source)
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1)
                            (Qedh.Instruction.finishEvolve { index := 0, valid := by decide })],
         distinctSlots := [],
         divisionTotals := [] }
       (some (Qedh.RuleCondition.neg
          (Qedh.RuleCondition.both
            (Qedh.RuleCondition.neg
              (Qedh.RuleCondition.greaterStat
                (Qedh.ObjectOperand.mentioned (Qedh.AbilityMention.eventSubject))
                (Qedh.ObjectOperand.source)
                (Qedh.StatAxis.power)))
            (Qedh.RuleCondition.neg
              (Qedh.RuleCondition.greaterStat
                (Qedh.ObjectOperand.mentioned (Qedh.AbilityMention.eventSubject))
                (Qedh.ObjectOperand.source)
                (Qedh.StatAxis.toughness)))))))
     none]

def cardCloudshift : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.controlledObject
                             (Qedh.RelativePlayers.controller)
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.withResult
                            (Qedh.ObjectOperation.move
                              (Qedh.ObjectOperand.object { index := 0, valid := by decide })
                              (Qedh.MoveDestination.exile))
                            (Qedh.Instruction.putOnBattlefield
                              (Qedh.ObjectOperand.result { index := 0, valid := by decide })
                              (Qedh.SinglePlayer.controller)
                              none
                              false
                              []
                              none)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardCoercion : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.relativePlayer (Qedh.RelativePlayers.opponents)],
         instructions := [Qedh.Instruction.withInspection
                            (Qedh.InspectionAccess.reveal (Qedh.SinglePlayer.target { index := 0, valid := by decide }))
                            (Qedh.ObjectSelection.cardsIn
                              (Qedh.PrivateZone.hand)
                              (Qedh.SinglePlayer.target { index := 0, valid := by decide })
                              (Qedh.ObjectFilter.any))
                            (Qedh.Instruction.withSelection
                              (Qedh.ObjectSelection.cardsIn
                                (Qedh.PrivateZone.hand)
                                (Qedh.SinglePlayer.target { index := 1, valid := by decide })
                                (Qedh.ObjectFilter.any))
                              (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.controller))
                              (Qedh.Instruction.discardCard (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })))],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardConfiscate : List (Ability Text) :=
  [Qedh.Ability.enchant
     (Qedh.EnchantQuality.object
       (Qedh.ObjectFilter.both (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield)) (Qedh.ObjectFilter.any))
       none
       none
       none),
   Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.any,
       change := Qedh.TemporaryChange.gainControl,
       controllers := Qedh.RelativePlayers.everyone,
       additional := [],
       onBearer := true,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardContagionEngine : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.controlledBy
                              (Qedh.SinglePlayer.target { index := 0, valid := by decide })
                              (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                              none)
                            (Qedh.CounterKind.powerToughness (-1) (-1))
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 4 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.proliferate (Qedh.SinglePlayer.controller),
                          Qedh.Instruction.proliferate (Qedh.SinglePlayer.controller)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardCowerInFear : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.relativePermanents
                              (Qedh.RelativePlayers.opponents)
                              (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := -1, toughness := -1 }))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardCrashThrough : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.controlled (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.keyword (Qedh.Keyword.trample)))
                            []
                            (Qedh.Duration.untilEndOfTurn),
                          Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardCrucibleOfWorlds : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [{ zone := Qedh.ZoneExpr.ofActor (Qedh.PrivateZone.graveyard),
                             players := Qedh.RelativePlayers.controller,
                             filter := Qedh.ObjectFilter.any,
                             topOnly := false,
                             onlySelf := false }],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardCrypticSpires : List (Ability Text) :=
  [Qedh.Ability.circleColors 2,
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [Qedh.ControllerCondition.always] })
     none,
   Qedh.Ability.tapForCircledColors true]

def cardCurate : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.withSurveilled
                            (Qedh.PlayerSelection.controller)
                            (Qedh.NumberExpr.constant 2)
                            (Qedh.Instruction.nothing),
                          Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardDarkRitual : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.addMana
                            (Qedh.PlayerSelection.controller)
                            [Qedh.Mana.colored (Qedh.Color.black),
                             Qedh.Mana.colored (Qedh.Color.black),
                             Qedh.Mana.colored (Qedh.Color.black)]],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardDaybreakCoronet : List (Ability Text) :=
  [Qedh.Ability.enchant
     (Qedh.EnchantQuality.object
       (Qedh.ObjectFilter.both
         (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
       none
       none
       (some (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.enchantment) "Aura")))),
   Qedh.Ability.bearerBonus (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)) { power := 3, toughness := 3 },
   Qedh.Ability.bearerGrants
     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
     (Qedh.Ability.keyword (Qedh.Keyword.firstStrike)),
   Qedh.Ability.bearerGrants
     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
     (Qedh.Ability.keyword (Qedh.Keyword.vigilance)),
   Qedh.Ability.bearerGrants
     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
     (Qedh.Ability.keyword (Qedh.Keyword.lifelink))]

def cardDeadbridgeGoliath : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.scoped
       (Qedh.AbilityScope.only [Qedh.ZoneKind.graveyard])
       (Qedh.AbilityText.activated
         { tapGroup := none,
           zoneCosts := [Qedh.ZoneCost.source (Qedh.ZoneCostAction.exileFrom (Qedh.ZoneKind.graveyard))],
           mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.green), Qedh.Mana.colored (Qedh.Color.green)],
                                 generic := 4 },
                     symbols := [] },
           tapSource := false,
           untapSource := false,
           life := 0,
           spendCounters := [],
           removeCountersFromSource := [],
           loyalty := none,
           revealCosts := [] }
         { targetSlots := [Qedh.TargetSlot.oneObject
                             (Qedh.ObjectTargetCriterion.object
                               (Qedh.ObjectFilter.both
                                 (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
           instructions := [Qedh.Instruction.putCountersBy
                              (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                              (Qedh.CounterKind.powerToughness 1 1)
                              (Qedh.NumberExpr.powerOf
                                (Qedh.ObjectOperand.mentioned
                                  (Qedh.AbilityMention.zonePayment 0 (Qedh.PaymentIdentity.before))))],
           distinctSlots := [],
           divisionTotals := [] }
         (Qedh.ActionTiming.asSorcery)))
     none]

def cardDeathbloomThallid : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfDies)
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := some "Saproling Token",
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Saproling"],
                              supertypes := [],
                              colors := [Qedh.Color.green],
                              stats := some { power := 1, toughness := 1 },
                              keywords := [] }
                            (Qedh.NumberExpr.constant 1)
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardDeathcapGlade : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [Qedh.ControllerCondition.controlsAtMost 1 (Qedh.ObjectFilter.hasType (Qedh.CardType.land))] })
     none,
   Qedh.Ability.tapForMana (Qedh.Mana.colored (Qedh.Color.black)) [],
   Qedh.Ability.tapForMana (Qedh.Mana.colored (Qedh.Color.green)) []]

def cardDefendersOfHumanity : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Astartes",
                                           Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Warrior"],
                              supertypes := [],
                              colors := [Qedh.Color.white],
                              stats := some { power := 2, toughness := 2 },
                              keywords := [Qedh.Keyword.vigilance] }
                            (Qedh.NumberExpr.announcedX)
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [Qedh.ZoneCost.source (Qedh.ZoneCostAction.exileFrom (Qedh.ZoneKind.battlefield))],
         mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.white)], generic := 2 },
                   symbols := [Qedh.ManaSymbol.variable] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Astartes",
                                           Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Warrior"],
                              supertypes := [],
                              colors := [Qedh.Color.white],
                              stats := some { power := 2, toughness := 2 },
                              keywords := [Qedh.Keyword.vigilance] }
                            (Qedh.NumberExpr.announcedX)
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.provided
         (Qedh.ActionTiming.duringTurn (Qedh.RelativePlayers.controller))
         (Qedh.ControllerCondition.controlsAtMost 0 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))))
     none]

def cardDemolish : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.either
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.artifact))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.land)))))],
         instructions := [Qedh.Instruction.destroyTarget { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardDemonToken : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.keyword (Qedh.Keyword.trample),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.begins (Qedh.RelativePlayers.controller) (Qedh.TurnBoundary.step (Qedh.TurnStep.upkeep)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.ifPaysCost
                            (Qedh.SinglePlayer.controller)
                            (Qedh.CostRequirement.mandatory)
                            (Qedh.ResolutionCost.zonePayments
                              [Qedh.ZoneCost.chooseOther
                                 (Qedh.ZoneCostAction.sacrifice)
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))])
                            (Qedh.Instruction.nothing)
                            (Qedh.Instruction.damagePlayer (Qedh.SinglePlayer.controller) 6)
                            false],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardDemonicVigor : List (Ability Text) :=
  [Qedh.Ability.enchant
     (Qedh.EnchantQuality.object
       (Qedh.ObjectFilter.both
         (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
       none
       none
       none),
   Qedh.Ability.bearerBonus (Qedh.ObjectFilter.any) { power := 1, toughness := 1 },
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.attachedPermanentLeaves
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
         (some (Qedh.ZoneKind.graveyard)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.withResult
                            (Qedh.ObjectOperation.move
                              (Qedh.ObjectOperand.mentioned (Qedh.AbilityMention.eventArrival))
                              (Qedh.MoveDestination.ownersHand))
                            (Qedh.Instruction.nothing)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardDesecratedTomb : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.leavesGraveyard
         { owner := Qedh.RelativePlayers.controller,
           card := Qedh.ObjectFilter.hasType (Qedh.CardType.creature),
           destination := none,
           grouping := Qedh.OccurrenceGrouping.oneOrMore })
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Bat"],
                              supertypes := [],
                              colors := [Qedh.Color.black],
                              stats := some { power := 1, toughness := 1 },
                              keywords := [Qedh.Keyword.flying] }
                            (Qedh.NumberExpr.constant 1)
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardDesertSandstorm : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.damageEach
                            (Qedh.ObjectSelection.permanents (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.NumberExpr.constant 1)
                            none],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardDisciplinedDuelist : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.doubleStrike),
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [{ kind := Qedh.CounterKind.shield,
                          count := Qedh.ObjectQuantity.fixed 1,
                          placer := Qedh.EntryPlacer.controller }],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardDisenchant : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.either
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.artifact))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.enchantment)))))],
         instructions := [Qedh.Instruction.destroyTarget { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardDissipate : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.stackObject (Qedh.StackFilter.spell (Qedh.ObjectFilter.any))],
         instructions := [Qedh.Instruction.counterStackObject { index := 0, valid := by decide } (Qedh.MoveDestination.exile)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardDivineVisitation : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [{ affects := Qedh.RelativePlayers.controller,
                                 matching := Qedh.FaceCriterion.hasType (Qedh.CardType.creature),
                                 change := Qedh.TokenCreationChange.substitute
                                             [{ name := none,
                                                types := [Qedh.CardType.creature],
                                                subtypes := [Qedh.Subtype.classified
                                                               (Qedh.SubtypeFamily.creature)
                                                               "Angel"],
                                                supertypes := [],
                                                colors := [Qedh.Color.white],
                                                stats := some { power := 4, toughness := 4 },
                                                keywords := [Qedh.Keyword.flying, Qedh.Keyword.vigilance] }] }],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardDragonFodder : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Goblin"],
                              supertypes := [],
                              colors := [Qedh.Color.red],
                              stats := some { power := 1, toughness := 1 },
                              keywords := [] }
                            (Qedh.NumberExpr.constant 2)
                            none],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardDragonsClaw : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.casts (Qedh.RelativePlayers.everyone) (Qedh.ObjectFilter.hasColor (Qedh.Color.red)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.chooseBetween
                            (Qedh.SinglePlayer.controller)
                            (Qedh.Instruction.changeLife (Qedh.PlayerSelection.controller) 1)
                            (Qedh.Instruction.nothing)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardDrannithMagistrate : List (Ability Text) :=
  [Qedh.Ability.named (Qedh.Cards.Text.opponentsCastFromHand) none]

def cardDreadbore : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.either
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.planeswalker)))))],
         instructions := [Qedh.Instruction.destroyTarget { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardDrudgeSkeletons : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.black)], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.regeneration (Qedh.ObjectSelection.source) (Qedh.RegenerationRule.protect)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardDryadMilitant : List (Ability Text) :=
  [Qedh.Ability.exileInsteadOfGraveyard
     { object := Qedh.ObjectFilter.both
                   (Qedh.ObjectFilter.isCard)
                   (Qedh.ObjectFilter.either
                     (Qedh.ObjectFilter.hasType (Qedh.CardType.instant))
                     (Qedh.ObjectFilter.hasType (Qedh.CardType.sorcery))),
       owner := Qedh.RelativePlayers.everyone,
       fromZone := none }]

def cardDryadSophisticate : List (Ability Text) :=
  [Qedh.Ability.keyword
     (Qedh.Keyword.landwalk (Qedh.FaceCriterion.neg (Qedh.FaceCriterion.hasSupertype (Qedh.Supertype.basic))))]

def cardEaterOfDays : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.keyword (Qedh.Keyword.trample),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [],
         instructions := [Qedh.Instruction.skipTurns (Qedh.PlayerSelection.controller) (Qedh.NumberExpr.constant 2)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardEmbalmersTools : List (Ability Text) :=
  [Qedh.Ability.text (Qedh.AbilityText.staticRules { entersPrepared := false, untapRules := [], additionalTriggers := [], handSizeChanges := [], chooseNameAsEnters := none, chooseColorAsEnters := false, counterRules := [], entersWith := [], entersWithDamage := [], sunburst := false, costRules := [{ change := Qedh.CostAdjustment.reduce (Qedh.ManaSymbol.single (Qedh.ManaComponent.generic 1)), subject := Qedh.CostSubject.activatedAbility, players := Qedh.RelativePlayers.controller, objects := Qedh.ObjectFilter.both (Qedh.ObjectFilter.either (Qedh.ObjectFilter.inZone (Qedh.Zone.graveyard (Qedh.Player.one))) (Qedh.ObjectFilter.inZone (Qedh.Zone.graveyard (Qedh.Player.two)))) (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)), sourceCondition := Qedh.ObjectFilter.any, targeting := none, onlySelf := false }], manaSpending := [], millMultipliers := [], lifeGainMultipliers := [], drawLimits := [], librarySearchLimits := [], additionalSurveilCards := 0, drawReplacements := [], tokenReplacements := [], lifeRestrictions := [], damageRules := [], damageMultipliers := [], castPermissions := [], castAsThoughFlash := [], playLandsFrom := [], additionalLandPlays := 0, prohibitions := [], entersTappedIf := [] }) none, Qedh.Ability.text (Qedh.AbilityText.activated { tapGroup := some { objects := Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Zombie"), minimumPower := none, otherThanSource := false, count := { minimum := 1, maximum := some 1 }, sharesColorWithSource := false }, zoneCosts := [], mana := { toCost := { exact := [], generic := 0 }, symbols := [] }, tapSource := false, untapSource := false, life := 0, spendCounters := [], removeCountersFromSource := [], loyalty := none, revealCosts := [] } { targetSlots := [Qedh.TargetSlot.player], instructions := [Qedh.Instruction.millCards (Qedh.PlayerSelection.target { index := 0, valid := by decide }) 1], distinctSlots := [], divisionTotals := [] } (Qedh.ActionTiming.asInstant)) none]

def cardEmberBeast : List (Ability Text) :=
  [Qedh.Ability.combatRestriction (Qedh.CombatRestriction.minimumAttackers 2),
   Qedh.Ability.combatRestriction (Qedh.CombatRestriction.minimumBlockers 2)]

def cardEtherealHaze : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.createDamageRule
                            { kind := Qedh.DamageRuleKind.prevent,
                              pattern := { dealer := Qedh.DamageObjectMatch.matching
                                                       (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                                       (Qedh.RelativePlayers.everyone),
                                           recipient := Qedh.DamageRecipientMatch.any,
                                           combat := none } }
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardExhaustion : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.relativePlayer (Qedh.RelativePlayers.opponents)],
         instructions := [Qedh.Instruction.nextUntap
                            (Qedh.SinglePlayer.target { index := 0, valid := by decide })
                            { objects := Qedh.ObjectFilter.either
                                           (Qedh.ObjectFilter.hasType (Qedh.CardType.land))
                                           (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)),
                              adjustment := Qedh.UntapAdjustment.atMost 0 }
                            none],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardExquisiteBlood : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.losesLife (Qedh.RelativePlayers.opponents))
       { targetSlots := [],
         instructions := [Qedh.Instruction.adjustLife
                            (Qedh.PlayerSelection.controller)
                            (Qedh.LifeAdjustment.gain)
                            (Qedh.NumberExpr.eventAmount)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardFanaticalFirebrand : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.haste),
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [Qedh.ZoneCost.source (Qedh.ZoneCostAction.sacrifice)],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 1],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardFangsOfKalonia : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.controlledObject
                             (Qedh.RelativePlayers.controller)
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.withCountersPlaced
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1)
                            (Qedh.Instruction.doubleCounters
                              (Qedh.CounterRecipients.permanents (Qedh.ObjectSelection.bound { index := 0, valid := by decide }))
                              (Qedh.CounterKind.powerToughness 1 1))],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardFeastOfTheVictoriousDead : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.begins (Qedh.RelativePlayers.controller) (Qedh.TurnBoundary.step (Qedh.TurnStep.endStep)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.withNumber
                            (Qedh.NumberExpr.creatureDeathsThisTurn)
                            (Qedh.Instruction.sequence
                              (Qedh.Instruction.adjustLife
                                (Qedh.PlayerSelection.controller)
                                (Qedh.LifeAdjustment.gain)
                                (Qedh.NumberExpr.bound { index := 0, valid := by decide }))
                              (Qedh.Instruction.divideAmong
                                (Qedh.SinglePlayer.controller)
                                (Qedh.DivisionAmount.exact (Qedh.NumberExpr.bound { index := 0, valid := by decide }))
                                none
                                (some (Qedh.ObjectSelection.controlled
                                   (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))
                                (Qedh.Instruction.distribute
                                  (Qedh.DistributedEffect.counters (Qedh.CounterKind.powerToughness 1 1))
                                  { index := 0, valid := by decide })
                                none))],
         distinctSlots := [],
         divisionTotals := [] }
       (some (Qedh.RuleCondition.atLeast (Qedh.NumberExpr.creatureDeathsThisTurn) (Qedh.NumberExpr.constant 1))))
     none]

def cardFieryEmancipation : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [{ sources := Qedh.DamageSources.controlledByThisController,
                                 factor := 3,
                                 sourceFilter := Qedh.ObjectFilter.any }],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardFinishingBlow : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.either
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.planeswalker)))))],
         instructions := [Qedh.Instruction.destroyTarget { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardFiremindsForesight : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.search
                            { searcher := Qedh.SinglePlayer.controller,
                              zone := Qedh.SearchZone.ofPlayer (Qedh.PrivateZone.library) (Qedh.SinglePlayer.controller),
                              quality := Qedh.SearchQuality.fixed
                                           (Qedh.SearchCriterion.matching
                                             (Qedh.ObjectFilter.both
                                               (Qedh.ObjectFilter.hasType (Qedh.CardType.instant))
                                               (Qedh.ObjectFilter.manaValue 3))),
                              quantity := Qedh.SearchQuantity.exactly 1,
                              optional := false }
                            (Qedh.Instruction.withInspection
                              (Qedh.InspectionAccess.reveal (Qedh.SinglePlayer.controller))
                              (Qedh.ObjectSelection.bound { index := 0, valid := by decide })
                              (Qedh.Instruction.withResult
                                (Qedh.ObjectOperation.move
                                  (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                                  (Qedh.MoveDestination.ownersHand))
                                (Qedh.Instruction.nothing))),
                          Qedh.Instruction.search
                            { searcher := Qedh.SinglePlayer.controller,
                              zone := Qedh.SearchZone.ofPlayer (Qedh.PrivateZone.library) (Qedh.SinglePlayer.controller),
                              quality := Qedh.SearchQuality.fixed
                                           (Qedh.SearchCriterion.matching
                                             (Qedh.ObjectFilter.both
                                               (Qedh.ObjectFilter.hasType (Qedh.CardType.instant))
                                               (Qedh.ObjectFilter.manaValue 2))),
                              quantity := Qedh.SearchQuantity.exactly 1,
                              optional := false }
                            (Qedh.Instruction.withInspection
                              (Qedh.InspectionAccess.reveal (Qedh.SinglePlayer.controller))
                              (Qedh.ObjectSelection.bound { index := 0, valid := by decide })
                              (Qedh.Instruction.withResult
                                (Qedh.ObjectOperation.move
                                  (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                                  (Qedh.MoveDestination.ownersHand))
                                (Qedh.Instruction.nothing))),
                          Qedh.Instruction.search
                            { searcher := Qedh.SinglePlayer.controller,
                              zone := Qedh.SearchZone.ofPlayer (Qedh.PrivateZone.library) (Qedh.SinglePlayer.controller),
                              quality := Qedh.SearchQuality.fixed
                                           (Qedh.SearchCriterion.matching
                                             (Qedh.ObjectFilter.both
                                               (Qedh.ObjectFilter.hasType (Qedh.CardType.instant))
                                               (Qedh.ObjectFilter.manaValue 1))),
                              quantity := Qedh.SearchQuantity.exactly 1,
                              optional := false }
                            (Qedh.Instruction.withInspection
                              (Qedh.InspectionAccess.reveal (Qedh.SinglePlayer.controller))
                              (Qedh.ObjectSelection.bound { index := 0, valid := by decide })
                              (Qedh.Instruction.withResult
                                (Qedh.ObjectOperation.move
                                  (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                                  (Qedh.MoveDestination.ownersHand))
                                (Qedh.Instruction.nothing))),
                          Qedh.Instruction.shuffleLibrary
                            (Qedh.SinglePlayer.controller)
                            (Qedh.SinglePlayer.controller)
                            (Qedh.ShuffleMethod.whole)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardFlameSpill : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.dealDamage
                            { dealer := Qedh.ObjectOperand.source,
                              recipient := Qedh.DamageDestination.target { index := 0, valid := by decide },
                              amount := Qedh.NumberExpr.constant 4 }
                            []
                            (some (Qedh.DamageDestination.player
                               (Qedh.SinglePlayer.controllerOf { index := 0, valid := by decide })))],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardFlashFoliage : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [Qedh.Prohibition.cast
                            (Qedh.CastCondition.both
                              (Qedh.CastCondition.sameObject)
                              (Qedh.CastCondition.neg
                                (Qedh.CastCondition.combatTime
                                  { during := some (Qedh.RelativePlayers.everyone),
                                    limit := some (Qedh.CombatLimit.after (Qedh.CombatPoint.blockersDeclared)) })))],
         entersTappedIf := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.attackingCreature none (some (Qedh.RelativePlayers.controller)))],
         instructions := [Qedh.Instruction.createBlockingTokens
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Saproling"],
                              supertypes := [],
                              colors := [Qedh.Color.green],
                              stats := some { power := 1, toughness := 1 },
                              keywords := [] }
                            1
                            (some (Qedh.ObjectOperand.object { index := 0, valid := by decide })),
                          Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardFlicker : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.neg (Qedh.ObjectFilter.isToken))))],
         instructions := [Qedh.Instruction.withResult
                            (Qedh.ObjectOperation.move
                              (Qedh.ObjectOperand.object { index := 0, valid := by decide })
                              (Qedh.MoveDestination.exile))
                            (Qedh.Instruction.putOnBattlefield
                              (Qedh.ObjectOperand.result { index := 0, valid := by decide })
                              (Qedh.SinglePlayer.ownerOf (Qedh.ObjectOperand.result { index := 0, valid := by decide }))
                              none
                              false
                              []
                              none)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardFlickeringWard : List (Ability Text) :=
  [Qedh.Ability.enchant
     (Qedh.EnchantQuality.object
       (Qedh.ObjectFilter.both
         (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
       none
       none
       none),
   Qedh.Ability.linked
     { declaration := "Flickering Ward", acquiredAt := none }
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := true,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] }),
   Qedh.Ability.bearerGrants
     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
     (Qedh.Ability.keyword
       (Qedh.Keyword.protection
         (Qedh.ProtectionQuality.chosenColor { declaration := "Flickering Ward", acquiredAt := none })
         (Qedh.ProtectionAuraException.grantingAura))),
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.white)], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.returnToHand (Qedh.ObjectSelection.source)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardFlowOfIdeas : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.drawCardsBy
                            (Qedh.PlayerSelection.controller)
                            (Qedh.NumberExpr.countControlled
                              (Qedh.SinglePlayer.controller)
                              (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.land) "Island")))],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardFountainOfRenewal : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.begins (Qedh.RelativePlayers.controller) (Qedh.TurnBoundary.step (Qedh.TurnStep.upkeep)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.adjustLife
                            (Qedh.PlayerSelection.controller)
                            (Qedh.LifeAdjustment.gain)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [Qedh.ZoneCost.source (Qedh.ZoneCostAction.sacrifice)],
         mana := { toCost := { exact := [], generic := 3 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardGhostfire : List (Ability Text) :=
  [Qedh.Ability.defines (Qedh.CharacteristicDefinition.colors (Qedh.DefinedSet.exactly [])) none,
   Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 3],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardGhostfireBlade : List (Ability Text) :=
  [Qedh.Ability.bearerBonus (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)) { power := 2, toughness := 2 },
   Qedh.Ability.attachmentActivation
     (Qedh.AttachmentAbility.equip (Qedh.ObjectFilter.any) false)
     { tapGroup := none,
       zoneCosts := [],
       mana := { toCost := { exact := [], generic := 3 }, symbols := [] },
       tapSource := false,
       untapSource := false,
       life := 0,
       spendCounters := [],
       removeCountersFromSource := [],
       loyalty := none,
       revealCosts := [] },
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [{ change := Qedh.CostAdjustment.reduce (Qedh.ManaSymbol.single (Qedh.ManaComponent.generic 2)),
                         subject := Qedh.CostSubject.equipAbility,
                         players := Qedh.RelativePlayers.everyone,
                         objects := Qedh.ObjectFilter.any,
                         sourceCondition := Qedh.ObjectFilter.any,
                         targeting := some (Qedh.ObjectFilter.colorless),
                         onlySelf := true }],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardGhostlyPrison : List (Ability Text) :=
  [Qedh.Ability.combatCost
     { scope := Qedh.CombatCostScope.attack
                  (Qedh.DamageObjectMatch.any)
                  (Qedh.DamageRecipientMatch.player (Qedh.RelativePlayers.controller)),
       price := { mana := { toCost := { exact := [], generic := 2 }, symbols := [] }, life := 0 },
       zoneCosts := [],
       whileSource := Qedh.ObjectFilter.any }]

def cardGiantGrowth : List (Ability Text) :=
  [Qedh.Ability.named (Qedh.Cards.Text.growth) none]

def cardGlacialRay : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 2],
         distinctSlots := [],
         divisionTotals := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.splice
       (Qedh.FaceCriterion.hasSubtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.spell) "Arcane"))
       { resources := { mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.red)], generic := 1 },
                                  symbols := [] },
                        life := 0 },
         moves := [],
         taps := [],
         reveals := [] })
     none]

def cardGlimpseOfNature : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.delay
                            (Qedh.Trigger.casts
                              (Qedh.RelativePlayers.controller)
                              (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.DelayedLifetime.thisTurn)
                            []
                            (Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1)
                            none
                            []],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardGoblinChieftain : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.haste),
   Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.both
                     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                     (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Goblin")),
       change := Qedh.TemporaryChange.stats { power := 1, toughness := 1 },
       controllers := Qedh.RelativePlayers.controller,
       additional := [Qedh.TemporaryChange.keyword (Qedh.Keyword.haste)],
       onBearer := false,
       otherThanSource := true,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardGoblinWarchief : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [{ change := Qedh.CostAdjustment.reduce (Qedh.ManaSymbol.single (Qedh.ManaComponent.generic 1)),
                         subject := Qedh.CostSubject.spell,
                         players := Qedh.RelativePlayers.everyone,
                         objects := Qedh.ObjectFilter.subtype
                                      (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Goblin"),
                         sourceCondition := Qedh.ObjectFilter.any,
                         targeting := none,
                         onlySelf := false }],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none,
   Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Goblin"),
       change := Qedh.TemporaryChange.keyword (Qedh.Keyword.haste),
       controllers := Qedh.RelativePlayers.controller,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardGratuitousViolence : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [{ sources := Qedh.DamageSources.controlledByThisController,
                                 factor := 2,
                                 sourceFilter := Qedh.ObjectFilter.hasType (Qedh.CardType.creature) }],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardGrimAffliction : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.CounterKind.powerToughness (-1) (-1))
                            (Qedh.NumberExpr.constant 1),
                          Qedh.Instruction.proliferate (Qedh.SinglePlayer.controller)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardGriselbrand : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.keyword (Qedh.Keyword.lifelink),
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 7,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 7],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardHarmsWay : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.redirectDamage
                            { dealer := Qedh.DamageObjectMatch.any,
                              recipient := Qedh.DamageRecipientMatch.either
                                             (Qedh.DamageRecipientMatch.player (Qedh.RelativePlayers.controller))
                                             (Qedh.DamageRecipientMatch.permanent
                                               (Qedh.DamageObjectMatch.matching
                                                 (Qedh.ObjectFilter.any)
                                                 (Qedh.RelativePlayers.controller))),
                              combat := none }
                            (Qedh.DamageDestination.target { index := 0, valid := by decide })
                            (some 2)
                            (Qedh.Duration.untilEndOfTurn)
                            (some (Qedh.SinglePlayer.controller))],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardHelmOfAwakening : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [{ change := Qedh.CostAdjustment.reduce (Qedh.ManaSymbol.single (Qedh.ManaComponent.generic 1)),
                         subject := Qedh.CostSubject.spell,
                         players := Qedh.RelativePlayers.everyone,
                         objects := Qedh.ObjectFilter.any,
                         sourceCondition := Qedh.ObjectFilter.any,
                         targeting := none,
                         onlySelf := false }],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardHolyStrength : List (Ability Text) :=
  [Qedh.Ability.enchant
     (Qedh.EnchantQuality.object
       (Qedh.ObjectFilter.both
         (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
         (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
       none
       none
       none),
   Qedh.Ability.bearerBonus (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)) { power := 1, toughness := 2 }]

def cardHonorOfThePure : List (Ability Text) :=
  [Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.both
                     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                     (Qedh.ObjectFilter.hasColor (Qedh.Color.white)),
       change := Qedh.TemporaryChange.stats { power := 1, toughness := 1 },
       controllers := Qedh.RelativePlayers.controller,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardHuntedGhoul : List (Ability Text) :=
  [Qedh.Ability.combatRestriction
     (Qedh.CombatRestriction.cannotBlock
       (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Human")))]

def cardHypnoticGrifter : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 3 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.connive (Qedh.ObjectSelection.source) (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardImpelledGiant : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.trample), Qedh.Ability.text (Qedh.AbilityText.activated { tapGroup := some { objects := Qedh.ObjectFilter.both (Qedh.ObjectFilter.hasColor (Qedh.Color.red)) (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)), minimumPower := none, otherThanSource := true, count := { minimum := 1, maximum := some 1 }, sharesColorWithSource := false }, zoneCosts := [], mana := { toCost := { exact := [], generic := 0 }, symbols := [] }, tapSource := false, untapSource := false, life := 0, spendCounters := [], removeCountersFromSource := [], loyalty := none, revealCosts := [] } { targetSlots := [], instructions := [Qedh.Instruction.continuous (Qedh.ObjectSelection.source) (Qedh.ResolvingChange.adjustStats (Qedh.StatDelta.plus (Qedh.NumberExpr.powerOf (Qedh.ObjectOperand.mentioned (Qedh.AbilityMention.tappedForCost 0)))) (Qedh.StatDelta.plus (Qedh.NumberExpr.constant 0))) [] (Qedh.Duration.untilEndOfTurn)], distinctSlots := [], divisionTotals := [] } (Qedh.ActionTiming.asInstant)) none]

def cardInvasionOfBelenon : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Knight"],
                              supertypes := [],
                              colors := [Qedh.Color.white, Qedh.Color.blue],
                              stats := some { power := 2, toughness := 2 },
                              keywords := [Qedh.Keyword.vigilance] }
                            (Qedh.NumberExpr.constant 1)
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardInvasionOfVryn : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [],
         instructions := [Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 3,
                          Qedh.Instruction.withSelection
                            (Qedh.ObjectSelection.hands (Qedh.PlayerSelection.controller))
                            (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.controller))
                            (Qedh.Instruction.discardCards (Qedh.ObjectSelection.bound { index := 0, valid := by decide }))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardJaceBeleren : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := some (Qedh.LoyaltySymbol.fixed 2),
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.drawCards (Qedh.PlayerSelection.eachPlayer) 1],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := some (Qedh.LoyaltySymbol.fixed (-1)),
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.drawCards (Qedh.PlayerSelection.target { index := 0, valid := by decide }) 1],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := some (Qedh.LoyaltySymbol.fixed (-10)),
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.millCards (Qedh.PlayerSelection.target { index := 0, valid := by decide }) 20],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardJaceArchitectOfThought : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := some (Qedh.LoyaltySymbol.fixed 1),
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.delay
                            (Qedh.Trigger.attacks
                              { player := Qedh.RelativePlayers.opponents,
                                creature := Qedh.DamageObjectMatch.any,
                                defender := Qedh.DamageRecipientMatch.any,
                                grouping := Qedh.AttackGrouping.perCreature,
                                alone := false })
                            (Qedh.DelayedLifetime.until
                              { point := Qedh.ExpirationPoint.begins (Qedh.TurnBoundary.turn),
                                players := Qedh.RelativePlayers.controller,
                                turn := Qedh.DurationTurn.any })
                            []
                            (Qedh.Instruction.continuous
                              (Qedh.ObjectSelection.one (Qedh.ObjectOperand.mentioned (Qedh.AbilityMention.eventSubject)))
                              (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := -1, toughness := 0 }))
                              []
                              (Qedh.Duration.untilEndOfTurn))
                            none
                            []],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardJaceMemoryAdept : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := some (Qedh.LoyaltySymbol.fixed 1),
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1,
                          Qedh.Instruction.millCards (Qedh.PlayerSelection.target { index := 0, valid := by decide }) 1],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := some (Qedh.LoyaltySymbol.fixed 0),
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.millCards (Qedh.PlayerSelection.target { index := 0, valid := by decide }) 10],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := some (Qedh.LoyaltySymbol.fixed (-7)),
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.playerGroup { minimum := 0, maximum := none }],
         instructions := [Qedh.Instruction.drawCards (Qedh.PlayerSelection.group { index := 0, valid := by decide }) 20],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardJayemdaeTome : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 4 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardJoragaInvocation : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.requireCombatThisTurn
                            (Qedh.ObjectSelection.controlled (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.CombatRequirement.beBlocked
                              (Qedh.DamageObjectMatch.thisObject)
                              (Qedh.DamageObjectMatch.any)),
                          Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.controlled (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := 3, toughness := 3 }))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardJuggernaut : List (Ability Text) :=
  [Qedh.Ability.combatRequirement
     (Qedh.CombatRequirement.attack (Qedh.DamageObjectMatch.thisObject) (Qedh.DamageRecipientMatch.any)),
   Qedh.Ability.combatRestriction
     (Qedh.CombatRestriction.cannotBeBlockedBy
       (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Wall")))]

def cardKindledFury : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := 1, toughness := 0 }))
                            [Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.keyword (Qedh.Keyword.firstStrike))]
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardLaboratoryManiac : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [{ affects := Qedh.RelativePlayers.controller,
                                event := Qedh.DrawMatch.individual,
                                when_ := Qedh.DrawCondition.emptyLibrary,
                                instead := [Qedh.DrawInstead.win (Qedh.DrawPlayer.drawer)] }],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardLavaBurst : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.createDamageRule
                            { kind := Qedh.DamageRuleKind.cannotPrevent,
                              pattern := { dealer := Qedh.DamageObjectMatch.thisObject,
                                           recipient := Qedh.DamageRecipientMatch.permanent
                                                          (Qedh.DamageObjectMatch.matching
                                                            (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                                            (Qedh.RelativePlayers.everyone)),
                                           combat := none } }
                            (Qedh.Duration.untilEndOfTurn),
                          Qedh.Instruction.createDamageRule
                            { kind := Qedh.DamageRuleKind.cannotRedirect,
                              pattern := { dealer := Qedh.DamageObjectMatch.thisObject,
                                           recipient := Qedh.DamageRecipientMatch.permanent
                                                          (Qedh.DamageObjectMatch.matching
                                                            (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                                            (Qedh.RelativePlayers.everyone)),
                                           combat := none } }
                            (Qedh.Duration.untilEndOfTurn),
                          Qedh.Instruction.dealDamage
                            { dealer := Qedh.ObjectOperand.source,
                              recipient := Qedh.DamageDestination.target { index := 0, valid := by decide },
                              amount := Qedh.NumberExpr.announcedX }
                            []
                            none],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardLavaSpike : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.damagePlayerOr (Qedh.CardType.planeswalker)],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 3],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardLedgerShredder : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.castsNth (Qedh.RelativePlayers.everyone) 2 (Qedh.ObjectFilter.any))
       { targetSlots := [],
         instructions := [Qedh.Instruction.connive (Qedh.ObjectSelection.source) (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardLilianasCaress : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.discards (Qedh.RelativePlayers.opponents) (Qedh.OccurrenceGrouping.each))
       { targetSlots := [],
         instructions := [Qedh.Instruction.adjustLife
                            (Qedh.PlayerSelection.one (Qedh.SinglePlayer.triggeringPlayer))
                            (Qedh.LifeAdjustment.lose)
                            (Qedh.NumberExpr.constant 2)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardLithoformEngine : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 2 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.stackObject
                           (Qedh.StackFilter.both
                             (Qedh.StackFilter.either (Qedh.StackFilter.activated) (Qedh.StackFilter.triggered))
                             (Qedh.StackFilter.controlledBy (Qedh.RelativePlayers.controller)))],
         instructions := [Qedh.Instruction.copyStackObject { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 3 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.stackObject
                           (Qedh.StackFilter.both
                             (Qedh.StackFilter.spell
                               (Qedh.ObjectFilter.either
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.instant))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.sorcery))))
                             (Qedh.StackFilter.controlledBy (Qedh.RelativePlayers.controller)))],
         instructions := [Qedh.Instruction.copyStackObject { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 4 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.stackObject
                           (Qedh.StackFilter.both
                             (Qedh.StackFilter.permanentSpell)
                             (Qedh.StackFilter.controlledBy (Qedh.RelativePlayers.controller)))],
         instructions := [Qedh.Instruction.copyStackObject { index := 0, valid := by decide } false],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardLostOrderOfJarkeld : List (Ability Text) :=
  [Qedh.Ability.chooseOpponentAsEnters,
   Qedh.Ability.defines
     (Qedh.CharacteristicDefinition.stats
       { power := some (Qedh.CharacteristicExpr.add
                    (Qedh.CharacteristicExpr.constant 1)
                    (Qedh.CharacteristicExpr.count
                      (Qedh.ZoneKind.battlefield)
                      (Qedh.CharacteristicDomain.controlledBy (Qedh.CharacteristicPlayer.chosen))
                      (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                      (Qedh.CharacteristicMeasure.objects))),
         toughness := some (Qedh.CharacteristicExpr.add
                        (Qedh.CharacteristicExpr.constant 1)
                        (Qedh.CharacteristicExpr.count
                          (Qedh.ZoneKind.battlefield)
                          (Qedh.CharacteristicDomain.controlledBy (Qedh.CharacteristicPlayer.chosen))
                          (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                          (Qedh.CharacteristicMeasure.objects))) })
     none]

def cardMagmaPhoenix : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfDies)
       { targetSlots := [],
         instructions := [Qedh.Instruction.damageEach
                            (Qedh.ObjectSelection.permanents (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))
                            (Qedh.NumberExpr.constant 3)
                            (some (Qedh.PlayerSelection.eachPlayer))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.scoped
       (Qedh.AbilityScope.only [Qedh.ZoneKind.graveyard])
       (Qedh.AbilityText.activated
         { tapGroup := none,
           zoneCosts := [],
           mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.red), Qedh.Mana.colored (Qedh.Color.red)],
                                 generic := 3 },
                     symbols := [] },
           tapSource := false,
           untapSource := false,
           life := 0,
           spendCounters := [],
           removeCountersFromSource := [],
           loyalty := none,
           revealCosts := [] }
         { targetSlots := [],
           instructions := [Qedh.Instruction.returnToHand (Qedh.ObjectSelection.source)],
           distinctSlots := [],
           divisionTotals := [] }
         (Qedh.ActionTiming.asInstant)))
     none]

def cardMagusOfTheMoon : List (Ability Text) :=
  [Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.both
                     (Qedh.ObjectFilter.hasType (Qedh.CardType.land))
                     (Qedh.ObjectFilter.neg (Qedh.ObjectFilter.hasSupertype (Qedh.Supertype.basic))),
       change := Qedh.TemporaryChange.landTypes (Qedh.LandTypeChange.setBasic (Qedh.BasicLandType.mountain) []),
       controllers := Qedh.RelativePlayers.everyone,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardManaFlare : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.tappedForMana (Qedh.RelativePlayers.everyone) (Qedh.ObjectFilter.hasType (Qedh.CardType.land)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.addTappedManaType],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardManaLeak : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.stackObject (Qedh.StackFilter.spell (Qedh.ObjectFilter.any))],
         instructions := [Qedh.Instruction.ifPaysCost
                            (Qedh.SinglePlayer.stackController { index := 0, valid := by decide })
                            (Qedh.CostRequirement.optional)
                            (Qedh.ResolutionCost.resources
                              { mana := { toCost := { exact := [], generic := 3 }, symbols := [] }, life := 0 }
                              (Qedh.NumberExpr.constant 0))
                            (Qedh.Instruction.nothing)
                            (Qedh.Instruction.counterStackObject
                              { index := 0, valid := by decide }
                              (Qedh.MoveDestination.ownersGraveyard))
                            false],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardManaVapors : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.nextUntap
                            (Qedh.SinglePlayer.target { index := 0, valid := by decide })
                            { objects := Qedh.ObjectFilter.hasType (Qedh.CardType.land),
                              adjustment := Qedh.UntapAdjustment.atMost 0 }
                            none],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardManabarbs : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.tappedForMana (Qedh.RelativePlayers.everyone) (Qedh.ObjectFilter.hasType (Qedh.CardType.land)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.damagePlayer (Qedh.SinglePlayer.triggeringPlayer) 1],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardMaro : List (Ability Text) :=
  [Qedh.Ability.defines
     (Qedh.CharacteristicDefinition.stats
       { power := some (Qedh.CharacteristicExpr.count
                    (Qedh.ZoneKind.hand)
                    (Qedh.CharacteristicDomain.ownedBy (Qedh.CharacteristicPlayer.controller))
                    (Qedh.ObjectFilter.isCard)
                    (Qedh.CharacteristicMeasure.objects)),
         toughness := some (Qedh.CharacteristicExpr.count
                        (Qedh.ZoneKind.hand)
                        (Qedh.CharacteristicDomain.ownedBy (Qedh.CharacteristicPlayer.controller))
                        (Qedh.ObjectFilter.isCard)
                        (Qedh.CharacteristicMeasure.objects)) })
     none]

def cardMasterThief : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.artifact))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.gainControl))
                            []
                            (Qedh.Duration.asLongAs
                              (Qedh.DurationCondition.source
                                (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                                (some (Qedh.RelativePlayers.controller))))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardMeddlingMage : List (Ability Text) :=
  [Qedh.Ability.linked
     { declaration := "Meddling Mage", acquiredAt := none }
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := some (Qedh.FaceCriterion.neg (Qedh.FaceCriterion.hasType (Qedh.CardType.land))),
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] }),
   Qedh.Ability.linked
     { declaration := "Meddling Mage", acquiredAt := none }
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [Qedh.Prohibition.cast (Qedh.CastCondition.namedBySource)],
         entersTappedIf := [] })]

def cardMemoryLapse : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.stackObject (Qedh.StackFilter.spell (Qedh.ObjectFilter.any))],
         instructions := [Qedh.Instruction.counterStackObject
                            { index := 0, valid := by decide }
                            (Qedh.MoveDestination.ownersLibrary)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardMemoryPlunder : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.inPrivateZone
                             (Qedh.PrivateZone.graveyard)
                             (Qedh.RelativePlayers.opponents)
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.isCard)
                               (Qedh.ObjectFilter.either
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.instant))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.sorcery)))))],
         instructions := [Qedh.Instruction.offerCardPlays
                            (Qedh.SinglePlayer.controller)
                            (Qedh.ObjectSelection.one (Qedh.ObjectOperand.object { index := 0, valid := by decide }))
                            (Qedh.CardPlayMode.cast (Qedh.CastFace.front))
                            (Qedh.CastPrice.withoutManaCost)
                            none
                            (Qedh.CardCastEffect.none)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardMentalMisstep : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.stackObject (Qedh.StackFilter.spell (Qedh.ObjectFilter.manaValue 1))],
         instructions := [Qedh.Instruction.counterStackObject
                            { index := 0, valid := by decide }
                            (Qedh.MoveDestination.ownersGraveyard)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardMerfolkBranchwalker : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [],
         instructions := [Qedh.Instruction.explore (Qedh.ObjectSelection.source)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardMesmericFiend : List (Ability Text) :=
  [Qedh.Ability.linked
     { declaration := "Mesmeric Fiend", acquiredAt := none }
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.relativePlayer (Qedh.RelativePlayers.opponents)],
         instructions := [Qedh.Instruction.withInspection
                            (Qedh.InspectionAccess.reveal (Qedh.SinglePlayer.target { index := 0, valid := by decide }))
                            (Qedh.ObjectSelection.hands (Qedh.PlayerSelection.target { index := 0, valid := by decide }))
                            (Qedh.Instruction.withSelection
                              (Qedh.ObjectSelection.cardsIn
                                (Qedh.PrivateZone.hand)
                                (Qedh.SinglePlayer.target { index := 1, valid := by decide })
                                (Qedh.ObjectFilter.neg (Qedh.ObjectFilter.hasType (Qedh.CardType.land))))
                              (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.controller))
                              (Qedh.Instruction.withResult
                                (Qedh.ObjectOperation.move
                                  (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                                  (Qedh.MoveDestination.exile))
                                (Qedh.Instruction.rememberArrival { index := 0, valid := by decide } (Qedh.ZoneKind.exile) 0)))],
         distinctSlots := [],
         divisionTotals := [] }
       none),
   Qedh.Ability.linked
     { declaration := "Mesmeric Fiend", acquiredAt := none }
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfLeaves none (Qedh.ObjectFilter.any))
       { targetSlots := [],
         instructions := [Qedh.Instruction.returnToHand (Qedh.ObjectSelection.linkedObjects (Qedh.ZoneKind.exile) 0)],
         distinctSlots := [],
         divisionTotals := [] }
       none)]

def cardMidnightCrusaderShuttle : List (Ability Text) :=
  [Qedh.Ability.crew 2,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.attacks
         { player := Qedh.RelativePlayers.everyone,
           creature := Qedh.DamageObjectMatch.thisObject,
           defender := Qedh.DamageRecipientMatch.any,
           grouping := Qedh.AttackGrouping.perCreature,
           alone := false })
       { targetSlots := [],
         instructions := [Qedh.Instruction.chooseBetween
                            (Qedh.SinglePlayer.defendingPlayerOf (Qedh.ObjectOperand.source))
                            (Qedh.Instruction.withSelection
                              (Qedh.ObjectSelection.controlledBy
                                (Qedh.SinglePlayer.defendingPlayerOf (Qedh.ObjectOperand.source))
                                (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                none)
                              (Qedh.SelectionMode.chooseOne
                                (Qedh.SinglePlayer.defendingPlayerOf (Qedh.ObjectOperand.source)))
                              (Qedh.Instruction.sacrifice
                                (Qedh.ObjectSelection.bound { index := 0, valid := by decide })
                                (Qedh.SinglePlayer.defendingPlayerOf (Qedh.ObjectOperand.source))))
                            (Qedh.Instruction.withSelection
                              (Qedh.ObjectSelection.controlledBy
                                (Qedh.SinglePlayer.defendingPlayerOf (Qedh.ObjectOperand.source))
                                (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                none)
                              (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.controller))
                              (Qedh.Instruction.withResult
                                (Qedh.ObjectOperation.gainControl
                                  (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                                  (Qedh.Duration.untilEndOfTurn))
                                (Qedh.Instruction.sequence
                                  (Qedh.Instruction.tapObjects
                                    (Qedh.ObjectSelection.one (Qedh.ObjectOperand.result { index := 0, valid := by decide })))
                                  (Qedh.Instruction.assignAttacker
                                    (Qedh.ObjectOperand.result { index := 0, valid := by decide })
                                    (Qedh.AttackDestination.player
                                      (Qedh.SinglePlayer.defendingPlayerOf (Qedh.ObjectOperand.source)))))))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardMindeyeDrake : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfDies)
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.withMilled
                            (Qedh.PlayerSelection.target { index := 0, valid := by decide })
                            (Qedh.NumberExpr.constant 5)
                            (Qedh.Instruction.nothing)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardMisstep : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.nextUntap
                            (Qedh.SinglePlayer.target { index := 0, valid := by decide })
                            { objects := Qedh.ObjectFilter.hasType (Qedh.CardType.creature),
                              adjustment := Qedh.UntapAdjustment.atMost 0 }
                            none],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardMoggFlunkies : List (Ability Text) :=
  [Qedh.Ability.combatRestriction (Qedh.CombatRestriction.minimumAttackers 2),
   Qedh.Ability.combatRestriction (Qedh.CombatRestriction.minimumBlockers 2)]

def cardMorbidPlunder : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.objectGroup
                           { minimum := 0, maximum := some 2 }
                           (Qedh.ObjectTargetCriterion.inPrivateZone
                             (Qedh.PrivateZone.graveyard)
                             (Qedh.RelativePlayers.controller)
                             (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))],
         instructions := [Qedh.Instruction.returnToHand (Qedh.ObjectSelection.bound { index := 0, valid := by decide })],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardNamelessInversion : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.changeling),
   Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed
                              (Qedh.TemporaryChange.typeLine
                                [Qedh.TypeLineChange.setSubtypes (Qedh.SubtypeFamily.creature) []]))
                            [Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := 3, toughness := -3 })]
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardNecrobite : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.keyword (Qedh.Keyword.deathtouch)))
                            []
                            (Qedh.Duration.untilEndOfTurn),
                          Qedh.Instruction.regeneration
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.RegenerationRule.protect)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardNecromasterDragon : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.damage
         { dealer := Qedh.DamageObjectMatch.thisObject,
           recipient := Qedh.DamageRecipientMatch.player (Qedh.RelativePlayers.everyone),
           combat := some true }
         (Qedh.DamageGrouping.byRecipient))
       { targetSlots := [],
         instructions := [Qedh.Instruction.ifPaysCost
                            (Qedh.SinglePlayer.controller)
                            (Qedh.CostRequirement.optional)
                            (Qedh.ResolutionCost.resources
                              { mana := { toCost := { exact := [], generic := 2 }, symbols := [] }, life := 0 }
                              (Qedh.NumberExpr.constant 0))
                            (Qedh.Instruction.sequence
                              (Qedh.Instruction.createTokensBy
                                (Qedh.PlayerSelection.controller)
                                { name := none,
                                  types := [Qedh.CardType.creature],
                                  subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Zombie"],
                                  supertypes := [],
                                  colors := [Qedh.Color.black],
                                  stats := some { power := 2, toughness := 2 },
                                  keywords := [] }
                                (Qedh.NumberExpr.constant 1)
                                none)
                              (Qedh.Instruction.millCards
                                (Qedh.PlayerSelection.opponentsOf (Qedh.SinglePlayer.controller))
                                2))
                            (Qedh.Instruction.nothing)
                            false],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardNicanzilCurrentConductor : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.explores
         (Qedh.RelativePlayers.controller)
         (Qedh.DamageObjectMatch.matching
           (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
           (Qedh.RelativePlayers.everyone))
         (Qedh.ExploreMatch.land))
       { targetSlots := [],
         instructions := [Qedh.Instruction.withSelection
                            (Qedh.ObjectSelection.cardsIn
                              (Qedh.PrivateZone.hand)
                              (Qedh.SinglePlayer.controller)
                              (Qedh.ObjectFilter.hasType (Qedh.CardType.land)))
                            (Qedh.SelectionMode.optionalOne (Qedh.SinglePlayer.controller))
                            (Qedh.Instruction.putOnBattlefield
                              (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                              (Qedh.SinglePlayer.controller)
                              none
                              true
                              []
                              none)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.explores
         (Qedh.RelativePlayers.controller)
         (Qedh.DamageObjectMatch.matching
           (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
           (Qedh.RelativePlayers.everyone))
         (Qedh.ExploreMatch.nonland))
       { targetSlots := [],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.source)
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardNobleStand : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.blocking
         { kinds := [Qedh.BlockEventKind.blocks],
           creature := Qedh.DamageObjectMatch.matching (Qedh.ObjectFilter.any) (Qedh.RelativePlayers.controller),
           opponent := none,
           defender := none })
       { targetSlots := [],
         instructions := [Qedh.Instruction.adjustLife
                            (Qedh.PlayerSelection.controller)
                            (Qedh.LifeAdjustment.gain)
                            (Qedh.NumberExpr.constant 2)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardNornsAnnex : List (Ability Text) :=
  [Qedh.Ability.combatCost
     { scope := Qedh.CombatCostScope.attack
                  (Qedh.DamageObjectMatch.any)
                  (Qedh.DamageRecipientMatch.player (Qedh.RelativePlayers.controller)),
       price := { mana := { toCost := { exact := [], generic := 0 },
                            symbols := [Qedh.ManaSymbol.phyrexian (Qedh.Color.white)] },
                  life := 0 },
       zoneCosts := [],
       whileSource := Qedh.ObjectFilter.any },
   Qedh.Ability.combatCost
     { scope := Qedh.CombatCostScope.attack
                  (Qedh.DamageObjectMatch.any)
                  (Qedh.DamageRecipientMatch.permanent
                    (Qedh.DamageObjectMatch.matching
                      (Qedh.ObjectFilter.hasType (Qedh.CardType.planeswalker))
                      (Qedh.RelativePlayers.controller))),
       price := { mana := { toCost := { exact := [], generic := 0 },
                            symbols := [Qedh.ManaSymbol.phyrexian (Qedh.Color.white)] },
                  life := 0 },
       zoneCosts := [],
       whileSource := Qedh.ObjectFilter.any }]

def cardObekaSplitterOfSeconds : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.menace),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.damage
         { dealer := Qedh.DamageObjectMatch.thisObject,
           recipient := Qedh.DamageRecipientMatch.player (Qedh.RelativePlayers.everyone),
           combat := some true }
         (Qedh.DamageGrouping.byRecipient))
       { targetSlots := [],
         instructions := [Qedh.Instruction.repeatPhase
                            (Qedh.SinglePlayer.controller)
                            (Qedh.ScheduledPhase.beginning (Qedh.BeginningStep.upkeep) [])
                            (Qedh.NumberExpr.eventAmount)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardOrcishConscripts : List (Ability Text) :=
  [Qedh.Ability.combatRestriction (Qedh.CombatRestriction.minimumAttackers 3),
   Qedh.Ability.combatRestriction (Qedh.CombatRestriction.minimumBlockers 3)]

def cardOrderOfTheStars : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.defender),
   Qedh.Ability.linked
     { declaration := "Order of the Stars", acquiredAt := none }
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := true,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] }),
   Qedh.Ability.keyword
     (Qedh.Keyword.protection
       (Qedh.ProtectionQuality.chosenColor { declaration := "Order of the Stars", acquiredAt := none })
       (Qedh.ProtectionAuraException.none))]

def cardOtherworldlyJourney : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.withResult
                            (Qedh.ObjectOperation.move
                              (Qedh.ObjectOperand.object { index := 0, valid := by decide })
                              (Qedh.MoveDestination.exile))
                            (Qedh.Instruction.delay
                              (Qedh.Trigger.begins
                                (Qedh.RelativePlayers.everyone)
                                (Qedh.TurnBoundary.step (Qedh.TurnStep.endStep)))
                              (Qedh.DelayedLifetime.once)
                              []
                              (Qedh.Instruction.putOnBattlefield
                                (Qedh.ObjectOperand.result { index := 0, valid := by decide })
                                (Qedh.SinglePlayer.ownerOf (Qedh.ObjectOperand.result { index := 0, valid := by decide }))
                                none
                                false
                                [Qedh.CounterKind.powerToughness 1 1]
                                none)
                              none
                              [])],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardOverloadedMageRing : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [Qedh.ZoneCost.source (Qedh.ZoneCostAction.sacrifice)],
         mana := { toCost := { exact := [], generic := 1 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.stackObject
                           (Qedh.StackFilter.both
                             (Qedh.StackFilter.spell (Qedh.ObjectFilter.any))
                             (Qedh.StackFilter.controlledBy (Qedh.RelativePlayers.controller)))],
         instructions := [Qedh.Instruction.copyStackObject { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardOvinize : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.removeAbilities))
                            [Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.setStats { power := 0, toughness := 1 })]
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardPalaceGuard : List (Ability Text) :=
  [Qedh.Ability.blockAllowance (Qedh.BlockAllowance.anyNumber)]

def cardPanglacialWurm : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.trample), Qedh.Ability.named (Qedh.Cards.Text.duringOwnSearch) none]

def cardPanharmonicon : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [{ abilitiesOf := Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield),
                                  controllers := Qedh.RelativePlayers.controller,
                                  cause := some (Qedh.Trigger.enters
                                             (Qedh.ObjectFilter.either
                                               (Qedh.ObjectFilter.hasType (Qedh.CardType.artifact))
                                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))),
                                  additional := 1 }],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardParadoxHaze : List (Ability Text) :=
  [Qedh.Ability.enchant (Qedh.EnchantQuality.player (Qedh.RelativePlayers.everyone)),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.attachedPlayerEvent (Qedh.Trigger.numberedUpkeep 1))
       { targetSlots := [],
         instructions := [Qedh.Instruction.addBeginningSteps
                            (Qedh.SinglePlayer.triggeringPlayer)
                            (Qedh.StepInsertion.afterCurrent)
                            [Qedh.BeginningStep.upkeep]],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardPlatinumAngel : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [Qedh.Prohibition.gameResult (Qedh.GameResultAction.lose) (Qedh.RelativePlayers.controller),
                          Qedh.Prohibition.gameResult (Qedh.GameResultAction.win) (Qedh.RelativePlayers.opponents)],
         entersTappedIf := [] })
     none]

def cardPreordain : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.scry (Qedh.PlayerSelection.controller) (Qedh.NumberExpr.constant 2),
                          Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardPrimalClay : List (Ability Text) :=
  [Qedh.Ability.chooseEntryForm
     { stats := { power := 3, toughness := 3 }, subtypes := [], keywords := [] }
     { stats := { power := 2, toughness := 2 }, subtypes := [], keywords := [Qedh.Keyword.flying] }
     [{ stats := { power := 1, toughness := 6 },
        subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Wall"],
        keywords := [Qedh.Keyword.defender] }]]

def cardPrizedUnicorn : List (Ability Text) :=
  [Qedh.Ability.combatRequirement
     (Qedh.CombatRequirement.block (Qedh.DamageObjectMatch.any) (Qedh.DamageObjectMatch.thisObject))]

def cardProdigalPyromancer : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 1],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardPropaganda : List (Ability Text) :=
  [Qedh.Ability.combatCost
     { scope := Qedh.CombatCostScope.attack
                  (Qedh.DamageObjectMatch.any)
                  (Qedh.DamageRecipientMatch.player (Qedh.RelativePlayers.controller)),
       price := { mana := { toCost := { exact := [], generic := 2 }, symbols := [] }, life := 0 },
       zoneCosts := [],
       whileSource := Qedh.ObjectFilter.any }]

def cardPublicExecution : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.controlledObject
                             (Qedh.RelativePlayers.opponents)
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.byPlayer
                            (Qedh.SinglePlayer.controllerOf { index := 0, valid := by decide })
                            (Qedh.Instruction.sequence
                              (Qedh.Instruction.destroyTarget { index := 0, valid := by decide } true)
                              (Qedh.Instruction.continuous
                                (Qedh.ObjectSelection.controlledBy
                                  (Qedh.SinglePlayer.specified (Qedh.Player.one))
                                  (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                  (some { index := 0, valid := by decide }))
                                (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := -2, toughness := 0 }))
                                []
                                (Qedh.Duration.untilEndOfTurn)))
                            (Qedh.Instruction.sequence
                              (Qedh.Instruction.destroyTarget { index := 0, valid := by decide } true)
                              (Qedh.Instruction.continuous
                                (Qedh.ObjectSelection.controlledBy
                                  (Qedh.SinglePlayer.specified (Qedh.Player.two))
                                  (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                  (some { index := 0, valid := by decide }))
                                (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := -2, toughness := 0 }))
                                []
                                (Qedh.Duration.untilEndOfTurn)))],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardRazorvergeThicket : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [Qedh.ControllerCondition.controlsAtLeast
                              3
                              (Qedh.ObjectFilter.hasType (Qedh.CardType.land))] })
     none,
   Qedh.Ability.tapForMana (Qedh.Mana.colored (Qedh.Color.green)) [],
   Qedh.Ability.tapForMana (Qedh.Mana.colored (Qedh.Color.white)) []]

def cardReanimate : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.inPrivateZone
                             (Qedh.PrivateZone.graveyard)
                             (Qedh.RelativePlayers.everyone)
                             (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))],
         instructions := [Qedh.Instruction.withNumber
                            (Qedh.NumberExpr.objectQuantity
                              (Qedh.ObjectOperand.object { index := 0, valid := by decide })
                              (Qedh.ObjectQuantity.manaValue))
                            (Qedh.Instruction.sequence
                              (Qedh.Instruction.putOnBattlefield
                                (Qedh.ObjectOperand.object { index := 1, valid := by decide })
                                (Qedh.SinglePlayer.controller)
                                none
                                false
                                []
                                none)
                              (Qedh.Instruction.adjustLife
                                (Qedh.PlayerSelection.controller)
                                (Qedh.LifeAdjustment.lose)
                                (Qedh.NumberExpr.bound { index := 0, valid := by decide })))],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardReassemblingSkeleton : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.black)], generic := 1 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.returnSourceToBattlefield (Qedh.ZoneKind.graveyard) true],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardRedirect : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.stackObject (Qedh.StackFilter.spell (Qedh.ObjectFilter.any))],
         instructions := [Qedh.Instruction.changeTargets { index := 0, valid := by decide } (Qedh.TargetChange.chooseNew) true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardReset : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [Qedh.Prohibition.cast
                            (Qedh.CastCondition.both
                              (Qedh.CastCondition.sameObject)
                              (Qedh.CastCondition.neg
                                (Qedh.CastCondition.afterUpkeep (Qedh.RelativePlayers.opponents))))],
         entersTappedIf := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.untapObjects
                            (Qedh.ObjectSelection.controlled (Qedh.ObjectFilter.hasType (Qedh.CardType.land)))],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardReveredElder : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 1 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.createDamageShield
                            (Qedh.DamageShieldRecipients.one (Qedh.DamageDestination.source))
                            1
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardRiteOfBelzenlok : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.chapter 1)
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Cleric"],
                              supertypes := [],
                              colors := [Qedh.Color.black],
                              stats := some { power := 0, toughness := 1 },
                              keywords := [] }
                            (Qedh.NumberExpr.constant 2)
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.chapter 2)
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Cleric"],
                              supertypes := [],
                              colors := [Qedh.Color.black],
                              stats := some { power := 0, toughness := 1 },
                              keywords := [] }
                            (Qedh.NumberExpr.constant 2)
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.chapter 3)
       { targetSlots := [],
         instructions := [Qedh.Instruction.createNamedTokens
                            (Qedh.PlayerSelection.controller)
                            (Qedh.TokenDefinition.oracleCard "Demon Token")
                            1
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardRunedHalo : List (Ability Text) :=
  [Qedh.Ability.linked
     { declaration := "Runed Halo", acquiredAt := none }
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := some (Qedh.FaceCriterion.any),
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] }),
   Qedh.Ability.protectsPlayer
     (Qedh.RelativePlayers.controller)
     (Qedh.ProtectionQuality.chosenName)
     (some { declaration := "Runed Halo", acquiredAt := none })]

def cardSafePassage : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.createDamageRule
                            { kind := Qedh.DamageRuleKind.prevent,
                              pattern := { dealer := Qedh.DamageObjectMatch.any,
                                           recipient := Qedh.DamageRecipientMatch.player
                                                          (Qedh.RelativePlayers.controller),
                                           combat := none } }
                            (Qedh.Duration.untilEndOfTurn),
                          Qedh.Instruction.createDamageRule
                            { kind := Qedh.DamageRuleKind.prevent,
                              pattern := { dealer := Qedh.DamageObjectMatch.any,
                                           recipient := Qedh.DamageRecipientMatch.permanent
                                                          (Qedh.DamageObjectMatch.matching
                                                            (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                                            (Qedh.RelativePlayers.controller)),
                                           combat := none } }
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardSeismicShudder : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.damageEach
                            (Qedh.ObjectSelection.permanents
                              (Qedh.ObjectFilter.both
                                (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                (Qedh.ObjectFilter.neg (Qedh.ObjectFilter.hasKeyword (Qedh.Keyword.flying)))))
                            (Qedh.NumberExpr.constant 1)
                            none],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardSerraAvenger : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.keyword (Qedh.Keyword.vigilance),
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [Qedh.Prohibition.cast
                            (Qedh.CastCondition.both
                              (Qedh.CastCondition.sameObject)
                              (Qedh.CastCondition.duringFirstOwnTurns 3))],
         entersTappedIf := [] })
     none]

def cardShrineOfBoundlessGrowth : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.either
         (Qedh.Trigger.begins (Qedh.RelativePlayers.controller) (Qedh.TurnBoundary.step (Qedh.TurnStep.upkeep)))
         (Qedh.Trigger.casts (Qedh.RelativePlayers.controller) (Qedh.ObjectFilter.hasColor (Qedh.Color.green))))
       { targetSlots := [],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.source)
                            (Qedh.CounterKind.named "charge")
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardSilvergillAdept : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [{ change := Qedh.CostAdjustment.revealOrPay
                                     (Qedh.RevealCost.choose
                                       (Qedh.ObjectFilter.subtype
                                         (Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Merfolk"))
                                       (Qedh.RevealQuantity.count { minimum := 1, maximum := some 1 })
                                       (Qedh.ZoneKind.hand)
                                       (Qedh.RelativePlayers.controller))
                                     { mana := { exact := [], generic := 3 }, life := 0 },
                         subject := Qedh.CostSubject.spell,
                         players := Qedh.RelativePlayers.everyone,
                         objects := Qedh.ObjectFilter.any,
                         sourceCondition := Qedh.ObjectFilter.any,
                         targeting := none,
                         onlySelf := true }],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardSlitherBlade : List (Ability Text) :=
  [Qedh.Ability.combatRestriction (Qedh.CombatRestriction.cannotBeBlocked)]

def cardSomberwaldAlpha : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.blocking
         { kinds := [Qedh.BlockEventKind.becomesBlocked],
           creature := Qedh.DamageObjectMatch.matching (Qedh.ObjectFilter.any) (Qedh.RelativePlayers.controller),
           opponent := none,
           defender := none })
       { targetSlots := [],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.one (Qedh.ObjectOperand.mentioned (Qedh.AbilityMention.eventSubject)))
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.stats { power := 1, toughness := 1 }))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.green)], generic := 1 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.controlledObject
                             (Qedh.RelativePlayers.controller)
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.keyword (Qedh.Keyword.trample)))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardSomberwaldDryad : List (Ability Text) :=
  [Qedh.Ability.keyword
     (Qedh.Keyword.landwalk (Qedh.FaceCriterion.hasSubtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.land) "Forest")))]

def cardSoulWarden : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.otherObject (Qedh.Trigger.enters (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))
       { targetSlots := [],
         instructions := [Qedh.Instruction.adjustLife
                            (Qedh.PlayerSelection.controller)
                            (Qedh.LifeAdjustment.gain)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardSoulmender : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.changeLife (Qedh.PlayerSelection.controller) 1],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardSpikewheelAcrobat : List (Ability Text) :=
  [Qedh.Ability.stackAlternative
     (Qedh.StackCastAlternative.spectacle
       { mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.red)], generic := 2 }, symbols := [] },
         life := 0 })
     none]

def cardSpiritOfTheLabyrinth : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [(Qedh.RelativePlayers.everyone, 1)],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardSporebackTroll : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [{ kind := Qedh.CounterKind.powerToughness 1 1,
                          count := Qedh.ObjectQuantity.fixed 2,
                          placer := Qedh.EntryPlacer.controller }],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.otherObject (Qedh.Trigger.enters (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))
       { targetSlots := [],
         instructions := [Qedh.Instruction.mayMoveCounters
                            (Qedh.ObjectOperand.source)
                            (Qedh.ObjectOperand.mentioned (Qedh.AbilityMention.eventSubject))
                            (Qedh.CounterSelection.kind (Qedh.CounterKind.powerToughness 1 1) (some 1))],
         distinctSlots := [],
         divisionTotals := [] }
       (some (Qedh.RuleCondition.matches
          (Qedh.ObjectOperand.source)
          (Qedh.ObjectFilter.both
            (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
            (Qedh.ObjectFilter.hasCounter (Qedh.CounterKind.powerToughness 1 1))))))
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.green)], generic := 1 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.both
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                 (Qedh.ObjectFilter.hasCounter (Qedh.CounterKind.powerToughness 1 1)))))],
         instructions := [Qedh.Instruction.regeneration
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.RegenerationRule.protect)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardStampedeSurfer : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.haste),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.attacks
         { player := Qedh.RelativePlayers.everyone,
           creature := Qedh.DamageObjectMatch.thisObject,
           defender := Qedh.DamageRecipientMatch.any,
           grouping := Qedh.AttackGrouping.perCreature,
           alone := false })
       { targetSlots := [],
         instructions := [Qedh.Instruction.createAttackingTokens
                            (Qedh.PlayerSelection.controller)
                            { name := none,
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Boar"],
                              supertypes := [],
                              colors := [Qedh.Color.green],
                              stats := some { power := 2, toughness := 2 },
                              keywords := [] }
                            1
                            (Qedh.AttackDestination.player (Qedh.SinglePlayer.opponentOf (Qedh.SinglePlayer.controller)))
                            true],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardStandstill : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.casts (Qedh.RelativePlayers.everyone) (Qedh.ObjectFilter.any))
       { targetSlots := [],
         instructions := [Qedh.Instruction.ifPaysCost
                            (Qedh.SinglePlayer.controller)
                            (Qedh.CostRequirement.mandatory)
                            (Qedh.ResolutionCost.sacrificeSource)
                            (Qedh.Instruction.drawCards
                              (Qedh.PlayerSelection.opponentsOf (Qedh.SinglePlayer.triggeringPlayer))
                              3)
                            (Qedh.Instruction.nothing)
                            false],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardSteadyProgress : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.proliferate (Qedh.SinglePlayer.controller),
                          Qedh.Instruction.drawCards (Qedh.PlayerSelection.controller) 1],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardSubtleStrike : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.modalSpell
       { first := { body := { targetSlots := [Qedh.TargetSlot.oneObject
                                                (Qedh.ObjectTargetCriterion.object
                                                  (Qedh.ObjectFilter.both
                                                    (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                                                    (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
                              instructions := [Qedh.Instruction.continuous
                                                 (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                                                 (Qedh.ResolvingChange.fixed
                                                   (Qedh.TemporaryChange.stats { power := -1, toughness := -1 }))
                                                 []
                                                 (Qedh.Duration.untilEndOfTurn)],
                              distinctSlots := [],
                              divisionTotals := [] },
                    additionalCost := none,
                    pawprints := 1 },
         second := { body := { targetSlots := [Qedh.TargetSlot.oneObject
                                                 (Qedh.ObjectTargetCriterion.object
                                                   (Qedh.ObjectFilter.both
                                                     (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                                                     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
                               instructions := [Qedh.Instruction.putCountersBy
                                                  (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                                                  (Qedh.CounterKind.powerToughness 1 1)
                                                  (Qedh.NumberExpr.constant 1)],
                               distinctSlots := [],
                               divisionTotals := [] },
                     additionalCost := none,
                     pawprints := 1 },
         further := [],
         limit := Qedh.ModeLimit.count 1 2,
         allowRepeats := false })
     none]

def cardSundialOfTheInfinite : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 1 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.endEarly (Qedh.EarlyEnd.turn)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.duringTurn (Qedh.RelativePlayers.controller)))
     none]

def cardSwitcheroo : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))),
                         Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.exchange
                            (Qedh.Exchange.control
                              (Qedh.ObjectOperand.object { index := 0, valid := by decide })
                              (Qedh.ObjectOperand.object { index := 1, valid := by decide }))],
         distinctSlots := [(⟨0, by decide⟩, ⟨1, by decide⟩)],
         divisionTotals := [] })
     none]

def cardTarmogoyf : List (Ability Text) :=
  [Qedh.Ability.defines
     (Qedh.CharacteristicDefinition.stats
       { power := some (Qedh.CharacteristicExpr.count
                    (Qedh.ZoneKind.graveyard)
                    (Qedh.CharacteristicDomain.all)
                    (Qedh.ObjectFilter.isCard)
                    (Qedh.CharacteristicMeasure.distinctCardTypes)),
         toughness := some (Qedh.CharacteristicExpr.add
                        (Qedh.CharacteristicExpr.count
                          (Qedh.ZoneKind.graveyard)
                          (Qedh.CharacteristicDomain.all)
                          (Qedh.ObjectFilter.isCard)
                          (Qedh.CharacteristicMeasure.distinctCardTypes))
                        (Qedh.CharacteristicExpr.constant 1)) })
     none]

def cardTerminate : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.destroyTarget { index := 0, valid := by decide } false],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardTerror : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.both
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                 (Qedh.ObjectFilter.neg
                                   (Qedh.ObjectFilter.either
                                     (Qedh.ObjectFilter.hasType (Qedh.CardType.artifact))
                                     (Qedh.ObjectFilter.hasColor (Qedh.Color.black)))))))],
         instructions := [Qedh.Instruction.destroyTarget { index := 0, valid := by decide } false],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardThaliaGuardianOfThraben : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.firstStrike),
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [{ change := Qedh.CostAdjustment.increase { exact := [], generic := 1 },
                         subject := Qedh.CostSubject.spell,
                         players := Qedh.RelativePlayers.everyone,
                         objects := Qedh.ObjectFilter.neg (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)),
                         sourceCondition := Qedh.ObjectFilter.any,
                         targeting := none,
                         onlySelf := false }],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardTheSkullsporeNexus : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 2 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.multiplyStats
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            [Qedh.StatAxis.power]
                            2
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardThoughtReflection : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [{ affects := Qedh.RelativePlayers.controller,
                                event := Qedh.DrawMatch.individual,
                                when_ := Qedh.DrawCondition.always,
                                instead := [Qedh.DrawInstead.draw [Qedh.DrawPlayer.drawer] 2] }],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardTidehollowSculler : List (Ability Text) :=
  [Qedh.Ability.linked
     { declaration := "Tidehollow Sculler", acquiredAt := none }
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.relativePlayer (Qedh.RelativePlayers.opponents)],
         instructions := [Qedh.Instruction.withInspection
                            (Qedh.InspectionAccess.reveal (Qedh.SinglePlayer.target { index := 0, valid := by decide }))
                            (Qedh.ObjectSelection.hands (Qedh.PlayerSelection.target { index := 0, valid := by decide }))
                            (Qedh.Instruction.withSelection
                              (Qedh.ObjectSelection.cardsIn
                                (Qedh.PrivateZone.hand)
                                (Qedh.SinglePlayer.target { index := 1, valid := by decide })
                                (Qedh.ObjectFilter.neg (Qedh.ObjectFilter.hasType (Qedh.CardType.land))))
                              (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.controller))
                              (Qedh.Instruction.withResult
                                (Qedh.ObjectOperation.move
                                  (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                                  (Qedh.MoveDestination.exile))
                                (Qedh.Instruction.rememberArrival { index := 0, valid := by decide } (Qedh.ZoneKind.exile) 0)))],
         distinctSlots := [],
         divisionTotals := [] }
       none),
   Qedh.Ability.linked
     { declaration := "Tidehollow Sculler", acquiredAt := none }
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfLeaves none (Qedh.ObjectFilter.any))
       { targetSlots := [],
         instructions := [Qedh.Instruction.returnToHand (Qedh.ObjectSelection.linkedObjects (Qedh.ZoneKind.exile) 0)],
         distinctSlots := [],
         divisionTotals := [] }
       none)]

def cardTimeStop : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.endEarly (Qedh.EarlyEnd.turn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardTimeWarp : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.player],
         instructions := [Qedh.Instruction.extraTurns (Qedh.PlayerSelection.target { index := 0, valid := by decide }) 1 0],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardTorrentOfStone : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 4],
         distinctSlots := [],
         divisionTotals := [] })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.splice
       (Qedh.FaceCriterion.hasSubtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.spell) "Arcane"))
       { resources := { mana := { toCost := { exact := [], generic := 0 }, symbols := [] }, life := 0 },
         moves := [Qedh.ZoneCost.choose
                     (Qedh.ZoneCostAction.sacrifice)
                     (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.land) "Mountain")),
                   Qedh.ZoneCost.choose
                     (Qedh.ZoneCostAction.sacrifice)
                     (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.land) "Mountain"))],
         taps := [],
         reveals := [] })
     none]

def cardTrapRunner : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.attackingCreature (some (Qedh.BlockStatus.unblocked)) none)],
         instructions := [Qedh.Instruction.becomeBlocked (Qedh.ObjectOperand.object { index := 0, valid := by decide })],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.combat
         { during := some (Qedh.RelativePlayers.everyone),
           limit := some (Qedh.CombatLimit.after (Qedh.CombatPoint.blockersDeclared)) }))
     none]

def cardTreeOfPerdition : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.defender),
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.relativePlayer (Qedh.RelativePlayers.opponents)],
         instructions := [Qedh.Instruction.exchange
                            (Qedh.Exchange.values
                              (Qedh.ExchangeValue.life (Qedh.SinglePlayer.target { index := 0, valid := by decide }))
                              (Qedh.ExchangeValue.stat (Qedh.ObjectOperand.source) (Qedh.StatAxis.toughness)))],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardTrinisphere : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [{ change := Qedh.CostAdjustment.minimumMana 3,
                         subject := Qedh.CostSubject.spell,
                         players := Qedh.RelativePlayers.everyone,
                         objects := Qedh.ObjectFilter.any,
                         sourceCondition := Qedh.ObjectFilter.neg (Qedh.ObjectFilter.tapped),
                         targeting := none,
                         onlySelf := false }],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardTurnToFrog : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed
                              (Qedh.TemporaryChange.typeLine
                                [Qedh.TypeLineChange.setSubtypes
                                   (Qedh.SubtypeFamily.creature)
                                   [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Frog"]]))
                            [Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.setColors [Qedh.Color.blue]),
                             Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.removeAbilities),
                             Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.setStats { power := 1, toughness := 1 })]
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardTwincast : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.stack))
                               (Qedh.ObjectFilter.either
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.instant))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.sorcery)))))],
         instructions := [Qedh.Instruction.copySpell { index := 0, valid := by decide } true],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardTyrantOfValakut : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.stackAlternative
     (Qedh.StackCastAlternative.surge
       { mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.red), Qedh.Mana.colored (Qedh.Color.red)],
                               generic := 3 },
                   symbols := [] },
         life := 0 })
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfEnters)
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 3],
         distinctSlots := [],
         divisionTotals := [] }
       (some (Qedh.RuleCondition.atLeast
          (Qedh.NumberExpr.objectQuantity
            (Qedh.ObjectOperand.source)
            (Qedh.ObjectQuantity.ifUsedAlternative (Qedh.StackCastKind.surge) (Qedh.ObjectQuantity.fixed 1)))
          (Qedh.NumberExpr.constant 1))))
     none]

def cardUndyingEvil : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.target { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.keyword (Qedh.Keyword.undying)))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardUnsummon : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.object
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.returnToHand (Qedh.ObjectSelection.target { index := 0, valid := by decide })],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardUntamedWilds : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [],
         instructions := [Qedh.Instruction.search
                            { searcher := Qedh.SinglePlayer.controller,
                              zone := Qedh.SearchZone.ofPlayer (Qedh.PrivateZone.library) (Qedh.SinglePlayer.controller),
                              quality := Qedh.SearchQuality.fixed
                                           (Qedh.SearchCriterion.matching
                                             (Qedh.ObjectFilter.both
                                               (Qedh.ObjectFilter.hasSupertype (Qedh.Supertype.basic))
                                               (Qedh.ObjectFilter.hasType (Qedh.CardType.land)))),
                              quantity := Qedh.SearchQuantity.exactly 1,
                              optional := false }
                            (Qedh.Instruction.putOnBattlefield
                              (Qedh.ObjectOperand.onlyMember { index := 0, valid := by decide })
                              (Qedh.SinglePlayer.controller)
                              none
                              false
                              []
                              none),
                          Qedh.Instruction.shuffleLibrary
                            (Qedh.SinglePlayer.controller)
                            (Qedh.SinglePlayer.controller)
                            (Qedh.ShuffleMethod.whole)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardUrborgTombOfYawgmoth : List (Ability Text) :=
  [Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.hasType (Qedh.CardType.land),
       change := Qedh.TemporaryChange.landTypes
                   (Qedh.LandTypeChange.add [Qedh.LandType.basic (Qedh.BasicLandType.swamp)]),
       controllers := Qedh.RelativePlayers.everyone,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := none }
     none]

def cardVedalkenMastermind : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.blue)], generic := 0 }, symbols := [] },
         tapSource := true,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.controlledObject
                             (Qedh.RelativePlayers.controller)
                             (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield)))],
         instructions := [Qedh.Instruction.returnToHand (Qedh.ObjectSelection.target { index := 0, valid := by decide })],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardVerdantForce : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.begins (Qedh.RelativePlayers.everyone) (Qedh.TurnBoundary.step (Qedh.TurnStep.upkeep)))
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokensBy
                            (Qedh.PlayerSelection.controller)
                            { name := some "Saproling Token",
                              types := [Qedh.CardType.creature],
                              subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Saproling"],
                              supertypes := [],
                              colors := [Qedh.Color.green],
                              stats := some { power := 1, toughness := 1 },
                              keywords := [] }
                            (Qedh.NumberExpr.constant 1)
                            none],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardVivienArkbowRanger : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := some (Qedh.LoyaltySymbol.fixed 1),
         revealCosts := [] }
       { targetSlots := [Qedh.TargetSlot.divided
                           { minimum := 0, maximum := some 2 }
                           (Qedh.DivisionDomain.objects
                             (Qedh.ObjectTargetCriterion.object
                               (Qedh.ObjectFilter.both
                                 (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                                 (Qedh.ObjectFilter.hasType (Qedh.CardType.creature)))))],
         instructions := [Qedh.Instruction.distribute
                            (Qedh.DistributedEffect.counters (Qedh.CounterKind.powerToughness 1 1))
                            { index := 0, valid := by decide },
                          Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.dividedObjects { index := 0, valid := by decide })
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.keyword (Qedh.Keyword.trample)))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [Qedh.NumberExpr.constant 2] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardVoidWinnower : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [Qedh.Prohibition.cast
                            (Qedh.CastCondition.both
                              (Qedh.CastCondition.neg (Qedh.CastCondition.controlledByActor (Qedh.CastObject.source)))
                              (Qedh.CastCondition.proposedSpell (Qedh.ObjectFilter.evenManaValue)))],
         entersTappedIf := [] })
     none,
   Qedh.Ability.combatRestriction
     (Qedh.CombatRestriction.forbidBlocks
       (Qedh.DamageObjectMatch.matching (Qedh.ObjectFilter.evenManaValue) (Qedh.RelativePlayers.opponents))
       (Qedh.DamageObjectMatch.any))]

def cardVoltCharge : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.damageTarget { index := 0, valid := by decide } 3,
                          Qedh.Instruction.proliferate (Qedh.SinglePlayer.controller)],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardWallOfTanglecord : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.defender),
   Qedh.Ability.text
     (Qedh.AbilityText.activated
       { tapGroup := none,
         zoneCosts := [],
         mana := { toCost := { exact := [Qedh.Mana.colored (Qedh.Color.green)], generic := 0 }, symbols := [] },
         tapSource := false,
         untapSource := false,
         life := 0,
         spendCounters := [],
         removeCountersFromSource := [],
         loyalty := none,
         revealCosts := [] }
       { targetSlots := [],
         instructions := [Qedh.Instruction.continuous
                            (Qedh.ObjectSelection.source)
                            (Qedh.ResolvingChange.fixed (Qedh.TemporaryChange.keyword (Qedh.Keyword.reach)))
                            []
                            (Qedh.Duration.untilEndOfTurn)],
         distinctSlots := [],
         divisionTotals := [] }
       (Qedh.ActionTiming.asInstant))
     none]

def cardWidespreadPanic : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.shuffles (Qedh.RelativePlayers.everyone) (Qedh.RelativePlayers.everyone) true true)
       { targetSlots := [],
         instructions := [Qedh.Instruction.withSelection
                            (Qedh.ObjectSelection.cardsIn
                              (Qedh.PrivateZone.hand)
                              (Qedh.SinglePlayer.triggeringPlayer)
                              (Qedh.ObjectFilter.any))
                            (Qedh.SelectionMode.chooseOne (Qedh.SinglePlayer.triggeringPlayer))
                            (Qedh.Instruction.putInLibrary
                              (Qedh.ObjectSelection.bound { index := 0, valid := by decide })
                              (Qedh.LibraryPosition.belowTop (Qedh.NumberExpr.constant 0)))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardWildSlash : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.spell
       { targetSlots := [Qedh.TargetSlot.anyDamageTarget],
         instructions := [Qedh.Instruction.ifCondition
                            (Qedh.RuleCondition.atLeast
                              (Qedh.NumberExpr.countControlled
                                (Qedh.SinglePlayer.controller)
                                (Qedh.ObjectFilter.both
                                  (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
                                  (Qedh.ObjectFilter.neg
                                    (Qedh.ObjectFilter.statAtMost (Qedh.StatAxis.power) (Qedh.StatView.current) 3))))
                              (Qedh.NumberExpr.constant 1))
                            (Qedh.Instruction.createDamageRule
                              { kind := Qedh.DamageRuleKind.cannotPrevent,
                                pattern := { dealer := Qedh.DamageObjectMatch.any,
                                             recipient := Qedh.DamageRecipientMatch.any,
                                             combat := none } }
                              (Qedh.Duration.untilEndOfTurn)),
                          Qedh.Instruction.damageTarget { index := 0, valid := by decide } 2],
         distinctSlots := [],
         divisionTotals := [] })
     none]

def cardWildgrowthWalker : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.explores
         (Qedh.RelativePlayers.controller)
         (Qedh.DamageObjectMatch.matching
           (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))
           (Qedh.RelativePlayers.everyone))
         (Qedh.ExploreMatch.any))
       { targetSlots := [],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.source)
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1),
                          Qedh.Instruction.changeLife (Qedh.PlayerSelection.controller) 3],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardWillowGeist : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.trample),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.leavesGraveyard
         { owner := Qedh.RelativePlayers.controller,
           card := Qedh.ObjectFilter.any,
           destination := none,
           grouping := Qedh.OccurrenceGrouping.oneOrMore })
       { targetSlots := [],
         instructions := [Qedh.Instruction.putCountersBy
                            (Qedh.ObjectSelection.source)
                            (Qedh.CounterKind.powerToughness 1 1)
                            (Qedh.NumberExpr.constant 1)],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none,
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfDies)
       { targetSlots := [],
         instructions := [Qedh.Instruction.adjustLife
                            (Qedh.PlayerSelection.controller)
                            (Qedh.LifeAdjustment.gain)
                            (Qedh.NumberExpr.powerOf (Qedh.ObjectOperand.source))],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardWindshaperPlanetar : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flash),
   Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.duringStep (Qedh.TurnStep.attackers) (Qedh.Trigger.selfEnters))
       { targetSlots := [],
         instructions := [Qedh.Instruction.reselectDefenders
                            (Qedh.SinglePlayer.controller)
                            (Qedh.ObjectSelection.permanents (Qedh.ObjectFilter.any))
                            true],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardWonder : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flying),
   Qedh.Ability.continuous
     { selector := Qedh.ObjectFilter.hasType (Qedh.CardType.creature),
       change := Qedh.TemporaryChange.keyword (Qedh.Keyword.flying),
       controllers := Qedh.RelativePlayers.controller,
       additional := [],
       onBearer := false,
       otherThanSource := false,
       sourceScope := Qedh.AbilityScope.only [Qedh.ZoneKind.graveyard],
       recipientScope := Qedh.AbilityScope.only [Qedh.ZoneKind.battlefield],
       condition := some (Qedh.DurationCondition.existsObject
                      (Qedh.ObjectFilter.both
                        (Qedh.ObjectFilter.inZone (Qedh.Zone.battlefield))
                        (Qedh.ObjectFilter.subtype (Qedh.Subtype.classified (Qedh.SubtypeFamily.land) "Island")))
                      (some (Qedh.RelativePlayers.controller))) }
     none]

def cardWurmcoilEngine : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.deathtouch),
   Qedh.Ability.keyword (Qedh.Keyword.lifelink),
   Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.selfDies)
       { targetSlots := [],
         instructions := [Qedh.Instruction.createTokenGroup
                            (Qedh.PlayerSelection.controller)
                            [{ name := none,
                               types := [Qedh.CardType.artifact, Qedh.CardType.creature],
                               subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Phyrexian",
                                            Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Wurm"],
                               supertypes := [],
                               colors := [],
                               stats := some { power := 3, toughness := 3 },
                               keywords := [Qedh.Keyword.deathtouch] },
                             { name := none,
                               types := [Qedh.CardType.artifact, Qedh.CardType.creature],
                               subtypes := [Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Phyrexian",
                                            Qedh.Subtype.classified (Qedh.SubtypeFamily.creature) "Wurm"],
                               supertypes := [],
                               colors := [],
                               stats := some { power := 3, toughness := 3 },
                               keywords := [Qedh.Keyword.lifelink] }]],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

def cardYevaNaturesHerald : List (Ability Text) :=
  [Qedh.Ability.keyword (Qedh.Keyword.flash),
   Qedh.Ability.text
     (Qedh.AbilityText.staticRules
       { entersPrepared := false,
         untapRules := [],
         additionalTriggers := [],
         handSizeChanges := [],
         chooseNameAsEnters := none,
         chooseColorAsEnters := false,
         counterRules := [],
         entersWith := [],
         entersWithDamage := [],
         sunburst := false,
         costRules := [],
         manaSpending := [],
         millMultipliers := [],
         lifeGainMultipliers := [],
         drawLimits := [],
         librarySearchLimits := [],
         additionalSurveilCards := 0,
         drawReplacements := [],
         tokenReplacements := [],
         lifeRestrictions := [],
         damageRules := [],
         damageMultipliers := [],
         castPermissions := [],
         castAsThoughFlash := [Qedh.CastCondition.both
                                 (Qedh.CastCondition.controlledByActor (Qedh.CastObject.source))
                                 (Qedh.CastCondition.proposedSpell
                                   (Qedh.ObjectFilter.both
                                     (Qedh.ObjectFilter.hasColor (Qedh.Color.green))
                                     (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         playLandsFrom := [],
         additionalLandPlays := 0,
         prohibitions := [],
         entersTappedIf := [] })
     none]

def cardYoreTillerNephilim : List (Ability Text) :=
  [Qedh.Ability.text
     (Qedh.AbilityText.triggered
       (Qedh.Trigger.attacks
         { player := Qedh.RelativePlayers.everyone,
           creature := Qedh.DamageObjectMatch.thisObject,
           defender := Qedh.DamageRecipientMatch.any,
           grouping := Qedh.AttackGrouping.perCreature,
           alone := false })
       { targetSlots := [Qedh.TargetSlot.oneObject
                           (Qedh.ObjectTargetCriterion.inPrivateZone
                             (Qedh.PrivateZone.graveyard)
                             (Qedh.RelativePlayers.controller)
                             (Qedh.ObjectFilter.both
                               (Qedh.ObjectFilter.isCard)
                               (Qedh.ObjectFilter.hasType (Qedh.CardType.creature))))],
         instructions := [Qedh.Instruction.putAttacking
                            (Qedh.ObjectOperand.object { index := 0, valid := by decide })
                            (Qedh.SinglePlayer.controller)
                            (Qedh.AttackDestination.choose)
                            true],
         distinctSlots := [],
         divisionTotals := [] }
       none)
     none]

end Qedh.Cards.Programs
