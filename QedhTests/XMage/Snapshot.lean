import Lean.Elab.Command
import Lean.Data.Json
import QedhTests.Scenario
import Qedh.Cards.Library

namespace Qedh.Tests.XMage
open Lean

private def withNullField (j : Json) (field : String) : Json :=
  if j.getObj?.isOk && !(j.getObjVal? field).isOk then j.setObjVal! field Json.null else j

private def defaultConstructorField (j : Json) (tag field : String) (value : Json) : Json := Id.run do
  let .ok args := j.getObjVal? tag | return j
  if args.getObj?.isOk && !(args.getObjVal? field).isOk then
    return j.setObjVal! tag (args.setObjVal! field value)
  return j

-- The adapter can load the complete model snapshot, including references,
-- stack entries, unresolved choices, and active continuous effects.
deriving instance FromJson, ToJson for Player, RelativePlayers, PerPlayer, Color, Mana, ManaComponent, ManaSymbol, SymbolPayment, Cost, CardType, Supertype, SubtypeFamily, Subtype, DayNight, FaceChange

private def decodeSubtype (j : Json) : Except String Subtype := fromJson? j
attribute [-instance] instFromJsonSubtype_qedhTests
instance : FromJson Subtype where
  fromJson? j := do
    if let .ok args := j.getObjVal? "named" then return Subtype.named (← args.getObjValAs? String "name")
    match j with
    | .str "plains" => return .plains | .str "island" => return .island | .str "swamp" => return .swamp
    | .str "mountain" => return .mountain | .str "forest" => return .forest
    | _ => decodeSubtype j

deriving instance FromJson, ToJson for Ref, AbilityLink, ColorChoice, TypeLineChange, FaceCriterion, ProtectionQuality,
  AttachmentOccurrence, AttachmentProtectionGrant, ProtectionAuraException,
  CardNameChoice, StickerKind, StickerMetric, StickerId, BasicLandType, LandType, Keyword, CounterKeyword, CounterKind

private def decodeCounterKind (j : Json) : Except String CounterKind := fromJson? j
attribute [-instance] instFromJsonCounterKind_qedhTests

instance : FromJson CounterKind where
  fromJson? j := match j with
    | .str "plusOne" => pure .plusOne
    | .str "minusOne" => pure .minusOne
    | _ => decodeCounterKind j

-- Preserve the original flat fixed-cost shape. Older snapshots omit the
-- symbol list, which is empty for every cost they could express.
instance : FromJson PrintedManaCost where
  fromJson? j := do
    let fixed ← fromJson? (α := Cost) j
    let symbols ← if (j.getObjVal? "symbols").isOk then j.getObjValAs? (List ManaSymbol) "symbols" else pure []
    return {toCost := fixed, symbols}
instance : ToJson PrintedManaCost where
  toJson c := (toJson c.toCost).setObjVal! "symbols" (toJson c.symbols)

deriving instance FromJson, ToJson for ResourcePrice, StackCastKind

deriving instance FromJson, ToJson for LinkKey, LinkedValue, SpellAdditionKey,
  SpellAdditionChoice, SpliceChoice, SpellAdditionCount, SpellAdditionTest, ActivationPaymentPart, CostChoices,
  ManaCostChoice, CombatCostChoice, CombatPaymentPart
private def decodeCostChoices (j : Json) : Except String CostChoices := fromJson? j
attribute [-instance] instFromJsonCostChoices_qedhTests
instance : FromJson CostChoices where
  fromJson? j := do
    let _ ← j.getObj?
    let j := if (j.getObjVal? "x").isOk then j else j.setObjVal! "x" (toJson 0)
    let j := if (j.getObjVal? "tappedForCost").isOk then j else j.setObjVal! "tappedForCost" (.arr #[])
    let j := if (j.getObjVal? "zonePayments").isOk then j else j.setObjVal! "zonePayments" (.arr #[])
    let j := if (j.getObjVal? "spellAdditions").isOk then j else j.setObjVal! "spellAdditions" (.arr #[])
    let j := if (j.getObjVal? "splices").isOk then j else j.setObjVal! "splices" (.arr #[])
    let j := if (j.getObjVal? "spellTapPayments").isOk then j else j.setObjVal! "spellTapPayments" (.arr #[])
    let j := if (j.getObjVal? "revealPayments").isOk then j else j.setObjVal! "revealPayments" (.arr #[])
    let j := if (j.getObjVal? "activationCostOrder").isOk then j else j.setObjVal! "activationCostOrder" (.arr #[])
    decodeCostChoices (if (j.getObjVal? "symbolPayments").isOk then j else j.setObjVal! "symbolPayments" (.arr #[]))

/-- Old actions stored the cost fields directly. Keep this flat wire format
and accept the new group counts when they are present. -/
instance : ToJson AnnouncementChoices where
  toJson c := ((toJson c.toCostChoices).setObjVal! "targetCounts" (toJson c.targetCounts)).setObjVal! "divisions" (toJson c.divisions)

instance : FromJson AnnouncementChoices where
  fromJson? j := do
    let costs ← fromJson? (α := CostChoices) j
    let counts ← match j.getObjVal? "targetCounts" with
      | .ok value => fromJson? value
      | .error _ => pure []
    let shares ← match j.getObjVal? "divisions" with
      | .ok value => fromJson? value
      | .error _ => pure []
    return ⟨costs,counts,shares⟩

deriving instance FromJson, ToJson for EarlyEnd, ScheduledTurn, TurnSchedule, TurnRecord, Phase, TurnStep, TurnBoundary, ExpirationPoint, DurationTurn, DurationEndpoint

-- Before extra beginning phases existed this encoding meant "your next turn".
-- New snapshots distinguish explicit beginning-phase deadlines from turn starts.
private def legacyNextTurn : DurationEndpoint := ⟨.begins (.phase .beginning), .controller, .any⟩
private def readEndpoint (j : Json) : Except String DurationEndpoint := fromJson? j
private def writeEndpoint (e : DurationEndpoint) : Json := toJson e
attribute [-instance] instFromJsonDurationEndpoint_qedhTests instToJsonDurationEndpoint_qedhTests
instance : FromJson DurationEndpoint where
  fromJson? j := do
    let e ← readEndpoint j
    return if e == legacyNextTurn && !(j.getObjVal? "phaseOnly").isOk then .yourNextTurn else e
instance : ToJson DurationEndpoint where
  toJson e := if e == legacyNextTurn then (writeEndpoint e).setObjVal! "phaseOnly" (.bool true) else writeEndpoint e

deriving instance FromJson, ToJson for BeginningStep, StepStart, StepInsertion, PhaseDirection, PhasedOut, ScheduledPhase, MiddlePhasePlan, FinishedCombat, BeginningProgress, TurnPhases, CombatPoint, CombatLimit, CombatTiming, BlockStatus, StatAxis, StatView, CounterSelection, Stats, TokenSpec, PredefinedToken, TokenDefinition, ObjectKind, PrivateZone, ResourceCost, ManaSpending, StickerTask, CostOrigin, SplitChoice, InsetKind, CastFace, CardPlayMode, CastPrice, CastWindow, Zone, ZoneKind, CastRecord, AbilityScope, StackId, ResolutionSubject, RegenerationRule, DestructionReplacement, Target, Place, ObjectFilter, DurationCondition, Duration, DurationWatch, CharacteristicPlayer, CharacteristicDomain, CharacteristicMeasure, CharacteristicExpr, StatDefinition, CastObject, ZoneExpr, ControllerCondition, ActionTiming, CastCondition,
  UntapAdjustment, UntapRule, StaticUntapRule, EntryRestriction, GameResultAction, BeamRestriction, Prohibition, EnchantQuality, TargetDescription, StackFilter, TargetChange, TargetRange, ObjectTargetCriterion, DivisionDomain, DivisionAmount, DistributedEffect, CounterHolder, TargetSlot, TargetBinding,
  LandTypeChange, TemporaryChange, ContinuousRule, Rounding,
  Door, DoorChange, UnlockedDoors, CastTiming, CardSpecialAction, SpecialAction, LandPermission

private def decodeCastRecord (j : Json) : Except String CastRecord := fromJson? j
attribute [-instance] instFromJsonCastRecord_qedhTests
instance : FromJson CastRecord where
  fromJson? j := decodeCastRecord (withNullField j "origin")

private def decodeTurnPhases (j : Json) : Except String TurnPhases := fromJson? j
attribute [-instance] instFromJsonTurnPhases_qedhTests
instance : FromJson TurnPhases where
  fromJson? j := decodeTurnPhases (withNullField (withNullField j "beginning") "upkeepsEnded")

private def decodeTurnRecord (j : Json) : Except String TurnRecord := fromJson? j
attribute [-instance] instFromJsonTurnRecord_qedhTests
instance : FromJson TurnRecord where
  fromJson? j := decodeTurnRecord (if (j.getObjVal? "skips").isOk then j
    else j.setObjVal! "skips" (toJson (PerPlayer.both (0 : Nat))))

private def decodeLandPermission (j : Json) : Except String LandPermission := fromJson? j
attribute [-instance] instFromJsonLandPermission_qedhTests
instance : FromJson LandPermission where
  fromJson? j := decodeLandPermission (if (j.getObjVal? "onlySelf").isOk then j else j.setObjVal! "onlySelf" (.bool false))


deriving instance FromJson, ToJson for TapGroupCost

private def decodeTapGroup (j : Json) : Except String TapGroupCost := fromJson? j
attribute [-instance] instFromJsonTapGroupCost_qedhTests
instance : FromJson TapGroupCost where
  fromJson? j := do
    let j := if (j.getObjVal? "count").isOk then j else j.setObjVal! "count" (toJson ({} : TargetRange))
    decodeTapGroup (if (j.getObjVal? "sharesColorWithSource").isOk then j
      else j.setObjVal! "sharesColorWithSource" (.bool false))

deriving instance FromJson, ToJson for SpellTapCost, SpellTapCause, ReturnCostKind, ZoneCostAction, ZoneCost,
  RevealQuantity, RevealCost, CostAdjustment
deriving instance FromJson, ToJson for GraveyardCast, StackCastAlternative, CastAbilityLocation, StackCastGrant, CastMethod, CastingChoice

private def decodeStackCastGrant (j : Json) : Except String StackCastGrant := fromJson? j
attribute [-instance] instFromJsonStackCastGrant_qedhTests
instance : FromJson StackCastGrant where
  fromJson? j := decodeStackCastGrant j <|> do
    let (permission, timestamp) ← fromJson? (α := GraveyardCast × Nat) j
    return .graveyard permission timestamp

private def decodeCostAdjustment (j : Json) : Except String CostAdjustment := fromJson? j
attribute [-instance] instFromJsonCostAdjustment_qedhTests
instance : FromJson CostAdjustment where
  fromJson? j := do
    if let .ok cost := j.getObjVal? "additionalZone" then
      return .additionalZone (← cost.getObjValAs? ZoneCostAction "action") (← cost.getObjValAs? ObjectFilter "objects")
    decodeCostAdjustment j

deriving instance FromJson, ToJson for ReturnedPermanent, PaidZoneChange

private def decodePaidZoneChange (j : Json) : Except String PaidZoneChange := fromJson? j
attribute [-instance] instFromJsonPaidZoneChange_qedhTests
instance : FromJson PaidZoneChange where
  fromJson? j := decodePaidZoneChange (withNullField j "returned")

deriving instance FromJson, ToJson for CostOccurrence, PaymentIdentity,
  ManaSubstitution, PaidManaSubstitution, PaidTapGroup, PaidRevealGroup, SpellPaymentPart, CostDeclaration

private def decodeDeclaredCost (j : Json) : Except String CostDeclaration := fromJson? j
attribute [-instance] instFromJsonCostDeclaration_qedhTests
instance : FromJson CostDeclaration where
  fromJson? j := do
    let j := if (j.getObjVal? "zoneChanges").isOk then j else j.setObjVal! "zoneChanges" (.arr #[])
    let j := if (j.getObjVal? "tapPayments").isOk then j else j.setObjVal! "tapPayments" (.arr #[])
    let j := if (j.getObjVal? "revealPayments").isOk then j else j.setObjVal! "revealPayments" (.arr #[])
    decodeDeclaredCost (if (j.getObjVal? "manaSubstitutions").isOk then j else j.setObjVal! "manaSubstitutions" (.arr #[]))

private def decodeTargetSlot (j : Json) : Except String TargetSlot := fromJson? j
attribute [-instance] instFromJsonTargetSlot_qedhTests
instance : FromJson TargetSlot where
  fromJson? j := do
    if j == .str "anyNumberOfPlayers" then return .anyNumberOfPlayers
    let legacy := defaultConstructorField j "attackingCreature" "attackingPlayer" .null
    if let .ok criterion := fromJson? (α := ObjectTargetCriterion) legacy then return .oneObject criterion
    decodeTargetSlot j

private def decodeContinuousRule (j : Json) : Except String ContinuousRule := fromJson? j
attribute [-instance] instFromJsonContinuousRule_qedhTests
instance : FromJson ContinuousRule where
  fromJson? j := do
    let _ ← j.getObj?
    let j := if (j.getObjVal? "otherThanSource").isOk then j else j.setObjVal! "otherThanSource" (.bool false)
    let j := if (j.getObjVal? "onBearer").isOk then j else j.setObjVal! "onBearer" (.bool false)
    let usual := toJson (AbilityScope.only [.battlefield])
    let j := if (j.getObjVal? "sourceScope").isOk then j else j.setObjVal! "sourceScope" usual
    let j := if (j.getObjVal? "recipientScope").isOk then j else j.setObjVal! "recipientScope" usual
    let j := withNullField j "condition"
    decodeContinuousRule (if (j.getObjVal? "additional").isOk then j else j.setObjVal! "additional" (.arr #[]))

deriving instance FromJson, ToJson for ContinuousSource

deriving instance FromJson, ToJson for CastPermission

private def decodeSpecial (j : Json) : Except String SpecialAction := fromJson? j
attribute [-instance] instFromJsonSpecialAction_qedhTests

instance : FromJson SpecialAction where
  fromJson? j := do
    let j := match j.getObjVal? "activate" with
      | .ok args => if (args.getObjVal? "mode").isOk then j else j.setObjVal! "activate" (args.setObjVal! "mode" (toJson 0))
      | .error _ => j
    if let .ok args := j.getObjVal? "playLand" then
      let names ← if (args.getObjVal? "names").isOk then args.getObjValAs? (List String) "names" else pure []
      let forms ← if (args.getObjVal? "forms").isOk then args.getObjValAs? (List Nat) "forms" else pure []
      let startingLore ← (withNullField args "startingLore").getObjValAs? (Option Nat) "startingLore"
      let colors ← if (args.getObjVal? "colors").isOk then args.getObjValAs? (List Color) "colors" else pure []
      return .playLand (← args.getObjValAs? Ref "card") names forms startingLore colors
    let j := defaultConstructorField j "fromAbility" "prospectiveX" (toJson (0 : Nat))
    let j := defaultConstructorField j "fromAbility" "price" (toJson ({} : ManaCostChoice))
    decodeSpecial (defaultConstructorField j "unlockDoor" "price" (toJson ({} : ManaCostChoice)))

private def decodeGrantFields (j : Json) : Except String CastPermission := fromJson? j
attribute [-instance] instFromJsonCastPermission_qedhTests

private def searchCondition : CastCondition → Bool
  | .searchingOwnLibrary => true
  | .both a b => searchCondition a || searchCondition b
  | _ => false

instance : FromJson CastPermission where
  fromJson? j := do
    if (j.getObjVal? "condition").isOk then
      let j := if (j.getObjVal? "price").isOk then j else j.setObjVal! "price" (toJson CastPrice.printed)
      return ← decodeGrantFields (if (j.getObjVal? "spending").isOk then j else j.setObjVal! "spending" (toJson ManaSpending.asProduced))
    let condition ← fromJson? j
    return {condition, timing := if searchCondition condition then .duringOwnSearch else .normal}

instance : ToJson (TargetRef slots use) where toJson r := toJson r.index

instance : FromJson (TargetRef slots use) where
  fromJson? j := do
    let index ← j.getNat?
    if h : slots[index]?.any (·.supports use) = true then return ⟨index, h⟩
    throw s!"target slot {index} does not supply a {repr use} operand"

deriving instance FromJson, ToJson for CounterCharacteristic

-- Numeric fields keep their original JSON representation; X is a separate printed symbol.
instance : ToJson StartingNumber where
  toJson | .fixed n => toJson n | .variable => .str "X"

instance : FromJson StartingNumber where
  fromJson? j := if j == .str "X" then pure .variable else StartingNumber.fixed <$> fromJson? j

instance : ToJson LoyaltySymbol where
  toJson | .fixed delta => toJson delta | .minusX => .str "-X"

instance : FromJson LoyaltySymbol where
  fromJson? j := if j == .str "-X" then pure .minusX else LoyaltySymbol.fixed <$> fromJson? j

deriving instance FromJson, ToJson for AttachmentTarget, EntryAttachment, EntryBlock, EntryAttack, TokenCombatEntry, TokenEntryPlan, EntryNameReturn, Attachment, AttachmentEvent, AttachmentAbility

private def decodeTokenPlan (j : Json) : Except String TokenEntryPlan := fromJson? j
attribute [-instance] instFromJsonTokenEntryPlan_qedhTests
instance : FromJson TokenEntryPlan where
  fromJson? j := do
    let j := withNullField j "arrivalLink"
    if (j.getObjVal? "combat").isOk then return ← decodeTokenPlan j
    let block ← fromJson? (α := Option EntryBlock) ((j.getObjVal? "blocking").toOption.getD Json.null)
    let combat := (block.map TokenCombatEntry.blocking).getD .ordinary
    decodeTokenPlan ((j.setObjVal! "combat" (toJson combat)).setObjVal! "tapped" (toJson false))

private def decodeEntryReturn (j : Json) : Except String EntryNameReturn := fromJson? j
attribute [-instance] instFromJsonEntryNameReturn_qedhTests
instance : FromJson EntryNameReturn :=
  ⟨fun j => decodeEntryReturn (defaultConstructorField j "enterWithCounters" "arrivalLink" Json.null)⟩

deriving instance FromJson, ToJson for ObjectQuantity
private def decodeQuantity (j : Json) : Except String ObjectQuantity := fromJson? j
attribute [-instance] instFromJsonObjectQuantity_qedhTests
instance : FromJson ObjectQuantity where
  fromJson? j := match j.getNat? with
    | .ok n => pure (.fixed n)
    | _ => decodeQuantity j

deriving instance FromJson, ToJson for AbilityMention, StatDelta, ResolvingChange, CounterSource, ObjectOperand

private def decodeOperand (slots : List TargetSlot) (j : Json) : Except String (ObjectOperand slots) := fromJson? j
attribute [-instance] instFromJsonObjectOperand_qedhTests

private partial def readOperand (slots : List TargetSlot) (j : Json) : Except String (ObjectOperand slots) := do
  match j with
  | .str "eventSubject" => return .eventSubject
  | .str "eventArrival" => return .eventArrival
  | .str "triggeringSpell" => return .triggeringSpell
  | .str "blockingPartner" => return .blockingPartner
  | _ =>
    if let .ok fields := j.getObjVal? "enchantingAura" then
      return .enchantingAura (← readOperand slots (← fields.getObjVal? "original"))
    decodeOperand slots j

instance : FromJson (ObjectOperand slots) := ⟨readOperand slots⟩

deriving instance FromJson, ToJson for SinglePlayer, ExchangeValue, Exchange, AttackDestination, MoveDestination, ObjectOperation, AttachmentRecipient, StickerSubject, NumberExpr, DamageDestination, DamageAssignment, PlayerSelection, ObjectSelection, CounterRecipients, SelectionMode, InspectionAccess, PileMembership, LibraryPosition, ShuffleMethod, SearchCriterion, SearchQuality, SearchQuantity, SearchZone, SearchSpec
deriving instance FromJson, ToJson for DamageShieldRecipients

private def decodePlayerSelection (j : Json) : Except String (PlayerSelection slots) := fromJson? j
attribute [-instance] instFromJsonPlayerSelection_qedhTests

instance : FromJson (PlayerSelection slots) where
  fromJson? j := do
    if j == .str "targetedPlayers" then
      let indices := (slots.zipIdx.filter fun (s, _) => s == .anyNumberOfPlayers).map Prod.snd
      let [i] := indices | throw "legacy targetedPlayers needs one declared group"
      return .group (← fromJson? (toJson i))
    decodePlayerSelection j

deriving instance FromJson, ToJson for DamageObjectMatch, DamageRecipientMatch, CombatRequirement, CombatEffect, DamagePattern,
  DamageRedirection, PreventionAmount, PreventionFollowUp, DamageRuleKind, DamageRule, DrawFollowUp, LifeAdjustment,
  CostRequirement, ResolutionCost, BoundCost

private def decodeResolutionCost (slots : List TargetSlot) (j : Json) : Except String (ResolutionCost slots) := fromJson? j
private def decodeBoundCost (j : Json) : Except String BoundCost := fromJson? j
attribute [-instance] instFromJsonResolutionCost_qedhTests instFromJsonBoundCost_qedhTests

-- Older snapshots contained a fixed price without an X operand.
instance : FromJson (ResolutionCost slots) where
  fromJson? j := decodeResolutionCost slots (defaultConstructorField j "resources" "x" (toJson (NumberExpr.constant (slots := slots) 0)))
instance : FromJson BoundCost where
  fromJson? j := decodeBoundCost (defaultConstructorField
    (defaultConstructorField j "resources" "x" (toJson (0 : Nat))) "gainLife" "repetitions" (toJson (1 : Nat)))

instance : ToJson (TargetBindings slots) where toJson b := toJson b.values

instance : FromJson (TargetBindings slots) where
  fromJson? j := do
    let values ← fromJson? j
    let some bound := TargetBindings.ofList? slots values | throw "bindings do not match the declared target slots"
    return bound

deriving instance FromJson, ToJson for RuleCondition, CardCastEffect
deriving instance FromJson, ToJson for CounterDomain, CounterChange, DamageGrouping, AttackGrouping, AttackTrigger, BlockEventKind, BlockTrigger, OccurrenceGrouping, GraveyardDepartureTrigger, ZoneArrivalTrigger, TargetOccurrence, ExploreReveal, ExploreMatch, ExploreEvent, ConniveEvent, PendingConnive, AmassAction, AmassEvent, ProliferateEvent, Trigger, DelayedLifetime

private def readLegacyInstruction (slots : List TargetSlot)
    (read : Json → Except String (Instruction slots)) (tag : String) (fields : Json) :
    Except String (Instruction slots) := do
  match tag with
  | "offerCastFromExile" =>
    return .offerCastFromExile (← fields.getObjValAs? _ "who") (← fields.getObjValAs? _ "card")
      (← fields.getObjValAs? _ "face") (← fields.getObjValAs? _ "price")
  | "exchangeLife" =>
    return .exchangeLife (← fields.getObjValAs? _ "left") (← fields.getObjValAs? _ "right")
  | "continuousEffect" =>
    return .continuousEffect (← fields.getObjValAs? _ "objects") (← fields.getObjValAs? _ "change")
      (← fields.getObjValAs? _ "additional") (← fields.getObjValAs? _ "duration")
  | "untilEndOfTurn" =>
    return .untilEndOfTurn (← fields.getObjValAs? _ "objects") (← fields.getObjValAs? _ "change")
  | "ifPaysMana" =>
    return .ifPaysMana (← fields.getObjValAs? _ "who") (← fields.getObjValAs? _ "cost")
      (← read (← fields.getObjVal? "ifPaid")) (← read (← fields.getObjVal? "ifDeclined"))
  | "modifyTargetUntilEndOfTurn" =>
    return .modifyTargetUntilEndOfTurn
      (← fields.getObjValAs? _ "slot") (← fields.getObjValAs? _ "delta")
  | "createTokens" =>
    return .createTokens (← fields.getObjValAs? _ "who") (← fields.getObjValAs? _ "spec")
      (← fields.getObjValAs? _ "amount") (← fromJson? ((fields.getObjVal? "linkChannel").toOption.getD Json.null))
  | "putCounters" =>
    return .putCounters (← fields.getObjValAs? _ "objects")
      (← fields.getObjValAs? _ "kind") (← fields.getObjValAs? _ "count")
  | _ => throw s!"unknown instruction {tag}"

/- The instruction index is supplied by its enclosing ability or binder. Store
only the constructor and its fields, preserving the original tagged JSON format.
The standard indexed-inductive derivation includes the index as a wire field. -/
private def normalizeInstructionFields (tag : String) (fields : Json) : Json :=
  let fields := if ["putOnBattlefield","createNamedTokens","createTokens"].contains tag && !(fields.getObjVal? "linkChannel").isOk then
    fields.setObjVal! "linkChannel" Json.null else fields
  let fields := if tag == "offerCardPlays" && !(fields.getObjVal? "castEffect").isOk then
    fields.setObjVal! "castEffect" (toJson CardCastEffect.none) else fields
  let fields := if tag == "destroyTarget" && !(fields.getObjVal? "allowRegeneration").isOk then
    fields.setObjVal! "allowRegeneration" (.bool true) else fields
  let fields := if tag == "delay" && !(fields.getObjVal? "divisionTotals").isOk then
    fields.setObjVal! "divisionTotals" (.arr #[]) else fields
  let fields := if tag == "ifPaysCost" && !(fields.getObjVal? "observePayment").isOk then
    fields.setObjVal! "observePayment" (.bool false) else fields
  if ["counterStackObject", "counterTargetingObject", "counterTargetSpell", "counterSpellObject"].contains tag &&
      !(fields.getObjVal? "destination").isOk then
    fields.setObjVal! "destination" (toJson MoveDestination.ownersGraveyard)
  else if tag == "sacrifice" && !(fields.getObjVal? "byPlayer").isOk then
    fields.setObjVal! "byPlayer" (toJson (SinglePlayer.controller (slots := [])))
  else if tag == "putOnBattlefield" && !(fields.getObjVal? "counters").isOk then
    fields.setObjVal! "counters" (.arr #[]) else fields

open Lean.Elab.Command Lean.Meta Lean.Parser.Term in
run_cmd do
  let mut writers : Array (TSyntax ``matchAlt) := #[]
  let mut readers : Array (TSyntax ``matchAlt) := #[]
  let write := mkIdent `writeInstruction
  let read := mkIdent `readInstruction
  let fields := mkIdent `fields
  for ctorName in (← getConstInfoInduct ``Instruction).ctors do
    let ctor := mkIdent ctorName
    let tag := Syntax.mkStrLit ctorName.getString!
    let info ← getConstInfoCtor ctorName
    let (writer,reader) ← liftTermElabM do forallTelescopeReducing info.type fun xs _ => do
      let mut args := #[]
      let mut output := #[]
      let mut input := #[]
      for x in xs[1:] do -- The first implicit argument is the scope.
        let decl ← x.fvarId!.getDecl
        let key := Syntax.mkStrLit decl.userName.getString!
        let arg := mkIdent (← mkFreshUserName `arg)
        args := args.push arg
        let recursive := decl.type.isAppOf ``Instruction
        let value ← if recursive then `($write $arg) else `(toJson $arg)
        output := output.push (← `(($key, $value)))
        input := input.push (← if recursive then `((← $read _ (← ($fields).getObjVal? $key)))
                               else `((← ($fields).getObjValAs? _ $key)))
      let encoded ← if args.isEmpty then `(Json.str $tag) else `(Json.mkObj [($tag, Json.mkObj [$[$output],*])])
      return (← `(matchAltExpr| | $ctor:ident $args:ident* => $encoded),
              ← `(matchAltExpr| | $tag => do return $ctor:ident $input:term*))
    writers := writers.push writer
    readers := readers.push reader
  let scope := mkIdent `slots
  let unknown := mkIdent `unknownTag
  readers := readers.push (← `(matchAltExpr| | $unknown => readLegacyInstruction $scope ($read $scope) $unknown $fields))
  elabCommand (← `(private def $write:ident {slots : List TargetSlot} (op : Instruction slots) : Json :=
    match op with $writers:matchAlt*))
  elabCommand (← `(private partial def $read:ident ($scope : List TargetSlot) (j : Json) : Except String (Instruction $scope) := do
    let (tag,$fields) ← match j with
      | .str name => pure (name, Json.null)
      | .obj obj => match obj.toList with
        | [(name, data)] => pure (name, data)
        | _ => throw "expected a single instruction"
      | _ => throw "expected a tagged instruction"
    let $fields := normalizeInstructionFields tag $fields
    (match tag with $readers:matchAlt*)))

instance : ToJson (Instruction slots) := ⟨writeInstruction⟩
instance : FromJson (Instruction slots) := ⟨readInstruction slots⟩

private instance : ToJson (Fin n) where toJson i := toJson i.val
private instance : FromJson (Fin n) where
  fromJson? j := do
    let i ← j.getNat?
    if h : i < n then return ⟨i,h⟩
    throw s!"target occurrence {i} exceeds the {n} declared slots"

deriving instance FromJson, ToJson for AbilityBody

private def decodeBodyFields (j : Json) : Except String AbilityBody := fromJson? j
attribute [-instance] instFromJsonAbilityBody_qedhTests

instance : FromJson AbilityBody where
  fromJson? j := do
    let _ ← j.getObj?
    let j := if (j.getObjVal? "divisionTotals").isOk then j else j.setObjVal! "divisionTotals" (.arr #[])
    decodeBodyFields (if (j.getObjVal? "distinctSlots").isOk then j else j.setObjVal! "distinctSlots" (.arr #[]))

deriving instance FromJson, ToJson for CounterRuleAction, CounterRule, EntryPlacer, EntryCounters, EntryDamageQuantity, DamageEntryCounters, HandSizeChange, DamageSources, DamageMultiplier,
  DrawMatch, DrawCondition, DrawPlayer, DrawInstead, DrawReplacement, TokenCreationChange, TokenReplacement,
  LifeRestriction, CostSubject, CostRule

deriving instance FromJson, ToJson for ActivationCost, TriggerIncrease, StaticRules

private def decodeStaticFields (j : Json) : Except String StaticRules := fromJson? j
attribute [-instance] instFromJsonStaticRules_qedhTests

instance : FromJson StaticRules where
  fromJson? j := do
    let _ ← j.getObj?
    let j := if (j.getObjVal? "entersPrepared").isOk then j else j.setObjVal! "entersPrepared" (.bool false)
    let j := if (j.getObjVal? "sunburst").isOk then j else j.setObjVal! "sunburst" (.bool false)
    let j := if (j.getObjVal? "castAsThoughFlash").isOk then j else j.setObjVal! "castAsThoughFlash" (.arr #[])
    let j := if (j.getObjVal? "untapRules").isOk then j else j.setObjVal! "untapRules" (.arr #[])
    let j := if (j.getObjVal? "handSizeChanges").isOk then j else j.setObjVal! "handSizeChanges" (.arr #[])
    let j := if (j.getObjVal? "additionalTriggers").isOk then j else j.setObjVal! "additionalTriggers" (.arr #[])
    let j := if (j.getObjVal? "chooseNameAsEnters").isOk then j else j.setObjVal! "chooseNameAsEnters" Json.null
    let j := if (j.getObjVal? "chooseColorAsEnters").isOk then j else j.setObjVal! "chooseColorAsEnters" (.bool false)
    let j := if (j.getObjVal? "entersWith").isOk then j else j.setObjVal! "entersWith" (.arr #[])
    let j := if (j.getObjVal? "entersWithDamage").isOk then j else j.setObjVal! "entersWithDamage" (.arr #[])
    let j := if (j.getObjVal? "counterRules").isOk then j else j.setObjVal! "counterRules" (.arr #[])
    let j := if (j.getObjVal? "librarySearchLimits").isOk then j else j.setObjVal! "librarySearchLimits" (.arr #[])
    let j := if (j.getObjVal? "additionalSurveilCards").isOk then j else j.setObjVal! "additionalSurveilCards" (toJson (0 : Nat))
    let j := if (j.getObjVal? "drawLimits").isOk then j else j.setObjVal! "drawLimits" (.arr #[])
    let j := if (j.getObjVal? "drawReplacements").isOk then j else j.setObjVal! "drawReplacements" (.arr #[])
    let j := if (j.getObjVal? "tokenReplacements").isOk then j else j.setObjVal! "tokenReplacements" (.arr #[])
    let j := if (j.getObjVal? "damageRules").isOk then j else j.setObjVal! "damageRules" (.arr #[])
    let j := if (j.getObjVal? "millMultipliers").isOk then j else j.setObjVal! "millMultipliers" (.arr #[])
    let j := if (j.getObjVal? "lifeGainMultipliers").isOk then j else j.setObjVal! "lifeGainMultipliers" (.arr #[])
    let j := if (j.getObjVal? "playLandsFrom").isOk then j else j.setObjVal! "playLandsFrom" (.arr #[])
    let j := if (j.getObjVal? "costRules").isOk then j else j.setObjVal! "costRules" (.arr #[])
    let j := if (j.getObjVal? "manaSpending").isOk then j else j.setObjVal! "manaSpending" (.arr #[])
    decodeStaticFields (if (j.getObjVal? "additionalLandPlays").isOk then j else j.setObjVal! "additionalLandPlays" (toJson 0))

private def decodeActivationCost (j : Json) : Except String ActivationCost := fromJson? j
attribute [-instance] instFromJsonActivationCost_qedhTests
instance : FromJson ActivationCost where
  fromJson? j := do
    let j := if (j.getObjVal? "removeCountersFromSource").isOk then j
      else j.setObjVal! "removeCountersFromSource" (.arr #[])
    let j := if (j.getObjVal? "revealCosts").isOk then j else j.setObjVal! "revealCosts" (.arr #[])
    if (j.getObjVal? "zoneCosts").isOk then return ← decodeActivationCost j
    let sacrifice ← j.getObjValAs? Bool "sacrificeSource" <|> pure false
    let costs : List ZoneCost := if sacrifice then [.source .sacrifice] else []
    decodeActivationCost (j.setObjVal! "zoneCosts" (toJson costs))

deriving instance FromJson, ToJson for SpellAdditionPrice

private def decodeSpellAdditionPrice (j : Json) : Except String SpellAdditionPrice := fromJson? j
attribute [-instance] instFromJsonSpellAdditionPrice_qedhTests
instance : FromJson SpellAdditionPrice where
  fromJson? j := do
    let j := if (j.getObjVal? "taps").isOk then j else j.setObjVal! "taps" (.arr #[])
    decodeSpellAdditionPrice (if (j.getObjVal? "reveals").isOk then j else j.setObjVal! "reveals" (.arr #[]))

deriving instance FromJson, ToJson for SpellMode, ModeLimit, ModalAbility, EntryForm, SpellAddition, AbilityText

private def decodeAbilityTextFields (j : Json) : Except String AbilityText := fromJson? j
attribute [-instance] instFromJsonAbilityText_qedhTests

/-- Older declarations omit the timing restriction, including inside a zone scope. -/
private partial def decodeAbilityText (j : Json) : Except String AbilityText := do
  if let .ok args := j.getObjVal? "scoped" then
    return .scoped (← args.getObjValAs? AbilityScope "scope") (← decodeAbilityText (← args.getObjVal? "text"))
  if let .ok args := j.getObjVal? "activated" then
    if !(args.getObjVal? "timing").isOk then
      return ← decodeAbilityTextFields (j.setObjVal! "activated" (args.setObjVal! "timing" (toJson ActionTiming.asInstant)))
  let j := defaultConstructorField j "triggered" "interveningIf" .null
  decodeAbilityTextFields (defaultConstructorField j "modalTriggered" "interveningIf" .null)

instance : FromJson AbilityText := ⟨decodeAbilityText⟩

deriving instance FromJson, ToJson for OpeningAbility, CopyLimit, BlockAllowance, CombatRestriction, CombatCostScope, CombatCostRule
private def decodeCombatCostRule (j : Json) : Except String CombatCostRule := fromJson? j
attribute [-instance] instFromJsonCombatCostRule_qedhTests
instance : FromJson CombatCostRule where
  fromJson? j := decodeCombatCostRule (if (j.getObjVal? "zoneCosts").isOk then j else j.setObjVal! "zoneCosts" (.arr #[]))

deriving instance FromJson, ToJson for DefinedSet, DefiningKeyword, CharacteristicDefinition, ZoneMovePattern, Ability

private def decodeAbilityFields [FromJson α] (j : Json) : Except String (Ability α) := fromJson? j
attribute [-instance] instFromJsonAbility_qedhTests

private partial def readAbility [FromJson α] (j : Json) : Except String (Ability α) := do
    if let .ok args := j.getObjVal? "defineStats" then
      return .defineStats (← args.getObjValAs? StatDefinition "formula") (← args.getObjValAs? (Option Nat) "grantedAt")
    if let .ok args := j.getObjVal? "bearerGrants" then
      return .bearerGrants (← args.getObjValAs? ObjectFilter "host") (← readAbility (← args.getObjVal? "granted"))
    if let .ok args := j.getObjVal? "tapForMana" then
      if !(args.getObjVal? "otherOutputs").isOk then
        return .tapForMana (← args.getObjValAs? Mana "m")
    decodeAbilityFields (defaultConstructorField (defaultConstructorField j "text" "grantedAt" .null)
      "named" "grantedAt" .null)

instance [FromJson α] : FromJson (Ability α) := ⟨readAbility⟩

deriving instance FromJson, ToJson for StickerText, Sticker, StickerSheet, PlacedSticker, Face, TokenNameRequest

private def decodeTokenName (j : Json) : Except String TokenNameRequest := fromJson? j
attribute [-instance] instFromJsonTokenNameRequest_qedhTests
instance : FromJson TokenNameRequest := ⟨fun j => decodeTokenName (withNullField j "link")⟩

private def decodeFaceFields [FromJson α] (j : Json) : Except String (Face α) := fromJson? j
attribute [-instance] instFromJsonFace_qedhTests

instance [FromJson α] : FromJson (Face α) where
  fromJson? j := do
    let _ ← j.getObj?
    let supplied := [("additionalNames", Json.arr #[]), ("colorIndicator", Json.arr #[]), ("separateCostGlyphs", Json.null),
      ("starred",Json.arr #[]), ("rulesManaSymbols",Json.arr #[]), ("circledColors",Json.arr #[]),
      ("handModifier", Json.null), ("lifeModifier", Json.null)].foldl (fun v (key,value) =>
      if (v.getObjVal? key).isOk then v else v.setObjVal! key value) j
    let face : Face α ← decodeFaceFields supplied
    let some raw := (j.getObjValAs? (Array Json) "subtypes").toOption | return face
    -- An old unqualified spelling such as Spacecraft needs the face's card type.
    let subs := (raw.toList.zip face.subtypes).map fun (entry, decoded) => Id.run do
      if let .ok args := entry.getObjVal? "named" then
        if let .ok spelling := args.getObjValAs? String "name" then
          return (face.typeLine.subtype? spelling).getD decoded
      return decoded
    return {face with subtypes := subs}

deriving instance FromJson, ToJson for InsetFace, SplicedText, Card

private def decodeCardFields [FromJson α] (j : Json) : Except String (Card α) := fromJson? j
attribute [-instance] instFromJsonCard_qedhTests

/-- Before spell copies were modeled, saved objects used a token flag. -/
def upgradeCardKind (j : Json) : Except String Json := do
  let .ok flag := j.getObjVal? "isToken" | return j
  let token ← flag.getBool?
  if (j.getObjVal? "kind").isOk then throw "snapshot specifies both kind and isToken"
  let fields := (← j.getObj?).toList.filter (·.1 != "isToken")
  return Json.mkObj (("kind", toJson (if token then ObjectKind.token else .card)) :: fields)

def upgradeAttachment (j : Json) : Except String Json := do
  let .ok raw := j.getObjVal? "attachedTo" | return j
  if (j.getObjVal? "attachment").isOk then throw "snapshot specifies both attachment formats"
  let old ← fromJson? (α := Option Ref) raw
  let fields := (← j.getObj?).toList.filter (·.1 != "attachedTo")
  return Json.mkObj (("attachment",toJson (old.map fun r => Attachment.mk (.object r) false)) :: fields)

instance [FromJson α] : FromJson (Card α) where
  fromJson? j := do
    let j := if (j.getObjVal? "controlAcquired").isOk then j else
      j.setObjVal! "controlAcquired" (toJson (PerPlayer.both (none : Option Nat)))
    let j := if (j.getObjVal? "linkedCardNames").isOk then j else j.setObjVal! "linkedCardNames" (.arr #[])
    let j := if (j.getObjVal? "arrivalLinks").isOk then j else j.setObjVal! "arrivalLinks" (.arr #[])
    let j ← upgradeAttachment (← upgradeCardKind j)
    let j := if (j.getObjVal? "castRecord").isOk then j else j.setObjVal! "castRecord" Json.null
    let j := withNullField j "stackCastGrant"
    let j := withNullField j "discardedOn"
    let j := withNullField (withNullField j "splitRight") "splitCast"
    let j := ["inset", "castInset", "adventuredFor", "preparedSpell", "preparedFrom", "phasedOut"].foldl withNullField j
    let j := withNullField (withNullField j "startingLore") "enteredBattlefieldOn"
    let j := if (j.getObjVal? "unlockedDoors").isOk then j else
      j.setObjVal! "unlockedDoors" (toJson ({} : UnlockedDoors))
    let j := if (j.getObjVal? "proposedAdditions").isOk then j else j.setObjVal! "proposedAdditions" (.arr #[])
    let j := if (j.getObjVal? "splices").isOk then j else j.setObjVal! "splices" (.arr #[])
    let j := if (j.getObjVal? "entryForms").isOk then j else j.setObjVal! "entryForms" (.arr #[])
    let j := if (j.getObjVal? "backFaceUp").isOk then j else j.setObjVal! "backFaceUp" Json.null
    let j := withNullField j "transformingBack"
    let j := if (j.getObjVal? "faceChanges").isOk then j else j.setObjVal! "faceChanges" (toJson (0 : Nat))
    let j := if (j.getObjVal? "protector").isOk then j else j.setObjVal! "protector" Json.null
    let j := if (j.getObjVal? "chosenPlayer").isOk then j else j.setObjVal! "chosenPlayer" Json.null
    let j := if (j.getObjVal? "chosenSubtypes").isOk then j else j.setObjVal! "chosenSubtypes" (.arr #[])
    let j := if (j.getObjVal? "chosenModes").isOk then j else j.setObjVal! "chosenModes" (.arr #[])
    let j := if (j.getObjVal? "divisions").isOk then j else j.setObjVal! "divisions" (.arr #[])
    let j := if (j.getObjVal? "targetCounts").isOk then j else j.setObjVal! "targetCounts" (.arr #[])
    let j := if (j.getObjVal? "announcedX").isOk then j else j.setObjVal! "announcedX" (toJson 0)
    let j := if (j.getObjVal? "chosenCardNames").isOk then j else j.setObjVal! "chosenCardNames" (.arr #[])
    let j := if (j.getObjVal? "chosenColors").isOk then j else j.setObjVal! "chosenColors" (.arr #[])
    let j := if (j.getObjVal? "stickers").isOk then j else j.setObjVal! "stickers" (.arr #[])
    let j := if (j.getObjVal? "counterStamps").isOk then j else j.setObjVal! "counterStamps" (.arr #[])
    let j := if (j.getObjVal? "objectTimestamp").isOk then j else j.setObjVal! "objectTimestamp" (toJson 0)
    let j := if (j.getObjVal? "attachmentTimestamp").isOk then j else j.setObjVal! "attachmentTimestamp" (toJson 0)
    let j := if (j.getObjVal? "regeneration").isOk then j else j.setObjVal! "regeneration" (.arr #[])
    let j := if (j.getObjVal? "combatEffects").isOk then j else j.setObjVal! "combatEffects" (.arr #[])
    decodeCardFields (if (j.getObjVal? "manaSpentToCast").isOk then j else j.setObjVal! "manaSpentToCast" (.arr #[]))

deriving instance FromJson, ToJson for CardNameUse, EntryFormUse, EntryNumberUse, AttachmentChoiceUse

/-- Older snapshots carried only an attachment request while staging a token. -/
private def withTokenPlan (fields : Json) (oldField : String) : Json := Id.run do
  if !fields.getObj?.isOk || (fields.getObjVal? "plan").isOk then return fields
  let old := (fields.getObjVal? oldField).toOption.getD Json.null
  let attachment := if old == Json.null then toJson EntryAttachment.choose else old
  return fields.setObjVal! "plan" (Json.mkObj [("attachment", attachment), ("blocking", Json.null)])

private def upgradeTokenEntry (j : Json) (oldField := "attachment") : Json := Id.run do
  let .ok args := j.getObjVal? "tokens" | return j
  return j.setObjVal! "tokens" (withTokenPlan args oldField)

private def readNameUse [FromJson α] (j : Json) : Except String (CardNameUse α) := fromJson? j
private def readFormUse [FromJson α] (j : Json) : Except String (EntryFormUse α) := fromJson? j
private def readAttachmentUse [FromJson α] (j : Json) : Except String (AttachmentChoiceUse α) := fromJson? j
private def readEntryNumberUse [FromJson α] (j : Json) : Except String (EntryNumberUse α) := fromJson? j
attribute [-instance] instFromJsonCardNameUse_qedhTests instFromJsonEntryFormUse_qedhTests instFromJsonAttachmentChoiceUse_qedhTests instFromJsonEntryNumberUse_qedhTests
instance [FromJson α] : FromJson (CardNameUse α) := ⟨fun j => readNameUse (defaultConstructorField (upgradeTokenEntry j) "tokens" "link" Json.null)⟩
instance [FromJson α] : FromJson (EntryFormUse α) := ⟨fun j => readFormUse (upgradeTokenEntry j)⟩
instance [FromJson α] : FromJson (AttachmentChoiceUse α) :=
  ⟨fun j => readAttachmentUse (defaultConstructorField
    (defaultConstructorField (upgradeTokenEntry j "request") "card" "startingLore" .null) "card" "colors" (.arr #[]))⟩
instance [FromJson α] : FromJson (EntryNumberUse α) :=
  ⟨fun j => readEntryNumberUse (defaultConstructorField j "card" "colors" (.arr #[]))⟩

deriving instance FromJson, ToJson for RoomFaces, Values

private def decodeValues [FromJson α] (j : Json) : Except String (Values α) := fromJson? j
attribute [-instance] instFromJsonValues_qedhTests
instance [FromJson α] : FromJson (Values α) := ⟨fun j => decodeValues (withNullField (withNullField j "room") "inset")⟩

deriving instance FromJson, ToJson for Object

private def decodeObjectFields [FromJson α] (j : Json) : Except String (Object α) := fromJson? j
attribute [-instance] instFromJsonObject_qedhTests

instance [FromJson α] : FromJson (Object α) where
  fromJson? j := decodeObjectFields (if (j.getObjVal? "basePT").isOk then j else j.setObjVal! "basePT" Json.null)

deriving instance FromJson, ToJson for Layer, Modification, Attack, DeclaredAttacks, Block, AssignedBlock, BlockEvent, Hit, DamageReceipt, DamagePreventionReceipt,
  Window, Outcome, LifeLossCause, CounterReceipt, ChapterAdvance, ShuffleEvent, SpellOrAbilityInfo, CounteredSpell, CardDeparture, ZoneChange, DiscardCause, RoomDoorEvent, GameEvent

private def decodeDeclaredAttacks (j : Json) : Except String DeclaredAttacks := fromJson? j
attribute [-instance] instFromJsonDeclaredAttacks_qedhTests

instance : FromJson DeclaredAttacks where
  fromJson? j := decodeDeclaredAttacks (if (j.getObjVal? "required").isOk then j else j.setObjVal! "required" (.arr #[]))

private def decodeGameEvent (j : Json) : Except String GameEvent := fromJson? j
attribute [-instance] instFromJsonGameEvent_qedhTests
instance : FromJson GameEvent where
  fromJson? j := do
    let j := defaultConstructorField j "stepBegan" "start" (toJson StepStart.ordinary)
    let j := defaultConstructorField j "stepBegan" "priorUpkeeps" (toJson 0)
    let j := defaultConstructorField j "cardsDiscarded" "cause" (toJson DiscardCause.ordinary)
    decodeGameEvent (defaultConstructorField j "spellCast" "prior" (toJson (PerPlayer.both (0 : Nat))))

deriving instance FromJson, ToJson for StateTriggerOccurrence, AbilityOrigin

private def decodeOrigin [FromJson α] (j : Json) : Except String (AbilityOrigin α) := fromJson? j
attribute [-instance] instFromJsonAbilityOrigin_qedhTests
instance [FromJson α] : FromJson (AbilityOrigin α) where
  fromJson? j := do
    if let .ok a := j.getObjVal? "activation" then
      return .activation (← a.getObjValAs? ActivationCost "cost") (← fromJson? ((a.getObjVal? "mode").toOption.getD (toJson 0)))
    decodeOrigin (defaultConstructorField
      (defaultConstructorField j "trigger" "interveningIf" .null) "stateTrigger" "interveningIf" .null)

deriving instance FromJson, ToJson for AbilityProgram, EnchantingAura, DelayedOrigin, DelayedAbility

private def withInheritedX (j : Json) : Json :=
  if (j.getObjVal? "inheritedX").isOk then j else j.setObjVal! "inheritedX" (toJson 0)

private def decodeDelayed [FromJson α] (j : Json) : Except String (DelayedAbility α) := fromJson? j
attribute [-instance] instFromJsonDelayedAbility_qedhTests
instance [FromJson α] : FromJson (DelayedAbility α) := ⟨fun j => decodeDelayed (withInheritedX (withNullField j "link"))⟩

deriving instance FromJson, ToJson for SpellCopySource

private def readSpellCopySource [FromJson α] (j : Json) : Except String (SpellCopySource α) := fromJson? j
attribute [-instance] instFromJsonSpellCopySource_qedhTests
instance [FromJson α] : FromJson (SpellCopySource α) :=
  ⟨fun j => readSpellCopySource (withNullField (withNullField j "room") "inset")⟩

deriving instance FromJson, ToJson for AbilityInstance

private def decodeInstance [FromJson α] (j : Json) : Except String (AbilityInstance α) := fromJson? j
attribute [-instance] instFromJsonAbilityInstance_qedhTests
instance [FromJson α] : FromJson (AbilityInstance α) where
  fromJson? j := do
    let j := withInheritedX (withNullField (withNullField j "link") "departedSpell")
    let j := if (j.getObjVal? "sourceFaceChanges").isOk then j else j.setObjVal! "sourceFaceChanges" (toJson (0 : Nat))
    let j := if (j.getObjVal? "copied").isOk then j else j.setObjVal! "copied" (.bool false)
    let j := if (j.getObjVal? "divisions").isOk then j else j.setObjVal! "divisions" (.arr #[])
    let j := if (j.getObjVal? "targetCounts").isOk then j else j.setObjVal! "targetCounts" (.arr #[])
    let j := if (j.getObjVal? "delayed").isOk then j else j.setObjVal! "delayed" Json.null
    let j ← if (j.getObjVal? "program").isOk then pure j else do
      let body ← j.getObjValAs? AbilityBody "body"
      pure (j.setObjVal! "program" (toJson (AbilityProgram.fixed body)))
    let j := if (j.getObjVal? "enchantingAuras").isOk then j else j.setObjVal! "enchantingAuras" (.arr #[])
    if (j.getObjVal? "lastKnown").isOk then return ← decodeInstance j
    let source := (j.getObjVal? "lastKnownSource").toOption.getD Json.null
    decodeInstance (j.setObjVal! "lastKnown" (.arr (if source == .null then #[] else #[source])))

deriving instance FromJson, ToJson for StackedAbility

private def decodeStackedAbility [FromJson α] (j : Json) : Except String (StackedAbility α) := fromJson? j
attribute [-instance] instFromJsonStackedAbility_qedhTests
instance [FromJson α] : FromJson (StackedAbility α) where
  fromJson? j := do
    if (j.getObjVal? "revealedCards").isOk then return ← decodeStackedAbility j
    let revealsSource ← match j.getObjVal? "revealsSource" with
      | .ok flag => fromJson? (α := Bool) flag
      | .error _ => pure false
    let revealed ← if revealsSource then do
      let ability ← j.getObjVal? "ability"
      let source ← ability.getObjValAs? Ref "source"
      pure [source]
    else pure []
    decodeStackedAbility (j.setObjVal! "revealedCards" (toJson revealed))

deriving instance FromJson, ToJson for StackObject, Effect, BoundInstruction

private def decodeEffect [FromJson α] (j : Json) : Except String (Effect α) := fromJson? j
attribute [-instance] instFromJsonEffect_qedhTests

instance [FromJson α] : FromJson (Effect α) where
  fromJson? j := do
    let _ ← j.getObj?
    decodeEffect (if (j.getObjVal? "additional").isOk then j else j.setObjVal! "additional" (.arr #[]))

private def decodeBoundInstruction (j : Json) : Except String BoundInstruction := fromJson? j
attribute [-instance] instFromJsonBoundInstruction_qedhTests

/-- Old continuations saved flat values and a single instruction, without its
declarations. Recover the sort of an invalidated object operand from the
instruction itself. The remaining invalidated single targets can be players. -/
private def legacyObjectOperand? (op : Json) : Option Nat := do
  let [(tag, args)] := (← op.getObj?.toOption).toList | none
  match tag with
  | "modifyTargetUntilEndOfTurn" | "destroyTarget" | "counterTargetSpell" =>
    (args.getObjValAs? Nat "slot").toOption
  | "continuousEffect" | "untilEndOfTurn" | "putCounters" | "putCountersBy" =>
    let operand ← (args.getObjVal? "objects").toOption
    ((← (operand.getObjVal? "target").toOption).getObjValAs? Nat "slot").toOption
  | _ => none

instance : FromJson BoundInstruction where
  fromJson? j := do
    if (j.getObjVal? "slots").isOk then return ← decodeBoundInstruction (if (j.getObjVal? "chosenSticker").isOk then j else j.setObjVal! "chosenSticker" Json.null)
    let op ← j.getObjVal? "op"
    let old ← j.getObjValAs? (List (Option Target)) "targets"
    let objectIndex := legacyObjectOperand? op
    let singles := old.zipIdx.map fun (value, i) =>
      if objectIndex == some i || (value.any fun | .object _ => true | _ => false)
      then TargetSlot.object .any else .player
    let bindings := old.map TargetBinding.single
    -- In a previously suspended instruction, targetedPlayers denoted every
    -- surviving player in the captured list. Preserve that pending choice.
    let args := op.getObj?.toOption.bind fun fields => fields.toList.head?.map Prod.snd
    let usesGroup := ["who", "alsoLosing"].any fun field =>
      (args.bind fun a => (a.getObjVal? field).toOption) == some (.str "targetedPlayers")
    let slots := if usesGroup then singles ++ [.anyNumberOfPlayers] else singles
    let group := old.filterMap fun | some (.player p) => some p | _ => none
    let values := if usesGroup then bindings ++ [.players group.eraseDups] else bindings
    let some bound := TargetBindings.ofList? slots values | throw "inconsistent legacy target bindings"
    return ⟨slots, ← fromJson? op, bound,none⟩

deriving instance FromJson, ToJson for PermanentAttack

private def decodePermanentAttack (j : Json) : Except String PermanentAttack := fromJson? j
attribute [-instance] instFromJsonPermanentAttack_qedhTests

instance : FromJson PermanentAttack where
  fromJson? j := do
    if let .ok (attacker, defender) := fromJson? (α := Ref × Ref) j then
      return {attacker, defender}
    decodePermanentAttack j

deriving instance FromJson, ToJson for ReplacementRuleId, TokenOccurrence, TokenCreationGroup

deriving instance FromJson, ToJson for DamageSourceChoice, ActiveDamageRule

private def readActiveDamageRule (j : Json) : Except String ActiveDamageRule := fromJson? j
attribute [-instance] instFromJsonActiveDamageRule_qedhTests
instance : FromJson ActiveDamageRule := ⟨fun j => readActiveDamageRule (withNullField j "recipient")⟩

deriving instance FromJson, ToJson for DamageEvent, DamageEffectId, DamageModification, DamageOccurrence,
  StaticDamageRule, DamagePacket, DamageSelection, DamageReplacementOption, PendingPreventionAction

private def readDamagePacket [FromJson α] (j : Json) : Except String (DamagePacket α) := fromJson? j
attribute [-instance] instFromJsonDamagePacket_qedhTests
instance [FromJson α] : FromJson (DamagePacket α) :=
  ⟨fun j => readDamagePacket (if (j.getObjVal? "used").isOk then j else j.setObjVal! "used" (.arr #[]))⟩

deriving instance FromJson, ToJson for PendingDamage

private def readPendingDamage [FromJson α] (j : Json) : Except String (PendingDamage α) := fromJson? j
attribute [-instance] instFromJsonPendingDamage_qedhTests
instance [FromJson α] : FromJson (PendingDamage α) where
  fromJson? j :=
    readPendingDamage (["staticRules","preventionActions","preventions"].foldl (fun fields name =>
      if (fields.getObjVal? name).isOk then fields else fields.setObjVal! name (.arr #[])) j)

private def readTokenCreationGroup [FromJson α] (j : Json) : Except String (TokenCreationGroup α) := fromJson? j
attribute [-instance] instFromJsonTokenCreationGroup_qedhTests
instance [FromJson α] : FromJson (TokenCreationGroup α) :=
  ⟨fun j => readTokenCreationGroup (withNullField (withNullField j "copiedRoom") "copiedInset")⟩

deriving instance FromJson, ToJson for CombatEntryUse

private def readCombatEntryUse [FromJson α] [FromJson β] (j : Json) : Except String (CombatEntryUse α β) := fromJson? j
attribute [-instance] instFromJsonCombatEntryUse_qedhTests
instance [FromJson α] [FromJson β] : FromJson (CombatEntryUse α β) :=
  ⟨fun j => readCombatEntryUse (defaultConstructorField
    (defaultConstructorField j "card" "startingLore" .null) "card" "colors" (.arr #[]))⟩

deriving instance FromJson, ToJson for TokenCreationChoice, DrawOccurrence, DrawStage, DrawTask, DrawWork, DrawDecision, DrawChoice, GraveyardChoice, AttackingUse, ChoiceBody, PlannedZoneMove, OrderedZone, ZoneMoveOrder, PendingZoneMoves, DivisionOffer, SearchPlan, OpenSearch, LibraryFind, CombinedSearch, LibraryLook, LibrarySplit, LibrarySplitAction, GraveyardOrderUse

private def readLibrarySplit (j : Json) : Except String LibrarySplit := fromJson? j
attribute [-instance] instFromJsonLibrarySplit_qedhTests
instance : FromJson LibrarySplit where
  fromJson? j := do
    if (j.getObjVal? "rest").isOk then return ← readLibrarySplit j
    readLibrarySplit (j.setObjVal! "rest" (← j.getObjVal? "bottom"))

deriving instance FromJson, ToJson for PendingLibrarySplit

private def readPendingLibrarySplit (j : Json) : Except String PendingLibrarySplit := fromJson? j
attribute [-instance] instFromJsonPendingLibrarySplit_qedhTests
instance : FromJson PendingLibrarySplit :=
  ⟨fun j => readPendingLibrarySplit (withNullField j "after")⟩

deriving instance FromJson, ToJson for ChoiceContinuation, ChoiceMenu, PileOffer, NumberOffer, ObjectGroupOffer, HolderGroupOffer, InstructionChoice, SpellCopyBatch, ColorChoiceUse, ResolutionQuestion

private def readTokenCreationChoice [FromJson α] (j : Json) : Except String (TokenCreationChoice α) := fromJson? j
private def readResolutionQuestion [FromJson α] (j : Json) : Except String (ResolutionQuestion α) := fromJson? j
attribute [-instance] instFromJsonTokenCreationChoice_qedhTests instFromJsonResolutionQuestion_qedhTests
instance [FromJson α] : FromJson (TokenCreationChoice α) := ⟨fun j => readTokenCreationChoice (withTokenPlan j "attachment")⟩
instance [FromJson α] : FromJson (ResolutionQuestion α) where
  fromJson? j := do
    if let .ok fields := j.getObjVal? "scry" then
      return .scry (← fields.getObjValAs? _ "batch" <|> fromJson? fields)
    if let .ok fields := j.getObjVal? "castFromExile" then
      let fields := (fields.setObjVal! "zone" (toJson Zone.exile)).setObjVal! "castEffect" (toJson CardCastEffect.none)
      let fields := (fields.setObjVal! "otherFaces" (.arr #[])).setObjVal! "landOption" (.bool false)
      return ← readResolutionQuestion (Json.mkObj [("castOfferedCard",fields)])
    if let .ok fields := j.getObjVal? "entryDefender" then
      if let .ok use := fields.getObjVal? "use" then
        if (use.getObjVal? "tokens").isOk || (use.getObjVal? "card").isOk then
          return .entryDefender (← fields.getObjValAs? _ "options") (← fields.getObjValAs? _ "entrant")
            (.entry (← fromJson? use))
        return ← readResolutionQuestion j
      let object ← fields.getObjValAs? Ref "object"
      let options ← fields.getObjValAs? (List Target) "options"
      let use ← fromJson? (α := CombatEntryUse α Attack) (Json.mkObj [("card", fields)])
      return .entryDefender options object.next (.entry use)
    if let .ok fields := j.getObjVal? "attachmentOrder" then
      return ← readResolutionQuestion (j.setObjVal! "attachmentOrder" (withTokenPlan fields "attachment"))
    let j := defaultConstructorField j "copyTargets" "batch" .null
    let j := defaultConstructorField j "castOfferedCard" "castEffect" (toJson CardCastEffect.none)
    let j := defaultConstructorField j "castOfferedCard" "otherFaces" (.arr #[])
    let j := defaultConstructorField j "castOfferedCard" "landOption" (.bool false)
    let j := defaultConstructorField j "castCardCopy" "faces" (toJson [CastFace.front])
    readResolutionQuestion (defaultConstructorField j "graveyardOrder" "use" (toJson GraveyardOrderUse.move))

deriving instance FromJson, ToJson for ReturnEntryChoice

private def readReturnEntryChoice (j : Json) : Except String ReturnEntryChoice := fromJson? j
attribute [-instance] instFromJsonReturnEntryChoice_qedhTests
instance : FromJson ReturnEntryChoice := ⟨fun j =>
  let j := if (j.getObjVal? "colors").isOk then j else j.setObjVal! "colors" (.arr #[])
  readReturnEntryChoice (withNullField j "startingLore")⟩

deriving instance FromJson, ToJson for TurnActivity

private def decodeTurnActivity (j : Json) : Except String TurnActivity := fromJson? j
attribute [-instance] instFromJsonTurnActivity_qedhTests

instance : FromJson TurnActivity where
  fromJson? j := decodeTurnActivity (if (j.getObjVal? "activationSources").isOk then j
    else j.setObjVal! "activationSources" (.arr #[]))

deriving instance FromJson, ToJson for InspectionAudience, InspectionScope, ReflexiveScope, ZoneReturn, ResolutionPrompt, PlayerProtection, State,
  Action, Payment, TriggerChoice

private def decodePayment (j : Json) : Except String Payment := fromJson? j
attribute [-instance] instFromJsonPayment_qedhTests
instance : FromJson Payment where
  fromJson? j := do
    let j := if (j.getObjVal? "substitutions").isOk then j else j.setObjVal! "substitutions" (.arr #[])
    decodePayment (if (j.getObjVal? "spellOrder").isOk then j else j.setObjVal! "spellOrder" (.arr #[]))

private def decodeStateFields [FromJson α] (j : Json) : Except String (State α) := fromJson? j
attribute [-instance] instFromJsonState_qedhTests

instance [FromJson α] : FromJson (State α) where
  fromJson? j := do
    let j := if (j.getObjVal? "placingTriggerIds").isOk then j else j.setObjVal! "placingTriggerIds" (.arr #[])
    let j := if (j.getObjVal? "upkeepsStarted").isOk then j else
      j.setObjVal! "upkeepsStarted" (toJson (PerPlayer.both (0 : Nat)))
    let j := if (j.getObjVal? "exiledAbilities").isOk then j else j.setObjVal! "exiledAbilities" (.arr #[])
    let j := if (j.getObjVal? "endingAfterResolution").isOk then j else j.setObjVal! "endingAfterResolution" Json.null
    let j := if (j.getObjVal? "linkedInformation").isOk then j else j.setObjVal! "linkedInformation" (.arr #[])
    let j := if (j.getObjVal? "nextUntapRules").isOk then j else j.setObjVal! "nextUntapRules" (toJson (PerPlayer.both ([] : List UntapRule)))
    let j := if (j.getObjVal? "turnPhases").isOk then j else j.setObjVal! "turnPhases" (toJson ({} : TurnPhases))
    let j := if (j.getObjVal? "inspections").isOk then j else j.setObjVal! "inspections" (.arr #[])
    let j := if (j.getObjVal? "reflexiveScopes").isOk then j else j.setObjVal! "reflexiveScopes" (.arr #[])
    let j := if (j.getObjVal? "phasingDone").isOk then j else j.setObjVal! "phasingDone" (toJson false)
    let j := withNullField (withNullField j "dayNight") "previousTurnSpellCount"
    let j := if (j.getObjVal? "dayNightChecked").isOk then j else j.setObjVal! "dayNightChecked" (.bool false)
    let j := if (j.getObjVal? "turnOrder").isOk then j else j.setObjVal! "turnOrder" Json.null
    let j := if (j.getObjVal? "creatureDeathsThisTurn").isOk then j else j.setObjVal! "creatureDeathsThisTurn" (toJson 0)
    let j := if (j.getObjVal? "permanentsToGraveyardThisTurn").isOk then j else j.setObjVal! "permanentsToGraveyardThisTurn" (toJson 0)
    let j := if (j.getObjVal? "spellsCastThisTurn").isOk then j else j.setObjVal! "spellsCastThisTurn" (toJson (PerPlayer.both (0 : Nat)))
    let j := if (j.getObjVal? "manaSpentCastingThisTurn").isOk then j else j.setObjVal! "manaSpentCastingThisTurn" (toJson (PerPlayer.both (0 : Nat)))
    let j := if (j.getObjVal? "turnActivity").isOk then j else j.setObjVal! "turnActivity" (toJson ({} : TurnActivity))
    let j := if (j.getObjVal? "baseMaximumHandSize").isOk then j else j.setObjVal! "baseMaximumHandSize" (toJson (PerPlayer.both (7 : Int)))
    let j := if (j.getObjVal? "worldTenures").isOk then j else j.setObjVal! "worldTenures" (.arr #[])
    let j := if (j.getObjVal? "attachmentProtection").isOk then j else j.setObjVal! "attachmentProtection" (.arr #[])
    let j := if (j.getObjVal? "tokenChoice").isOk then j else j.setObjVal! "tokenChoice" Json.null
    let j := withNullField j "damageChoice"
    let j := if (j.getObjVal? "playerProtections").isOk then j else j.setObjVal! "playerProtections" (.arr #[])
    let j := if (j.getObjVal? "assignedBlocks").isOk then j else j.setObjVal! "assignedBlocks" (.arr #[])
    let j := if (j.getObjVal? "unblockedByEffects").isOk then j else j.setObjVal! "unblockedByEffects" (.arr #[])
    let j := if (j.getObjVal? "enteringBlocks").isOk then j else j.setObjVal! "enteringBlocks" (.arr #[])
    let j := if (j.getObjVal? "assignedAttackers").isOk then j else j.setObjVal! "assignedAttackers" (.arr #[])
    let j := if (j.getObjVal? "enteredAttackers").isOk then j else j.setObjVal! "enteredAttackers" (.arr #[])
    let j := if (j.getObjVal? "skippedBlockers").isOk then j else
      let skipped := (j.getObjVal? "step").toOption == some (.str "endCombat") &&
        (j.getObjVal? "attackers").toOption == some (.arr #[]) &&
        (j.getObjVal? "enteredAttackers").toOption == some (.arr #[])
      j.setObjVal! "skippedBlockers" (.bool skipped)
    let j := if (j.getObjVal? "blockedByEffects").isOk then j else j.setObjVal! "blockedByEffects" (.arr #[])
    let j := if (j.getObjVal? "removedCreatures").isOk then j else j.setObjVal! "removedCreatures" (.arr #[])
    let j := if (j.getObjVal? "durationWatches").isOk then j else j.setObjVal! "durationWatches" (.arr #[])
    let j := if (j.getObjVal? "zoneReturns").isOk then j else j.setObjVal! "zoneReturns" (.arr #[])
    let j := if (j.getObjVal? "returnInputs").isOk then j else j.setObjVal! "returnInputs" (.arr #[])
    let j := if (j.getObjVal? "delayedAbilities").isOk then j else j.setObjVal! "delayedAbilities" (.arr #[])
    let j := if (j.getObjVal? "spellPaymentObjects").isOk then j else j.setObjVal! "spellPaymentObjects" (.arr #[])
    let j := if (j.getObjVal? "resolutionDepartures").isOk then j else j.setObjVal! "resolutionDepartures" (.arr #[])
    let j := if (j.getObjVal? "stickerSheets").isOk then j else
      j.setObjVal! "stickerSheets" (Json.mkObj [("one", .arr #[]), ("two", .arr #[])])
    let oldAttacks := !(j.getObjVal? "attackHistory").isOk
    let oldDefenders := !(j.getObjVal? "lastDefendingPlayers").isOk
    let j := if oldAttacks then j.setObjVal! "attackHistory" (.arr #[]) else j
    let s : State α ← decodeStateFields (if oldDefenders then j.setObjVal! "lastDefendingPlayers" (.arr #[]) else j)
    let history := if oldAttacks && !s.attackers.isEmpty then
      let attacks := s.attackers.map fun r =>
        let permanent := s.attackedPermanents.find? (·.attacker == r)
        Attack.mk r ((permanent.map fun a => Target.object a.defender).getD (.player s.active.opponent))
      [⟨s.turn,s.active,attacks,[]⟩]
      else s.attackHistory
    return {s with
      attackHistory := history
      lastDefendingPlayers := if oldDefenders then s.observeDefendingPlayers s else s.lastDefendingPlayers}

private def decodeActionFields (j : Json) : Except String Action := fromJson? j
attribute [-instance] instFromJsonAction_qedhTests

instance : FromJson Action where
  fromJson? j := do
    let j := match j.getObjVal? "activate" with
      | .ok args => if (args.getObjVal? "mode").isOk then j else j.setObjVal! "activate" (args.setObjVal! "mode" (toJson 0))
      | .error _ => j
    if (j.getObjVal? "playLand").isOk then return .special (← fromJson? j)
    for tag in ["attack","attackDefenders","block"] do
      if let .ok fields := j.getObjVal? tag then
        let fields := if (fields.getObjVal? "costs").isOk then fields else fields.setObjVal! "costs" (.arr #[])
        let fields := if (fields.getObjVal? "order").isOk then fields else fields.setObjVal! "order" (.arr #[])
        return ← decodeActionFields (j.setObjVal! tag fields)
    for tag in ["cast","activate"] do
      if let .ok args := j.getObjVal? tag then
        let fields := if tag == "cast" && !(args.getObjVal? "method").isOk then
          args.setObjVal! "method" (toJson CastMethod.ordinary) else args
        let fields := if (fields.getObjVal? "choices").isOk then fields else fields.setObjVal! "choices" (toJson ({} : CostChoices))
        let fields := if (fields.getObjVal? "modes").isOk then fields else
          fields.setObjVal! "modes" (if tag == "cast" then (.arr #[]) else .null)
        let fields := if tag == "cast" && !(fields.getObjVal? "face").isOk then
          fields.setObjVal! "face" (toJson CastFace.front) else fields
        return ← decodeActionFields (j.setObjVal! tag fields)
    decodeActionFields j

private def decodeTriggerChoice (j : Json) : Except String TriggerChoice := fromJson? j
attribute [-instance] instFromJsonTriggerChoice_qedhTests
instance : FromJson TriggerChoice where
  fromJson? j := do
    let j := if (j.getObjVal? "divisions").isOk then j else j.setObjVal! "divisions" (.arr #[])
    let j := if (j.getObjVal? "targetCounts").isOk then j else j.setObjVal! "targetCounts" (.arr #[])
    let j := if (j.getObjVal? "occurrence").isOk then j else j.setObjVal! "occurrence" .null
    decodeTriggerChoice (if (j.getObjVal? "modes").isOk then j else j.setObjVal! "modes" .null)

deriving instance FromJson, ToJson for ResolutionAnswer
private def decodeAnswerFields (j : Json) : Except String ResolutionAnswer := fromJson? j
attribute [-instance] instFromJsonResolutionAnswer_qedhTests
instance : FromJson ResolutionAnswer where
  fromJson? j := do
    let j := match j.getObjVal? "castFromExile" with
      | .ok fields => Json.mkObj [("castOfferedCard",fields)]
      | _ => j
    let j := defaultConstructorField j "castOfferedCard" "face" .null
    let j := defaultConstructorField j "castCardCopy" "face" .null
    let j := defaultConstructorField j "castOfferedCard" "alternative" .null
    let j := defaultConstructorField j "castCardCopy" "alternative" .null
    let j := defaultConstructorField j "answerCost" "symbols" (.arr #[])
    decodeAnswerFields (defaultConstructorField j "answerCost" "zonePayments" (.arr #[]))

deriving instance FromJson, ToJson for Move, Expectation, Cards.Text

private def decodeMoveFields (j : Json) : Except String Move := fromJson? j
private def encodeMoveFields (move : Move) : Json := toJson move
attribute [-instance] instFromJsonMove_qedhTests instToJsonMove_qedhTests

/-- Exact moves keep their named replay spelling. Preserve arbitrary raw
answers with an unexpected actor in the structural representation. -/
instance : ToJson Move where
  toJson move := Id.run do
    let .answer actor input := move | return encodeMoveFields move
    match actor, input with
    | none, .shuffleOutcome _ => return toJson input
    | none, _ | some _, .shuffleOutcome _ => return encodeMoveFields move
    | some p, _ =>
      let encoded := toJson input
      let some [(tag, fields)] := encoded.getObj?.toOption.map (·.toList) | return encodeMoveFields move
      return Json.mkObj [(tag, fields.setObjVal! "actor" (toJson p))]

/-- Older replays name each resolution reply directly and store its actor
alongside the payload. Existing exact SBA moves may omit optional choices. -/
instance instFromJsonSavedMove : FromJson Move where
  fromJson? j := do
    let j := defaultConstructorField j "stateBased" "keepLegends" (.arr #[])
    let j := defaultConstructorField j "stateBased" "regeneration" (.arr #[])
    if let .ok move := decodeMoveFields j then return move
    let [(tag, fields)] := (← j.getObj?).toList | decodeMoveFields j
    let _ ← fields.getObj?
    let fields := if ["castCardCopy","castOfferedCard","castFromExile"].contains tag then
      let choices := if (fields.getObjVal? "choices").isOk then fields else
        fields.setObjVal! "choices" (toJson ({} : CostChoices))
      if (choices.getObjVal? "modes").isOk then choices else choices.setObjVal! "modes" (.arr #[])
      else fields
    let payload := Json.mkObj ((← fields.getObj?).toList.filter (·.1 != "actor"))
    let input : ResolutionAnswer ← fromJson? (Json.mkObj [(tag, payload)])
    let actor ← if tag == "shuffleOutcome" then pure none else some <$> fields.getObjValAs? Player "actor"
    return .answer actor input

/-- Exercise both snapshot codecs at the concrete type used by replay files. -/
def roundTripState (s : State Cards.Text) : Except String (State Cards.Text) :=
  fromJson? (toJson s)

end Qedh.Tests.XMage
