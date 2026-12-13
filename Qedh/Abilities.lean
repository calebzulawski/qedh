import Qedh.Rules.CR208Expressions
import Qedh.Targets
import Qedh.Costs

namespace Qedh

inductive CastObject | source | spell
  deriving DecidableEq, Repr

inductive ZoneExpr | fixed (zone : Zone) | ofActor (zone : PrivateZone) | actorsHand | actorsLibrary
  deriving DecidableEq, Repr

structure LandPermission where
  zone : ZoneExpr
  players : RelativePlayers := .controller
  filter : ObjectFilter := .any
  topOnly : Bool := false
  onlySelf : Bool := false
  deriving DecidableEq, Repr

/-- A condition on the permanents a player controls on the supplied board. -/
inductive ControllerCondition where
  | always
  | controlsAtLeast (count : Nat) (objects : ObjectFilter)
  | controlsAtMost (count : Nat) (objects : ObjectFilter)
  deriving DecidableEq, Repr

/-- CR 304.5, 307.5. Timing words on an action are independent of the
availability of spells of the named card type. -/
inductive ActionTiming | asInstant | asSorcery | afterBlockers | duringStep (step : TurnStep) | duringTurn (players : RelativePlayers)
  | combat (when : CombatTiming) | duringMain (number : Nat)
  | provided (timing : ActionTiming) (condition : ControllerCondition)
  deriving DecidableEq, Repr

inductive StackCastKind | webSlinging | sneak | spectacle | prowl | surge
  deriving DecidableEq, Repr

/-- Origin and timing refer to the start of casting. Spell qualities refer to
the announced stack object under CR 601.3a–b. -/
inductive CastCondition
  | proposedSpell (qualities : ObjectFilter)
  | atTiming (timing : ActionTiming)
  | sameObject
  | namedBySource
  | inZone (subject : CastObject) (zone : ZoneExpr)
  | controlledByActor (subject : CastObject)
  | searchingOwnLibrary
  | duringFirstOwnTurns (count : Nat)
  | afterUpkeep (whoseTurn : RelativePlayers)
  | afterBlockDeclaration
  | combatTime (when : CombatTiming)
  | usingAlternative (kind : StackCastKind)
  | both (left right : CastCondition)
  | neg (condition : CastCondition)
  deriving DecidableEq, Repr

inductive CastTiming | normal | withPriority | duringOwnSearch
  deriving DecidableEq, Repr

inductive SplitChoice | left | right | fused
  deriving DecidableEq, Repr

/-- CR 709.5j. A door identifies a single half of a Room. -/
inductive Door | left | right
  deriving DecidableEq, Repr

inductive DoorChange | lock | unlock
  deriving DecidableEq, Repr

/-- CR 709.5c. The two unlocked designations belong to the permanent. -/
structure UnlockedDoors where
  left : Bool := false
  right : Bool := false
  deriving DecidableEq, Repr

def UnlockedDoors.has (doors : UnlockedDoors) : Door → Bool
  | .left => doors.left
  | .right => doors.right

def UnlockedDoors.set (doors : UnlockedDoors) (door : Door) (open_ : Bool) : UnlockedDoors :=
  match door with
  | .left => {doors with left := open_}
  | .right => {doors with right := open_}

def UnlockedDoors.full (doors : UnlockedDoors) : Bool := doors.left && doors.right

def SplitChoice.door? : SplitChoice → Option Door
  | .left => some .left
  | .right => some .right
  | .fused => none

inductive CastFace | front | transformed | split (halves : SplitChoice) | inset (kind : InsetKind)
  deriving DecidableEq, Repr

def CastFace.splitChoice? : CastFace → Option SplitChoice
  | .split halves => some halves
  | _ => none

def CastFace.insetKind? : CastFace → Option InsetKind
  | .inset kind => some kind
  | _ => none

/-- CR 601.1a and 701.18b. Printed "play" permits a land play or a cast.
A cast-only instruction can specify a particular face. -/
inductive CardPlayMode | play | cast (face : CastFace)
  deriving DecidableEq, Repr

inductive CastPrice
  | printed | withoutManaCost
  | alternative (cost : ResourcePrice)
  | manaCostAsAlternative
  deriving DecidableEq, Repr

/-- A successful cast made during resolution can create an effect on the
resulting spell. The filter is checked as the effect begins. -/
inductive CardCastEffect
  | none
  | grantKeywordWhileControlled (recipient : ObjectFilter) (keyword : Keyword)
  deriving DecidableEq, Repr

def CastPrice.resources? (printed : Option Cost) : CastPrice → Option ResourceCost
  | .printed | .manaCostAsAlternative => printed.map fun mana => {mana}
  | .withoutManaCost => some {}
  | .alternative price => if price.mana.symbols.isEmpty then some ⟨price.mana.toCost, price.life⟩ else none

def CastPrice.cost? (printed : Option Cost) (price : CastPrice) : Option Cost :=
  (price.resources? printed).map ResourceCost.mana

structure CastPermission where
  condition : CastCondition
  timing : CastTiming := .normal
  price : CastPrice := .printed
  spending : ManaSpending := .asProduced
  deriving DecidableEq, Repr

/-- CR 614.17. Origin predicates inspect the object before the move. The
entrant predicate inspects its prospective battlefield characteristics. -/
structure EntryRestriction where
  entrant : ObjectFilter
  origin : Option ObjectFilter := none
  controllers : RelativePlayers := .everyone
  onlySelf : Bool := false
  deriving DecidableEq, Repr

inductive GameResultAction | win | lose
  deriving DecidableEq, Repr

inductive BeamRestriction | self | bearer | matching (objects : ObjectFilter)
  deriving DecidableEq, Repr

inductive Prohibition | crew (onlySelf : Bool := false) (creatures : ObjectFilter := .any) (controllers : RelativePlayers := .everyone) | counterSelf | copySelf | cast (condition : CastCondition) | playLand (condition : CastCondition) | enter (rule : EntryRestriction)
  | beamUp (which : BeamRestriction)
  | cycleCards (players : RelativePlayers)
  | gameResult (action : GameResultAction) (who : RelativePlayers)
  | transform (objects : ObjectFilter) (controllers : RelativePlayers := .everyone)
  | activate (objects : ObjectFilter) (players : RelativePlayers := .everyone) (includingMana : Bool := true)
  deriving DecidableEq, Repr

/-- An untargeted object identified by the original cost or triggering event. -/
inductive AbilityMention
  | eventSubject | eventArrival | blockingPartner | triggeringSpell | tappedForCost (index : Nat)
  | zonePayment (component : Nat) (identity : PaymentIdentity)
  deriving DecidableEq, Repr

/-- An object named by resolving text. Targets and instruction results have distinct binder sorts. -/
inductive ObjectOperand (slots : List TargetSlot)
  | source | object (slot : TargetRef slots .object)
  | specific (ref : Ref)
  | mentioned (which : AbilityMention)
  | enchantingAura (original : ObjectOperand slots)
  | result (localRef : TargetRef slots .result)
  | onlyMember (group : TargetRef slots .objects)
  | attachedObject | bearer (type : CardType)
  deriving DecidableEq, Repr

@[match_pattern] abbrev ObjectOperand.eventSubject : ObjectOperand slots := .mentioned .eventSubject
@[match_pattern] abbrev ObjectOperand.eventArrival : ObjectOperand slots := .mentioned .eventArrival
@[match_pattern] abbrev ObjectOperand.triggeringSpell : ObjectOperand slots := .mentioned .triggeringSpell
@[match_pattern] abbrev ObjectOperand.blockingPartner : ObjectOperand slots := .mentioned .blockingPartner

inductive SinglePlayer (slots : List TargetSlot) | controller | target (slot : TargetRef slots .player)
  | opponentOf (player : SinglePlayer slots)
  | defendingPlayerOf (attacker : ObjectOperand slots)
  | protectorOf (object : ObjectOperand slots)
  | ownerOf (object : ObjectOperand slots)
  | controllerOfObject (object : ObjectOperand slots)
  | enchantedPlayer | controllerOf (object : TargetRef slots .object)
  | specified (p : Player) | attackedPlayer | triggeringPlayer | stackController (slot : TargetRef slots .stack)
  deriving DecidableEq, Repr

/-- A numerical quantity that an exchange both reads and sets (CR 701.12g). -/
inductive ExchangeValue (slots : List TargetSlot)
  | life (player : SinglePlayer slots)
  | stat (creature : ObjectOperand slots) (axis : StatAxis)
  deriving DecidableEq, Repr

inductive Exchange (slots : List TargetSlot)
  | control (left right : ObjectOperand slots)
  | values (left right : ExchangeValue slots)
  deriving DecidableEq, Repr

inductive Rounding | down | up
  deriving DecidableEq, Repr

inductive PlayerSelection (slots : List TargetSlot) | one (who : SinglePlayer slots) | controller | eachPlayer | target (slot : TargetRef slots .player) | group (slot : TargetRef slots .players)
  | opponentsOf (who : SinglePlayer slots)
  deriving DecidableEq, Repr

/-- A defender may be chosen as the creature enters, or fixed by the effect.
A vanished specified defender never becomes a fresh choice. -/
inductive AttackDestination (slots : List TargetSlot)
  | choose | player (who : SinglePlayer slots) | permanent (which : ObjectOperand slots)
  deriving DecidableEq, Repr

abbrev DamageDealer := ObjectOperand

inductive AttachmentRecipient (slots : List TargetSlot)
  | object (which : ObjectOperand slots) | player (which : SinglePlayer slots)
  deriving DecidableEq, Repr

inductive StickerMetric | letters (which : String) | uniqueVowels | power | toughness
  deriving DecidableEq, Repr

inductive StickerSubject (slots : List TargetSlot) | chosen | triggering | onObject (object : ObjectOperand slots)
  deriving DecidableEq, Repr

/-- A numeric property computed for an object at the time it is observed. -/
inductive ObjectQuantity
  | fixed (n : Nat) | manaValue | announcedX | characteristic (which : CounterCharacteristic) | counters (kind : CounterKind)
  | spellAdditionCount (which : SpellAdditionCount)
  | returnedManaValue (component : Nat)
  | colorsSpentToCast
  | ifUsedAlternative (kind : StackCastKind) (value : ObjectQuantity)
  | ifEscaped (count : Nat)
  deriving DecidableEq, Repr

instance (n : Nat) : OfNat ObjectQuantity n := ⟨.fixed n⟩
instance : Coe Nat ObjectQuantity := ⟨.fixed⟩

inductive NumberExpr (slots : List TargetSlot)
  | bound (slot : TargetRef slots .number)
  | constant (n : Int) | announcedX
  | creatureDeathsThisTurn
  | permanentsToGraveyardThisTurn
  | priorSpellCasts (who : RelativePlayers := .everyone)
  | lifeTotal (who : SinglePlayer slots)
  | handSize (who : SinglePlayer slots)
  | partySize (who : SinglePlayer slots)
  | countObjects (which : ObjectFilter)
  | countControlled (who : SinglePlayer slots) (permanents : ObjectFilter)
  | stickerValue (subject : StickerSubject slots) (metric : StickerMetric)
  | groupQuantity (objects : TargetRef slots .objects) (quantity : ObjectQuantity)
  | objectQuantity (object : ObjectOperand slots) (quantity : ObjectQuantity)
  | powerOf (object : ObjectOperand slots)
  | statOf (object : ObjectOperand slots) (axis : StatAxis) (view : StatView := .current)
  | manaInPool (who : SinglePlayer slots) (kind : Mana)
  | manaSpentToCastSource (kind : Option Mana)
  | eventAmount
  | add (left right : NumberExpr slots)
  | multiply (left right : NumberExpr slots)
  | divide (value : NumberExpr slots) (denominator : Nat) (rounding : Rounding)
  deriving DecidableEq, Repr

def NumberExpr.spellAdditionCount (which : SpellAdditionCount) : NumberExpr slots :=
  .objectQuantity .source (.spellAdditionCount which)

/-- Inspectable conditions evaluated in an ability's environment. An intervening
condition has no target slots because it is first tested before targets exist. -/
inductive RuleCondition (slots : List TargetSlot)
  | atLeast (value minimum : NumberExpr slots)
  | greaterStat (left right : ObjectOperand slots) (axis : StatAxis)
  | matches (object : ObjectOperand slots) (description : ObjectFilter)
  | isSuspended (object : ObjectOperand slots)
  | wasActivatedThisTurn (object : ObjectOperand slots)
  | isDayNight (designation : DayNight)
  | cameUnderControlSincePreviousUpkeep (object : ObjectOperand slots) (who : SinglePlayer slots := .controller)
  | both (left right : RuleCondition slots)
  | neg (inner : RuleCondition slots)
  deriving DecidableEq, Repr

/-- A stated total, or a choice of amount within inclusive bounds. -/
inductive DivisionAmount (ν : Type) | exact (amount : ν) | between (minimum maximum : ν)
  deriving DecidableEq, Repr

inductive DistributedEffect | damage | counters (kind : CounterKind)
  deriving DecidableEq, Repr

inductive DamageDestination (slots : List TargetSlot)
  | target (slot : TargetRef slots .damage) | player (who : SinglePlayer slots) | source
  deriving DecidableEq, Repr

structure DamageAssignment (slots : List TargetSlot) where
  dealer : ObjectOperand slots
  recipient : DamageDestination slots
  amount : NumberExpr slots
  deriving DecidableEq, Repr

inductive ObjectSelection (slots : List TargetSlot) | one (which : ObjectOperand slots) | source | target (slot : TargetRef slots .object) | controlled (condition : ObjectFilter)
  | bearer (type : CardType)
  | linkedObjects (zone : ZoneKind) (channel : Nat := 0)
  | enchantingAuras
  | eventArrivals
  | tappedForCost
  | hands (whose : PlayerSelection slots)
  | wholeZone (zone : ZoneExpr)
  | cardsIn (zone : PrivateZone) (whose : SinglePlayer slots) (condition : ObjectFilter := .any)
  | topOfLibrary (whose : SinglePlayer slots) (count : NumberExpr slots)
  | pile (groups : TargetRef slots .piles) (index : NumberExpr slots) (otherPiles : Bool := false)
  | attacking
  | blockedBy (blocker : ObjectOperand slots) (onlyBlockerThisCombat : Bool := false)
  | dividedObjects (group : TargetRef slots .division)
  | bound (group : TargetRef slots .objects)
  | permanents (condition : ObjectFilter)
  | relativePermanents (controllers : RelativePlayers) (condition : ObjectFilter)
  | namedBySource (scope : ObjectFilter)
  | controlledBy (who : SinglePlayer slots) (condition : ObjectFilter) (excluding : Option (TargetRef slots .object) := none)
  | creaturesWithLeastToughness (who : SinglePlayer slots)
  deriving DecidableEq, Repr

inductive CounterRecipients (slots : List TargetSlot)
  | players (which : PlayerSelection slots)
  | permanents (which : ObjectSelection slots)
  deriving DecidableEq, Repr

inductive DamageShieldRecipients (slots : List TargetSlot)
  | one (which : DamageDestination slots)
  | several (which : CounterRecipients slots)
  deriving DecidableEq, Repr

/-- CR 700.3a. An effect can override how many distinct piles each object belongs to. -/
structure PileMembership where
  minimum : Nat := 1
  maximum : Option Nat := some 1
  deriving DecidableEq, Repr

/-- CR 701.20a,e. The printed effect specifies who reveals or who looks. -/
inductive InspectionAccess (slots : List TargetSlot)
  | reveal (actor : SinglePlayer slots)
  | look (viewer : SinglePlayer slots)
  deriving DecidableEq, Repr

inductive SelectionMode (slots : List TargetSlot)
  | all
  | chooseOne (chooser : SinglePlayer slots)
  | optionalOne (chooser : SinglePlayer slots)
  deriving DecidableEq, Repr

inductive TemporaryChange | gainControl | switchStats | setStat (axis : StatAxis) (value : Int) | typeLine (changes : List TypeLineChange) | setColors (colors : List Color) | removeAbilities | setStats (pt : Stats)
  | loseKeyword (keyword : Keyword) | tapForMana (first : Mana) (others : List Mana := [])
  | stats (delta : Stats) | keyword (value : Keyword) | landTypes (change : LandTypeChange)
  deriving DecidableEq, Repr

/-- The printed sign applies to a computed magnitude. CR 107.1b clamps a
negative magnitude to zero when adding or subtracting it. -/
inductive StatDelta (ν : Type) | plus (amount : ν) | minus (amount : ν)
  deriving DecidableEq, Repr

def StatDelta.eval (value : ν → Int) : StatDelta ν → Int
  | .plus n => max 0 (value n)
  | .minus n => -(max 0 (value n))

/-- CR 611.2d. A component of a resolving effect, before fixing its operands. -/
inductive ResolvingChange (ν : Type)
  | fixed (change : TemporaryChange)
  | setStat (axis : StatAxis) (amount : ν)
  | setStats (power toughness : ν)
  | adjustStats (power toughness : StatDelta ν)
  deriving DecidableEq, Repr

def ResolvingChange.evaluate (value : ν → Int) : ResolvingChange ν → TemporaryChange
  | .fixed change => change
  | .setStat axis n => .setStat axis (value n)
  | .setStats p t => .setStats ⟨value p,value t⟩
  | .adjustStats p t => .stats ⟨p.eval value,t.eval value⟩

inductive AbilityLocation | zone (kind : ZoneKind) | outsideGame | beforeGame
  deriving DecidableEq, Repr

/-- CR 113.6b/c. An exclusion can also hold before or outside the game. -/
inductive AbilityScope | only (zones : List ZoneKind) | except (zones : List ZoneKind)
  deriving DecidableEq, Repr

/-- A static effect with declared source and recipient zones. Its instructions share a selection even
when they apply in different layers (CR 613.6). -/
structure ContinuousRule where
  selector : ObjectFilter
  change : TemporaryChange
  controllers : RelativePlayers := .everyone
  additional : List TemporaryChange := []
  onBearer : Bool := false
  otherThanSource : Bool := false
  sourceScope : AbilityScope := .only [.battlefield]
  recipientScope : AbilityScope := .only [.battlefield]
  condition : Option DurationCondition := none
  deriving DecidableEq, Repr

inductive PredefinedToken | walker | heartwood | royalRole | map | food | shard | clue | blood | mutagen
  deriving DecidableEq, Repr

inductive TokenDefinition | predefined (token : PredefinedToken) | oracleCard (name : String)
  deriving DecidableEq, Repr

/-- CR 702.34, 702.81, 702.133, 702.138, 702.180. A permission and the price
it supplies are declared on the card in the graveyard. -/
inductive GraveyardCast
  | flashback (cost : ResourcePrice) (moves : List ZoneCost := [])
  | flashbackManaCost
  | retrace
  | jumpStart
  | escape (cost : ResourcePrice) (moves : List ZoneCost := [])
  | harmonize (cost : ResourcePrice)
  | beamMeUp (price : Option ResourcePrice := none)
  | mayhem (price : Option ResourcePrice := none)
  | aftermath
  deriving DecidableEq, Repr

def GraveyardCast.price : GraveyardCast → CastPrice
  | .flashback cost _ | .escape cost _ | .harmonize cost => .alternative cost
  | .flashbackManaCost => .manaCostAsAlternative
  | .beamMeUp price => price.elim .manaCostAsAlternative .alternative
  | .mayhem price => price.elim .printed .alternative
  | .retrace | .jumpStart | .aftermath => .printed

inductive StackCastAlternative
  | webSlinging (cost : ResourcePrice)
  | sneak (cost : ResourcePrice)
  | spectacle (cost : ResourcePrice)
  | prowl (cost : ResourcePrice)
  | surge (cost : ResourcePrice)
  deriving DecidableEq, Repr

def StackCastAlternative.kind : StackCastAlternative → StackCastKind
  | .webSlinging _ => .webSlinging
  | .sneak _ => .sneak
  | .spectacle _ => .spectacle
  | .prowl _ => .prowl
  | .surge _ => .surge

def StackCastAlternative.price : StackCastAlternative → CastPrice
  | .webSlinging cost | .sneak cost | .spectacle cost | .prowl cost | .surge cost => .alternative cost

inductive CastAbilityLocation | stack (index : Nat) | origin (index : Nat)
  deriving DecidableEq, Repr

inductive StackCastGrant
  | graveyard (permission : GraveyardCast) (timestamp : Nat)
  | alternative (permission : StackCastAlternative) (timestamp : Nat)
  deriving DecidableEq, Repr

/-- Which permission the player invokes when proposing a spell. -/
inductive CastMethod | ordinary | plotted
  | granted (source : Ref) (ability permission : Nat) (price : CastPrice) (spending : ManaSpending)
  | fromGraveyard (ability : Nat) (permission : GraveyardCast)
  | usingAlternative (ability : CastAbilityLocation) (permission : StackCastAlternative)
      (spending : ManaSpending := .asProduced)
  deriving DecidableEq, Repr

def CastMethod.price : CastMethod → CastPrice
  | .ordinary => .printed
  | .plotted => .withoutManaCost
  | .granted _ _ _ price _ => price
  | .fromGraveyard _ permission => permission.price
  | .usingAlternative _ permission _ => permission.price

def CastMethod.spending : CastMethod → ManaSpending
  | .granted _ _ _ _ spending | .usingAlternative _ _ spending => spending
  | _ => .asProduced

/-- A copy of a spell inherits its casting decisions (CR 707.10). The copy
is a different object and copying it does not produce a cast event. -/
inductive CastingChoice | byAction (method : CastMethod) | byInstruction (price : CastPrice)
  deriving DecidableEq, Repr

def CastingChoice.price : CastingChoice → CastPrice
  | .byAction method => method.price
  | .byInstruction cost => cost

def CastingChoice.spending : CastingChoice → ManaSpending
  | .byAction method => method.spending
  | .byInstruction _ => .asProduced

/-- Static text on the card supplies this action and its cost. -/
inductive CardSpecialAction
  | discardSelf | plot (cost : PrintedManaCost) | suspend (time : Nat) (cost : PrintedManaCost)
  deriving DecidableEq, Repr

inductive CostRequirement | optional | mandatory
  deriving DecidableEq, Repr

/-- Bind a resolving cost to the exact incarnation of its source or target. -/
inductive ResolutionCost (slots : List TargetSlot)
  | resources (price : ResourcePrice) (x : NumberExpr slots := .constant 0)
  | manaCostOf (object : ObjectOperand slots)
  | gainLife (recipient : SinglePlayer slots) (amount : Nat)
  | mill (recipient : SinglePlayer slots) (amount : Nat)
  | draw (recipient : SinglePlayer slots) (amount : Nat)
  | removeCounters (object : ObjectOperand slots) (kind : CounterKind) (amount : Nat)
  | zonePayments (costs : List ZoneCost)
  | repeated (cost : ResolutionCost slots) (count : NumberExpr slots)
  | sacrificeSource | sacrificeTarget (slot : TargetRef slots .object)
  deriving DecidableEq, Repr

inductive BoundCost | resources (price : ResourcePrice) (x : Nat := 0) | sacrifice (object : Ref)
  | mill (recipient : Player) (amount : Nat)
  | draw (recipient : Player) (amount : Nat)
  | gainLife (source : Ref) (recipient : Player) (amount : Nat) (repetitions : Nat := 1)
  | removeCounters (holder : CounterHolder) (kind : CounterKind) (amount : Nat)
  | zonePayments (source : Ref) (costs : List ZoneCost)
  deriving DecidableEq, Repr

inductive DamageObjectMatch | any | thisObject
  | matching (condition : ObjectFilter) (controllers : RelativePlayers := .everyone)
  deriving DecidableEq, Repr

inductive DamageRecipientMatch
  | any | player (who : RelativePlayers) | permanent (which : DamageObjectMatch)
  | either (left right : DamageRecipientMatch)
  deriving DecidableEq, Repr

/-- CR 508.1h and 509.1d. A cost may be owed once per participating
creature or once for each attacker a creature blocks. -/
inductive CombatCostScope
  | attack (creatures : DamageObjectMatch) (defender : DamageRecipientMatch := .any)
  | asAttack (creatures : DamageObjectMatch) (defender : DamageRecipientMatch := .any)
  | block (creatures : DamageObjectMatch)
  | blockAgainst (blockers attackers : DamageObjectMatch)
  deriving DecidableEq, Repr

structure CombatCostRule where
  scope : CombatCostScope
  price : ResourcePrice := {}
  zoneCosts : List ZoneCost := []
  whileSource : ObjectFilter := .any
  deriving DecidableEq, Repr

/-- Each matched subject has one requirement. For example, all creatures
able to block this creature is a `block` requirement on each defending
creature. This creature must be blocked is one `beBlocked` requirement. -/
inductive CombatRequirement
  | attack (creatures : DamageObjectMatch) (defender : DamageRecipientMatch := .any)
  | block (blockers : DamageObjectMatch) (attacker : DamageObjectMatch := .any)
  | beBlocked (attackers : DamageObjectMatch) (blocker : DamageObjectMatch := .any)
  deriving DecidableEq, Repr

/-- Rule-changing effects and goad belong to the current permanent. Copying
its face or removing its abilities does not carry or erase these facts. -/
inductive CombatEffect
  | thisTurn (controller : Player) (rule : CombatRequirement)
  | goadedBy (player : Player)
  | detainedBy (player : Player)
  deriving DecidableEq, Repr

/-- CR 120.9. The grouping determines what one trigger means by “that much”. -/
inductive DamageGrouping | bySource | byRecipient | byPair | together
  deriving DecidableEq, Repr

structure DamagePattern where
  dealer : DamageObjectMatch := .any
  recipient : DamageRecipientMatch := .any
  combat : Option Bool := none
  deriving DecidableEq, Repr

inductive DamageRedirection
  | source | controller | attachedPermanent | fixed (target : Target)
  deriving DecidableEq, Repr

inductive PreventionAmount
  | prevented | fixed (amount : Nat) | fixedIfPrevented (amount : Nat)
  deriving DecidableEq, Repr

/-- CR 615.5. Actions taken just after the modified damage event. -/
inductive PreventionFollowUp
  | gainLife (amount : PreventionAmount := .prevented)
  | putCounters (kind : CounterKind) (amount : PreventionAmount := .prevented)
  deriving DecidableEq, Repr

inductive DamageRuleKind
  | prevent | cannotPrevent
  | preventWith (afterwards : PreventionFollowUp)
  | preventFixed (amount : Nat)
  | preventUpTo (remaining : Nat)
  | increase (amount : Nat)
  | redirect (destination : DamageRedirection) (remaining : Option Nat := none)
  | cannotRedirect
  deriving DecidableEq, Repr

structure DamageRule where
  kind : DamageRuleKind
  pattern : DamagePattern := {}
  deriving DecidableEq, Repr

inductive LifeAdjustment | gain | lose | set
  deriving DecidableEq, Repr

inductive DrawFollowUp | none | discardThatCard | mayReveal
  deriving DecidableEq, Repr

inductive CounterSource (slots : List TargetSlot)
  | source | target (slot : TargetRef slots .object) | departed
  deriving DecidableEq, Repr

/-- Destinations that can be committed immediately. Battlefield entry has its own choices. -/
inductive MoveDestination | exile | ownersGraveyard | ownersHand | ownersLibrary
  deriving DecidableEq, Repr

/-- The number of cards to leave above the arriving group, or the bottom of the library. -/
inductive LibraryPosition (ν : Type)
  | belowTop (count : ν) | bottom
  deriving DecidableEq, Repr

/-- Cards held aside by a search stay in the library. Shuffling objects into it
still calls for a shuffle if every attempted move fails. -/
inductive ShuffleMethod (slots : List TargetSlot)
  | whole
  | exceptFound (objects : ObjectSelection slots)
  | shuffleIn (objects : ObjectSelection slots)
  deriving DecidableEq, Repr

/-- Operations that produce an object for the surrounding resolution (CR 400.7j). -/
inductive ObjectOperation (slots : List TargetSlot)
  | gainControl (object : ObjectOperand slots) (duration : Duration)
  | move (object : ObjectOperand slots) (destination : MoveDestination)
  | moveUntilLeaves (object : ObjectOperand slots) (destination : MoveDestination)
      (permanent : ObjectOperand slots) (returnUnder : Option (SinglePlayer slots) := none)
  deriving DecidableEq, Repr

def ObjectOperation.exile (object : ObjectOperand slots) : ObjectOperation slots := .move object .exile

/-- An unqualified quantity and a stated quality have different minimum
answers in a hidden zone (CR 701.23b–d). -/
inductive SearchCriterion
  | anyCard | matching (condition : ObjectFilter) | undefined
  deriving DecidableEq, Repr

inductive SearchQuality (slots : List TargetSlot)
  | fixed (criterion : SearchCriterion) | sameNameAs (object : ObjectOperand slots)
  | sameManaValueAs (object : ObjectOperand slots)
  | sameManaValueAmong (object : ObjectOperand slots) (quality : ObjectFilter)
  deriving DecidableEq, Repr

def SearchQuality.anyCard : SearchQuality slots := .fixed .anyCard
def SearchQuality.matching (condition : ObjectFilter) : SearchQuality slots := .fixed (.matching condition)

inductive SearchQuantity | exactly (count : Nat) | upTo (count : Nat) | all
  deriving DecidableEq, Repr

inductive SearchZone (slots : List TargetSlot)
  | fixed (zone : Zone) | ofPlayer (zone : PrivateZone) (owner : SinglePlayer slots)
  deriving DecidableEq, Repr

structure SearchSpec (slots : List TargetSlot) where
  searcher : SinglePlayer slots := .controller
  zone : SearchZone slots := .ofPlayer .library .controller
  quality : SearchQuality slots := .anyCard
  quantity : SearchQuantity := .exactly 1
  optional : Bool := false
  deriving DecidableEq, Repr

inductive CounterDomain | thisObject | objects (filter : ObjectFilter) (controllers := RelativePlayers.everyone)
  | players (who : RelativePlayers)
  deriving DecidableEq, Repr

inductive CounterChange | placed | removed | lastRemoved | reaches (ordinal : Nat)
  deriving DecidableEq, Repr

inductive AttackGrouping | perCreature | perDefender | together
  deriving DecidableEq, Repr

/-- CR 508.3a–e. First select the attacks the text refers to, then count
one occurrence per creature, per attacked defender, or per declaration. -/
structure AttackTrigger where
  player : RelativePlayers := .everyone
  creature : DamageObjectMatch := .any
  defender : DamageRecipientMatch := .any
  grouping : AttackGrouping := .perCreature
  alone : Bool := false
  deriving DecidableEq, Repr

/-- CR 509.3a–g distinguish a creature participating from its relationship
with each opposing creature. An unblocked attack is observed at declaration. -/
inductive BlockEventKind | blocks | blocksCreature | becomesBlocked | blockedByCreature | attacksUnblocked
  deriving DecidableEq, Repr

structure BlockTrigger where
  kinds : List BlockEventKind
  creature : DamageObjectMatch := .any
  opponent : Option DamageObjectMatch := none
  defender : Option DamageRecipientMatch := none
  deriving DecidableEq, Repr

/-- CR 603.2c. Some abilities count individual objects and others count the
simultaneous event once when at least one object qualifies. -/
inductive OccurrenceGrouping | each | oneOrMore
  deriving DecidableEq, Repr

def OccurrenceGrouping.groups : OccurrenceGrouping → List α → List (List α)
  | .each, xs => xs.map ([·])
  | .oneOrMore, [] => []
  | .oneOrMore, x :: xs => [x :: xs]

theorem OccurrenceGrouping.groups_flatten (grouping : OccurrenceGrouping) (xs : List α) :
    (grouping.groups xs).flatten = xs := by
  cases grouping with
  | each => induction xs with
    | nil => rfl
    | cons x xs ih => simpa [groups] using ih
  | oneOrMore => cases xs <;> simp [groups]

structure GraveyardDepartureTrigger where
  owner : RelativePlayers := .everyone
  card : ObjectFilter := .any
  destination : Option ZoneKind := none
  grouping : OccurrenceGrouping := .each
  deriving DecidableEq, Repr

/-- CR 603.6c. The destination and object matter even when the origin
is unrestricted. These declarations are separate from departure triggers. -/
structure ZoneArrivalTrigger where
  destination : ZoneKind
  object : DamageObjectMatch := .any
  owner : RelativePlayers := .everyone
  grouping : OccurrenceGrouping := .each
  deriving DecidableEq, Repr

/-- The recipient of a newly established targeting relationship. -/
inductive TargetOccurrence
  | any | thisObject | matching (description : TargetDescription) | player (who : RelativePlayers)
  deriving DecidableEq, Repr

/-- CR 701.44. The reference identifies the revealed library incarnation. -/
inductive ExploreReveal
  | empty
  | land (card : Ref)
  | nonland (card : Ref)
  deriving DecidableEq, Repr

def ExploreReveal.card? : ExploreReveal → Option Ref
  | .empty => none
  | .land card | .nonland card => some card

inductive ExploreMatch | any | land | nonland
  deriving DecidableEq, Repr

def ExploreMatch.accepts : ExploreMatch → ExploreReveal → Bool
  | .any, _ | .land, .land _ | .nonland, .nonland _ => true
  | _, _ => false

/-- The original explorer and the player who performed the action. -/
structure ExploreEvent where
  object : Ref
  player : Player
  revealed : ExploreReveal
  deriving DecidableEq, Repr

/-- CR 701.50. The original permanent completes one connive action of the stated size. -/
structure ConniveEvent where
  object : Ref
  player : Player
  amount : Nat
  nonlands : Nat
  deriving DecidableEq, Repr

/-- The affected player is fixed before the draw and retained through its choices. -/
structure PendingConnive where
  object : Ref
  player : Player
  amount : Nat
  remaining : List Ref
  deriving DecidableEq, Repr

/-- CR 701.47. Fix the player, creature subtype and number before token creation. -/
structure AmassAction where
  player : Player
  subtype : Subtype
  amount : Nat
  deriving DecidableEq, Repr

structure AmassEvent where
  action : AmassAction
  army : Option Ref
  deriving DecidableEq, Repr

/-- CR 701.34a. Record a completed proliferation and the chosen recipients,
including any for whom a placement was replaced or prohibited. -/
structure ProliferateEvent where
  player : Player
  holders : List CounterHolder
  deriving DecidableEq, Repr

inductive Trigger
  /-- CR 603.8. A state condition is watched independently of events. -/
  | state (condition : RuleCondition [])
  | attachedPlayerEvent (condition : Trigger)
  | numberedUpkeep (number : Nat)
  | selfCasts
  | castsNth (who : RelativePlayers) (ordinal : Nat) (spell : ObjectFilter := .any)
  | castsOrCopies (who : RelativePlayers) (spell : ObjectFilter)
  | expends (who : RelativePlayers) (amount : Nat)
  | either (first second : Trigger)
  | mills (who : RelativePlayers) (grouping : OccurrenceGrouping := .each)
  | discards (who : RelativePlayers) (grouping : OccurrenceGrouping := .each)
  | cycles (who : RelativePlayers)
  | selfCycles
  | leavesGraveyard (pattern : GraveyardDepartureTrigger)
  | arrivesFromAnywhere (pattern : ZoneArrivalTrigger)
  | otherObject (event : Trigger)
  | resolves (which : StackFilter) (item : Option StackId := none)
  | becomesTarget (which : TargetOccurrence) (ofObject : StackFilter := .any)
  | spellCountered (which : StackFilter) (byEffect : Option StackFilter := none)
  | duringStep (step : TurnStep) (condition : Trigger)
  | blocking (pattern : BlockTrigger)
  | attacks (pattern : AttackTrigger)
  | crews (creature : DamageObjectMatch) (vehicle : DamageObjectMatch)
  | becomesCrewed (vehicle : DamageObjectMatch := .thisObject)
  | attachmentChanged (event : AttachmentEvent) (source : DamageObjectMatch := .thisObject)
  | phases (direction : PhaseDirection) (object : DamageObjectMatch := .thisObject)
  | changesFace (object : DamageObjectMatch := .thisObject) (action : Option FaceChange := none)
  | transformsInto (quality : ObjectFilter) (object : DamageObjectMatch := .thisObject)
  | dayNightChanges (before after : Option DayNight := none)
  | chaosEnsues
  | putsSticker (who : RelativePlayers) (object : ObjectFilter) (kind : Option StickerKind := none)
  | counters (domain : CounterDomain) (kind : Option CounterKind) (change : CounterChange)
  | chapter (number : Nat)
  | sacrifices (who : RelativePlayers) (permanent : DamageObjectMatch := .any)
  | leavesBattlefield (object : ObjectFilter) (destination : Option ZoneKind := none)
  | entersGraveyardFromBattlefield (whose : RelativePlayers) (object : ObjectFilter)
  | begins (whoseTurn : RelativePlayers) (boundary : TurnBoundary)
  | tappedForMana (who : RelativePlayers) (object : ObjectFilter)
  | tappedForManaOf (who : RelativePlayers) (object : ObjectFilter) (types : List Mana)
  | taps (object : DamageObjectMatch := .thisObject)
  | tapsForTeamwork (object : DamageObjectMatch := .thisObject)
  | damage (pattern : DamagePattern) (grouping : DamageGrouping)
  | damagePrevented (pattern : DamagePattern := {}) (bySelf : Bool := false)
  | excessDamage (recipient : DamageObjectMatch)
  | untaps (object : ObjectFilter)
  | reveals (who : RelativePlayers) (card : ObjectFilter)
  | searches (who : RelativePlayers) (zone : ZoneKind) (ownZone : Bool := false)
  | scries (who : RelativePlayers)
  | surveils (who : RelativePlayers)
  | explores (who : RelativePlayers) (object : DamageObjectMatch := .any)
      (revealed : ExploreMatch := .any)
  | connives (who : RelativePlayers) (object : DamageObjectMatch := .any)
  | amasses (who : RelativePlayers)
  | proliferates (who : RelativePlayers)
  | evolves (object : DamageObjectMatch := .thisObject)
  | shuffles (who : RelativePlayers) (whoseLibrary : RelativePlayers := .everyone)
      (ownLibrary : Bool := false) (ownSpellOrAbility : Bool := false)
  | draws (who : RelativePlayers) (ordinal : Option Nat := none)
  | gainsLife (who : RelativePlayers) | losesLife (who : RelativePlayers)
  | casts (who : RelativePlayers) (spell : ObjectFilter)
  | castsEqual (who : RelativePlayers) (spell source : ObjectQuantity)
  | createsToken (who : RelativePlayers) (token : ObjectFilter)
  | attachedPermanentLeaves (condition : ObjectFilter) (destination : Option ZoneKind := none)
  | selfLeaves (destination : Option ZoneKind) (beforeDeparture : ObjectFilter)
  | selfDies | dies (condition : ObjectFilter)
  | selfEnters
  | enters (condition : ObjectFilter)
  | entersControlled (who : RelativePlayers) (condition : ObjectFilter)
  | doorUnlocked (door : Door)
  | roomFullyUnlocked (who : RelativePlayers := .controller)
  /-- CR 603.12. This condition is checked at the end of the watched action. -/
  | reflexiveOmission (action : Trigger)
  | reflexivePayment (paid : Bool)
  deriving DecidableEq, Repr

/-- CR 502.3. A permission to leave permanents tapped, or a ceiling on how
many of the matching permanents may untap. Zero prevents all of them. -/
inductive UntapAdjustment | optional | atMost (count : Nat)
  deriving DecidableEq, Repr

structure UntapRule where
  objects : ObjectFilter
  adjustment : UntapAdjustment
  deriving DecidableEq, Repr

structure StaticUntapRule extends UntapRule where
  players : RelativePlayers := .controller
  onlySource : Bool := false
  sourceCondition : ObjectFilter := .any
  deriving DecidableEq, Repr

/-- CR 603.7b. The default duration consumes the registration on its first match.
An explicit turn duration keeps observing events through the turn. -/
inductive DelayedLifetime | once | thisTurn | until (endpoint : DurationEndpoint)
  deriving DecidableEq, Repr

/-- The shared instruction vocabulary. Target slots index the choices made
for this ability when the spell or ability goes on the stack. Each primitive has a rule-level denotation. -/
inductive Instruction : List TargetSlot → Type
  | nothing : Instruction slots
  /-- New targets are chosen when the delayed ability goes on the stack. Outer
  bindings retain the identities selected during its creator’s resolution. -/
  | delay (event : Trigger) (lifetime : DelayedLifetime) (newTargets : List TargetSlot)
      (body : Instruction (newTargets ++ slots)) (interveningIf : Option (RuleCondition []) := none)
      (divisionTotals : List (NumberExpr []) := []) : Instruction slots
  /-- CR 603.12. Observe the events of this action, including its choices.
  The ability chooses its own targets when it goes on the stack. -/
  | reflexive (action : Instruction slots) (event : Trigger) (whenOccurs : Bool)
      (newTargets : List TargetSlot) (body : Instruction (newTargets ++ slots))
      (divisionTotals : List (NumberExpr []) := []) : Instruction slots
  /-- Internal continuation at the end of a reflexive action. -/
  | finishReflexive (newTargets : List TargetSlot) (body : Instruction (newTargets ++ slots))
      (divisionTotals : List (NumberExpr []) := []) : Instruction slots
  | withCaptured (outer : List TargetSlot) (bindings : TargetBindings outer)
      (body : Instruction (slots ++ outer)) : Instruction slots
  | search (spec : SearchSpec slots) (body : Instruction (.objectsResult :: slots)) : Instruction slots
  | revealCards (who : SinglePlayer slots) (objects : ObjectSelection slots) : Instruction slots
  | withInspection (access : InspectionAccess slots) (objects : ObjectSelection slots)
      (body : Instruction (.objectsResult :: slots)) : Instruction slots
  /-- Close the inspection after its bound instructions, including any choices. -/
  | finishInspection (id : Nat) : Instruction slots
  | withSelection (objects : ObjectSelection slots) (mode : SelectionMode slots)
      (body : Instruction (.objectsResult :: slots)) : Instruction slots
  | divideIntoPiles (objects : ObjectSelection slots) (chooser : SinglePlayer slots)
      (count : NumberExpr slots) (body : Instruction (.pilesResult :: slots))
      (membership : PileMembership := {}) : Instruction slots
  | choosePile (groups : TargetRef slots .piles) (chooser : SinglePlayer slots)
      (body : Instruction (.numberResult :: slots)) : Instruction slots
  | chooseNumber (chooser : SinglePlayer slots) (minimum : NumberExpr slots)
      (maximum : Option (NumberExpr slots)) (body : Instruction (.numberResult :: slots)) : Instruction slots
  | noteValue (value : LinkedValue) (channel : Nat := 0) : Instruction slots
  | noteNumber (value : NumberExpr slots) (channel : Nat := 0) : Instruction slots
  | withNotedNumber (channel : Nat) (body : Instruction (.numberResult :: slots)) : Instruction slots
  | ifLastNoted (value : LinkedValue) (body : Instruction slots) (channel : Nat := 0) : Instruction slots
  | rememberArrival (result : TargetRef slots .result) (zone : ZoneKind) (channel : Nat := 0) : Instruction slots
  | withResult (operation : ObjectOperation slots) (body : Instruction (.objectResult :: slots)) : Instruction slots
  /-- CR 608.2h. Determine a quantity once when this part of an effect is applied. -/
  | withNumber (value : NumberExpr slots) (body : Instruction (.numberResult :: slots)) : Instruction slots
  | sequence (first second : Instruction slots) : Instruction slots
  | chooseSubtype (chooser : SinglePlayer slots) (family : SubtypeFamily) (rememberOn : ObjectOperand slots) : Instruction slots
  /-- CR 608.2d. The chooser selects a branch when this instruction resolves. -/
  | chooseBetween (who : SinglePlayer slots) (ifYes ifNo : Instruction slots) : Instruction slots
  | chooseColor (who : SinglePlayer slots) (white blue black red green artifacts : Instruction slots)
      (offerArtifacts : Bool) : Instruction slots
  | byPlayer (who : SinglePlayer slots) (one two : Instruction slots) : Instruction slots
  | chooseCardName (chooser : SinglePlayer slots) (test : FaceCriterion) (rememberOn : ObjectOperand slots) : Instruction slots
  | grantPlayerProtection (player : SinglePlayer slots) (quality : ProtectionQuality) (duration : Duration) : Instruction slots
  | ifPaysCost (who : SinglePlayer slots) (requirement : CostRequirement) (cost : ResolutionCost slots)
      (ifPaid ifDeclined : Instruction slots) (observePayment : Bool := false) : Instruction slots
  /-- Internal receipt from the selected branch of a resolving cost. -/
  | recordReflexivePayment (payer : Option Player) (paid : Bool) : Instruction slots
  /-- CR 120.2b/4a. All assignments occur together. The primary assignment
  can direct its excess to a different recipient before damage replacement. -/
  | crewVehicle : Instruction slots
  | attach (attachment host : ObjectOperand slots) (asCreature : Bool := false) : Instruction slots
  | attachOneOf (attachment : ObjectOperand slots) (recipients : List (AttachmentRecipient slots)) : Instruction slots
  | attachToPlayer (attachment : ObjectOperand slots) (player : SinglePlayer slots) : Instruction slots
  | putBlocking (object : ObjectOperand slots) (recipient : SinglePlayer slots)
      (attacker : Option (ObjectOperand slots) := none) (tapped : Bool := false) : Instruction slots
  | createBlockingTokens (who : PlayerSelection slots) (spec : TokenSpec) (count : Nat)
      (attacker : Option (ObjectOperand slots) := none) : Instruction slots
  | createAttackingTokens (who : PlayerSelection slots) (spec : TokenSpec) (count : Nat)
      (defender : AttackDestination slots := .choose) (tapped : Bool := false) : Instruction slots
  | putAttacking (object : ObjectOperand slots) (recipient : SinglePlayer slots)
      (defender : AttackDestination slots := .choose) (tapped : Bool := false) : Instruction slots
  | putOnBattlefield (object : ObjectOperand slots) (recipient : SinglePlayer slots) (host : Option (AttachmentRecipient slots) := none) (tapped : Bool := false)
      (counters : List CounterKind := []) (linkChannel : Option Nat := none) : Instruction slots
  | createAttachedTokens (recipients : PlayerSelection slots) (definition : TokenDefinition) (count : Nat) (host : AttachmentRecipient slots) : Instruction slots
  | unattach (attachment : ObjectOperand slots) : Instruction slots
  | divideAmong (chooser : SinglePlayer slots) (amount : DivisionAmount (NumberExpr slots))
      (players : Option (PlayerSelection slots)) (objects : Option (ObjectSelection slots))
      (body : Instruction (.divisionResult :: slots)) (maximumRecipients : Option Nat := none) : Instruction slots
  | distribute (what : DistributedEffect) (recipients : TargetRef slots .division) : Instruction slots
  | dealDamage (primary : DamageAssignment slots) (simultaneous : List (DamageAssignment slots) := [])
      (excessTo : Option (DamageDestination slots) := none) : Instruction slots
  /-- CR 701.14. Both operands must resolve to live battlefield creatures. -/
  | fight (first second : ObjectOperand slots) : Instruction slots
  | changeFace (objects : ObjectSelection slots) (action : FaceChange) : Instruction slots
  | setDayNight (designation : DayNight) : Instruction slots
  | createDamageRule (rule : DamageRule) (duration : Duration) : Instruction slots
  | ifCondition (condition : RuleCondition slots) (body : Instruction slots) : Instruction slots
  | createDamageShield (recipients : DamageShieldRecipients slots) (amount : Nat) (duration : Duration) : Instruction slots
  | chooseDamageSource (chooser : SinglePlayer slots) (rule : DamageRule) (duration : Duration) : Instruction slots
  | redirectDamage (pattern : DamagePattern) (destination : DamageDestination slots)
      (amount : Option Nat) (duration : Duration) (sourceChooser : Option (SinglePlayer slots) := none) : Instruction slots
  | damagePlayer (who : SinglePlayer slots) (amount : Nat) : Instruction slots
  | damageEach (objects : ObjectSelection slots) (amount : NumberExpr slots)
      (players : Option (PlayerSelection slots) := none) : Instruction slots
  | sacrifice (objects : ObjectSelection slots) (byPlayer : SinglePlayer slots := .controller) : Instruction slots
  | returnSourceToBattlefield (fromZone : ZoneKind) (tapped : Bool) : Instruction slots
  | becomePlotted (objects : ObjectSelection slots) : Instruction slots
  | playLand (who : SinglePlayer slots) (land : TargetRef slots .object) (optional : Bool) : Instruction slots
  | getEmblem (who : PlayerSelection slots) (definition : String) : Instruction slots
  | createNamedTokens (who : PlayerSelection slots) (definition : TokenDefinition) (count : Nat) (linkChannel : Option Nat := none) : Instruction slots
  | createTokenGroup (who : PlayerSelection slots) (tokens : List TokenSpec) : Instruction slots
  | createTokensBy (who : PlayerSelection slots) (spec : TokenSpec) (amount : NumberExpr slots) (linkChannel : Option Nat := none) : Instruction slots
  | becomeCopy (objects : ObjectSelection slots) (original : TargetRef slots .object) (duration : Duration) : Instruction slots
  | createTokenCopy (who : PlayerSelection slots) (original : TargetRef slots .object) (count : Nat) : Instruction slots
  | createTokenCopyOf (who : PlayerSelection slots) (original : ObjectOperand slots) (count : Nat) : Instruction slots
  | changeRoomDoor (who : SinglePlayer slots) (room : ObjectOperand slots) (change : DoorChange) : Instruction slots
  | phaseOut (objects : ObjectSelection slots) : Instruction slots
  | setPrepared (objects : ObjectSelection slots) (prepared : Bool := true) : Instruction slots
  | offerCardPlays (who : SinglePlayer slots) (cards : ObjectSelection slots) (mode : CardPlayMode)
      (price : CastPrice := .printed) (fromZone : Option ZoneKind := none)
      (castEffect : CardCastEffect := .none) : Instruction slots
  | offerCastCardCopy (who : SinglePlayer slots) (original : TargetRef slots .object) (price : CastPrice) : Instruction slots
  | copyStackObject (original : TargetRef slots .stack) (mayChooseNewTargets : Bool := false) : Instruction slots
  | copySpell (original : TargetRef slots .object) (mayChooseNewTargets : Bool := false) : Instruction slots
  | copyTriggeringSpell (count : NumberExpr slots) (mayChooseNewTargets : Bool := false) : Instruction slots
  | winGame (winner : SinglePlayer slots) (alsoLosing : Option (PlayerSelection slots) := none) : Instruction slots
  | loseGame (who : PlayerSelection slots) : Instruction slots
  | drawGame : Instruction slots
  | changeLife (who : PlayerSelection slots) (delta : Int) : Instruction slots
  | adjustLife (who : PlayerSelection slots) (how : LifeAdjustment) (amount : NumberExpr slots) : Instruction slots
  | setLife (who : PlayerSelection slots) (amount : Int) : Instruction slots
  | redistributeLife (chooser : SinglePlayer slots) (affected : PlayerSelection slots) : Instruction slots
  | exchange (what : Exchange slots) : Instruction slots
  | givePlayerCounters (who : PlayerSelection slots) (kind : CounterKind) (count : Nat) : Instruction slots
  | addManaSymbol (who : SinglePlayer slots) (symbol : Option ManaSymbol) : Instruction slots
  | addManaAmount (who : PlayerSelection slots) (mana : Mana) (amount : NumberExpr slots) : Instruction slots
  | addMana (who : PlayerSelection slots) (mana : List Mana) : Instruction slots
  /-- The player who tapped the permanent adds one mana of the type it produced. -/
  | addTappedManaType : Instruction slots
  | transferMana (fromPlayer toPlayer : SinglePlayer slots) : Instruction slots
  | putInLibrary (objects : ObjectSelection slots) (position : LibraryPosition (NumberExpr slots)) : Instruction slots
  | scry (who : PlayerSelection slots) (amount : NumberExpr (.player :: slots)) : Instruction slots
  /-- CR 701.25. Bind the new graveyard incarnations of the cards put there. -/
  | withSurveilled (who : PlayerSelection slots) (amount : NumberExpr (.player :: slots))
      (body : Instruction (.objectsResult :: slots)) : Instruction slots
  /-- Continue choosing the sizes of the portions after an extra-look choice. -/
  | continueSurveil (chosen remaining : List (Player × Nat))
      (body : Instruction (.objectsResult :: slots)) : Instruction slots
  /-- CR 701.44. A group of permanents is instructed to explore at once. -/
  | explore (objects : ObjectSelection slots) : Instruction slots
  /-- Resume the batch after its next explorer was selected. -/
  | exploreNext (object : Ref) (remaining : List Ref) : Instruction slots
  /-- Resume after the optional placement of a revealed nonland card. -/
  | finishExplore (event : ExploreEvent) (inspection : Nat) (bury : Bool)
      (remaining : List Ref) : Instruction slots
  /-- CR 701.47. Bind the chosen Army, including when it received no counters. -/
  | withAmassed (who : SinglePlayer slots) (subtype : Subtype) (amount : NumberExpr slots)
      (body : Instruction (.objectResult :: slots)) : Instruction slots
  | chooseAmassArmy (action : AmassAction) (body : Instruction (.objectResult :: slots)) : Instruction slots
  | finishAmass (action : AmassAction) (army : Ref) (body : Instruction (.objectResult :: slots)) : Instruction slots
  /-- CR 701.34a. Choose any subset of countered players and permanents. -/
  | proliferate (who : SinglePlayer slots := .controller) : Instruction slots
  | finishProliferate (player : Player) (holders : TargetRef slots .holders) : Instruction slots
  /-- CR 701.50. Instruct the selected permanents to connive, ordinarily for one card. -/
  | connive (objects : ObjectSelection slots) (amount : NumberExpr slots := .constant 1) : Instruction slots
  | conniveNext (object : Ref) (amount : Nat) (remaining : List Ref) : Instruction slots
  | conniveDiscard (pending : PendingConnive) : Instruction slots
  | conniveSelected (pending : PendingConnive) (cards : TargetRef slots .objects) : Instruction slots
  | finishConnive (pending : PendingConnive) (nonlands : TargetRef slots .number) : Instruction slots
  | shuffleLibrary (shuffler library : SinglePlayer slots) (method : ShuffleMethod slots := .whole) : Instruction slots
  | putTopIntoHand (who : SinglePlayer slots) : Instruction slots
  | drawWithFollowUp (who : SinglePlayer slots) (afterDraw : DrawFollowUp) : Instruction slots
  | drawCards (who : PlayerSelection slots) (amount : Nat) : Instruction slots
  | drawCardsBy (who : PlayerSelection slots) (amount : NumberExpr slots) : Instruction slots
  | endEarly (part : EarlyEnd) : Instruction slots
  | extraTurns (who : PlayerSelection slots) (count : Nat) (afterTurns : Nat := 0) : Instruction slots
  | skipTurns (who : PlayerSelection slots) (count : NumberExpr slots) : Instruction slots
  | additionalPhases (who : SinglePlayer slots) (phases : List MiddlePhase) : Instruction slots
  | repeatPhase (who : SinglePlayer slots) (phase : ScheduledPhase) (count : NumberExpr slots) : Instruction slots
  | addBeginningSteps (who : SinglePlayer slots) (where_ : StepInsertion BeginningStep) (steps : List BeginningStep) : Instruction slots
  | skipNextCombat (who : SinglePlayer slots) : Instruction slots
  | withMilled (who : PlayerSelection slots) (amount : NumberExpr slots)
      (body : Instruction (.objectsResult :: slots)) : Instruction slots
  | millCards (who : PlayerSelection slots) (amount : Nat) : Instruction slots
  | damageTarget (slot : TargetRef slots .damage) (amount : Nat) : Instruction slots
  | exileTarget (slot : TargetRef slots .object) : Instruction slots
  | withZoneMoves (groups : List (ObjectSelection slots × MoveDestination))
      (body : Instruction (.objectsResult :: slots))
      (libraryPosition : LibraryPosition (NumberExpr slots) := .belowTop (.constant 0)) : Instruction slots
  | returnToHand (objects : ObjectSelection slots) : Instruction slots
  | exileObjects (objects : ObjectSelection slots) : Instruction slots
  | discardCards (objects : ObjectSelection slots) : Instruction slots
  | discardCard (object : ObjectOperand slots) : Instruction slots
  | regeneration (objects : ObjectSelection slots) (rule : RegenerationRule := .protect) : Instruction slots
  | destroyTarget (slot : TargetRef slots .object) (allowRegeneration : Bool := true) : Instruction slots
  | destroyObject (object : ObjectOperand slots) (allowRegeneration : Bool := true) : Instruction slots
  | changeTargets (subject : TargetRef slots .stack) (change : TargetChange) (optional : Bool := false) : Instruction slots
  | counterStackObject (subject : TargetRef slots .stack) (destination : MoveDestination := .ownersGraveyard) : Instruction slots
  | counterTargetingObject (destination : MoveDestination := .ownersGraveyard) : Instruction slots
  | counterTargetSpell (slot : TargetRef slots .object) (destination : MoveDestination := .ownersGraveyard) : Instruction slots
  | counterSpellObject (object : ObjectOperand slots) (destination : MoveDestination := .ownersGraveyard) : Instruction slots
  | requireCombatThisTurn (objects : ObjectSelection slots) (rule : CombatRequirement) : Instruction slots
  | goad (objects : ObjectSelection slots) : Instruction slots
  | detain (objects : ObjectSelection slots) : Instruction slots
  | reselectDefenders (chooser : SinglePlayer slots) (creatures : ObjectSelection slots) (optional : Bool := false) : Instruction slots
  | assignAttacker (creature : ObjectOperand slots) (defender : AttackDestination slots := .choose) : Instruction slots
  | assignBlocks (blockers attackers : ObjectSelection slots) : Instruction slots
  | becomeUnblocked (attackers : ObjectSelection slots) : Instruction slots
  | becomeBlocked (creature : ObjectOperand slots) : Instruction slots
  | removeFromCombat (objects : ObjectSelection slots) : Instruction slots
  | multiplyStats (creatures : ObjectSelection slots) (axes : List StatAxis) (factor : Nat) (duration : Duration) : Instruction slots
  | doubleCounters (recipients : CounterRecipients slots) (kind : CounterKind) : Instruction slots
  | continuous (objects : ObjectSelection slots) (change : ResolvingChange (NumberExpr slots))
      (additional : List (ResolvingChange (NumberExpr slots)) := []) (duration : Duration := .indefinite) : Instruction slots
  | sticker (who : SinglePlayer slots) (fromObject : Option (ObjectOperand slots)) (dest : ObjectOperand slots)
      (kind : Option StickerKind) (optional : Bool) (onPlaced : Instruction slots) : Instruction slots
  | moveCounters (fromObject toObject : ObjectOperand slots) (selection : CounterSelection) : Instruction slots
  /-- CR 608.2d, 122.5. Offer the controller a transfer only when both parts are possible. -/
  | mayMoveCounters (fromObject toObject : ObjectOperand slots) (selection : CounterSelection) : Instruction slots
  | copyCounters (fromObject : CounterSource slots) (toObject : ObjectOperand slots) (selection : CounterSelection) : Instruction slots
  | removeCounters (fromObject : ObjectOperand slots) (selection : CounterSelection) : Instruction slots
  | nextUntap (who : SinglePlayer slots) (rule : UntapRule)
      (among : Option (ObjectSelection slots) := none) : Instruction slots
  | tapObjects (objects : ObjectSelection slots) : Instruction slots
  | untapObjects (objects : ObjectSelection slots) : Instruction slots
  | withCountersPlaced (objects : ObjectSelection slots) (kind : CounterKind) (amount : NumberExpr slots)
      (body : Instruction (.objectsResult :: slots)) : Instruction slots
  | putCountersBy (objects : ObjectSelection slots) (kind : CounterKind) (amount : NumberExpr slots) : Instruction slots
  | mayPutCountersBy (objects : ObjectSelection slots) (kind : CounterKind) (amount : NumberExpr slots) : Instruction slots
  /-- CR 702.100b. The bound group consists of the recipients of the evolve placement. -/
  | finishEvolve (receipts : TargetRef slots .objects) : Instruction slots
  deriving DecidableEq, Repr

abbrev Instruction.offerCardPlay (who : SinglePlayer slots) (card : ObjectOperand slots)
    (mode : CardPlayMode) (price : CastPrice := .printed) (fromZone : Option ZoneKind := none)
    (castEffect : CardCastEffect := .none) : Instruction slots :=
  .offerCardPlays who (.one card) mode price fromZone castEffect

abbrev Instruction.offerCastFromExile (who : SinglePlayer slots) (card : ObjectOperand slots)
    (face : CastFace) (price : CastPrice) : Instruction slots :=
  .offerCardPlay who card (.cast face) price (some .exile)

def Instruction.createTokens (who : PlayerSelection slots) (spec : TokenSpec) (amount : Nat)
    (linkChannel : Option Nat := none) : Instruction slots :=
  .createTokensBy who spec (.constant amount) linkChannel

def Instruction.surveil (who : PlayerSelection slots) (amount : NumberExpr (.player :: slots)) :
    Instruction slots :=
  .withSurveilled who amount .nothing

def Instruction.amass (who : SinglePlayer slots) (subtype : Subtype) (amount : NumberExpr slots) :
    Instruction slots := .withAmassed who subtype amount .nothing

/-- CR 500.10. Each added step after this phase gets a separate enclosing
phase containing only that step. -/
def Instruction.addStepsAfterPhase (who : SinglePlayer slots) (step : BeginningStep)
    (count : NumberExpr slots) : Instruction slots :=
  .repeatPhase who (.beginning step []) count

/-- CR 701.12c is a numerical exchange with two life operands. -/
def Instruction.exchangeLife (left right : SinglePlayer slots) : Instruction slots :=
  .exchange (.values (.life left) (.life right))

/-- The authoring function supplies a name for the result. Only its indexed syntax is stored. -/
def Instruction.bindObject (operation : ObjectOperation slots)
    (body : ObjectOperand (.objectResult :: slots) → Instruction (.objectResult :: slots)) : Instruction slots :=
  .withResult operation (body (.result .boundObject))

/-- Capture exactly this group of object incarnations for the instructions in its scope. -/
def Instruction.bindSelection (objects : ObjectSelection slots) (mode : SelectionMode slots)
    (body : ObjectSelection (.objectsResult :: slots) → Instruction (.objectsResult :: slots)) : Instruction slots :=
  .withSelection objects mode (body (.bound .boundObjects))

/-- CR 701.20a. Keep the selected cards revealed through their relevant text. -/
def Instruction.withRevealed (who : SinglePlayer slots) (objects : ObjectSelection slots)
    (body : ObjectSelection (.objectsResult :: slots) → Instruction (.objectsResult :: slots)) : Instruction slots :=
  .withInspection (.reveal who) objects (body (.bound .boundObjects))

/-- CR 701.20e. Give one player a private look through the relevant text. -/
def Instruction.withLookedAt (who : SinglePlayer slots) (objects : ObjectSelection slots)
    (body : ObjectSelection (.objectsResult :: slots) → Instruction (.objectsResult :: slots)) : Instruction slots :=
  .withInspection (.look who) objects (body (.bound .boundObjects))

/-- Move all groups in one event. Use `withZoneMoves` when later text needs
the exact public successors made by this event (CR 400.7j). -/
def Instruction.moveGroups (groups : List (ObjectSelection slots × MoveDestination))
    (libraryPosition : LibraryPosition (NumberExpr slots) := .belowTop (.constant 0)) : Instruction slots :=
  .withZoneMoves groups .nothing libraryPosition

/-- CR 700.3. Capture the pile assignment as groups of individual references. -/
def Instruction.bindPiles (objects : ObjectSelection slots) (chooser : SinglePlayer slots)
    (count : NumberExpr slots)
    (body : TargetRef (.pilesResult :: slots) .piles → Instruction (.pilesResult :: slots))
    (membership : PileMembership := {}) : Instruction slots :=
  .divideIntoPiles objects chooser count (body .boundPiles) membership

/-- CR 107.1c. An open numerical choice adds no cast or activation target. -/
def Instruction.chooseAnyNumber (chooser : SinglePlayer slots)
    (body : NumberExpr (.numberResult :: slots) → Instruction (.numberResult :: slots)) : Instruction slots :=
  .chooseNumber chooser (.constant 0) none (body (.bound .boundNumber))

/-- Bind the found incarnations to a group for the rest of this search.
An optional search runs its body only when the player elects to search. -/
def Instruction.bindSearch (spec : SearchSpec slots)
    (body : ObjectSelection (.objectsResult :: slots) → Instruction (.objectsResult :: slots)) : Instruction slots :=
  .search spec (body (.bound .boundObjects))

/-- CR 121.3a. The chooser can differ from the player who would draw. -/
def Instruction.mayDraw (chooser recipient : SinglePlayer slots) (count : Nat) : Instruction slots :=
  .ifPaysCost chooser .optional (.draw recipient count) .nothing .nothing

def Instruction.ifPaysMana (who : SinglePlayer slots) (mana : Cost) (paid declined : Instruction slots) : Instruction slots :=
  .ifPaysCost who .optional (.resources {mana}) paid declined

/-- CR 603.12a. An accepted payment contributes one receipt even if the
price represents multiple repetitions. -/
def Instruction.whenPaysCost (who : SinglePlayer slots) (requirement : CostRequirement)
    (cost : ResolutionCost slots) (whenPaid : Bool) (newTargets : List TargetSlot)
    (body : Instruction (newTargets ++ slots)) : Instruction slots :=
  .reflexive (.ifPaysCost who requirement cost .nothing .nothing true)
    (.reflexivePayment whenPaid) true newTargets body

/-- CR 118.12a. Do something unless the player pays the offered cost. -/
def Instruction.unlessPays (who : SinglePlayer slots) (cost : ResolutionCost slots) (effect : Instruction slots) : Instruction slots :=
  .ifPaysCost who .optional cost .nothing effect

def Instruction.putSticker (who : SinglePlayer slots) (dest : ObjectOperand slots) (kind : Option StickerKind := none)
    (optional : Bool := false) (onPlaced : Instruction slots := .nothing) : Instruction slots :=
  .sticker who none dest kind optional onPlaced

def Instruction.moveSticker (who : SinglePlayer slots) (fromObject dest : ObjectOperand slots) (kind : Option StickerKind := none)
    (optional : Bool := false) (onPlaced : Instruction slots := .nothing) : Instruction slots :=
  .sticker who (some fromObject) dest kind optional onPlaced

def Instruction.putCounters (objects : ObjectSelection slots) (kind : CounterKind) (count : Nat) :
    Instruction slots := .putCountersBy objects kind (.constant count)

/-- Capture a player for later instructions, for example a permanent's controller
before it leaves play. A function on the duel's two seats compiles to two data branches. -/
def Instruction.withPlayer (who : SinglePlayer slots) (body : Player → Instruction slots) : Instruction slots :=
  .byPlayer who (body .one) (body .two)

/-- Elaborate a color-dependent instruction into a menu of inspectable branches. -/
def Instruction.chooseAmongColors (who : SinglePlayer slots) (branch : Color → Instruction slots)
    (artifacts : Option (Instruction slots) := none) : Instruction slots :=
  .chooseColor who (branch .white) (branch .blue) (branch .black) (branch .red) (branch .green)
    (artifacts.getD .nothing) artifacts.isSome

def Instruction.continuousEffect (objects : ObjectSelection slots) (change : TemporaryChange)
    (additional : List TemporaryChange := []) (duration : Duration := .indefinite) : Instruction slots :=
  .continuous objects (.fixed change) (additional.map .fixed) duration

def Instruction.untilEndOfTurn (objects : ObjectSelection slots) (change : TemporaryChange)
    (additional : List TemporaryChange := []) : Instruction slots :=
  .continuousEffect objects change additional .untilEndOfTurn

def Instruction.modifyTargetUntilEndOfTurn (slot : TargetRef slots .object) (delta : Stats) :
    Instruction slots := .untilEndOfTurn (.target slot) (.stats delta)

structure AbilityBody where
  targetSlots : List TargetSlot := []
  instructions : List (Instruction targetSlots) := []
  /-- Pairs of target occurrences which explicitly say "other" (CR 115.7e). -/
  distinctSlots : List (Fin targetSlots.length × Fin targetSlots.length) := []
  /-- Amounts evaluated at announcement, one for each divided occurrence in printed order. -/
  divisionTotals : List (NumberExpr []) := []
  deriving DecidableEq, Repr

/-- CR 700.2. Each printed mode owns its target binders and instructions. -/
structure SpellMode where
  body : AbilityBody
  additionalCost : Option ResourceCost := none
  pawprints : Nat := 1
  deriving DecidableEq, Repr

inductive ModeLimit
  | count (minimum maximum : Nat)
  | pawprints (budget : Nat)
  deriving DecidableEq, Repr

structure ModalAbility where
  first : SpellMode
  second : SpellMode
  further : List SpellMode := []
  limit : ModeLimit := .count 1 1
  allowRepeats : Bool := false
  deriving DecidableEq, Repr

/-- One list of zero-based printed mode indices per modal paragraph, in text order. -/
abbrev ModeChoices := List (List Nat)

/-- A declaration supplies one named operand per slot to the authoring function. -/
def TargetBinder (scope : List TargetSlot) : List TargetSlot → Type
  | [] => List (Instruction scope)
  | slot :: rest => TargetRef scope slot.kind → TargetBinder scope rest

private def bindTargetNames (scope : List TargetSlot) : (rest : List TargetSlot) →
    ((i : Fin rest.length) → TargetRef scope rest[i].kind) → TargetBinder scope rest → List (Instruction scope)
  | [], _, ops => ops
  | _ :: rest, ref, body =>
    bindTargetNames scope rest (fun i => ref i.succ) (body (ref ⟨0, Nat.zero_lt_succ _⟩))

/-- Only the resulting typed syntax is stored on a card, stack entry or prompt. -/
def AbilityBody.withTargets (slots : List TargetSlot) (body : TargetBinder slots slots)
    (distinctSlots : List (Fin slots.length × Fin slots.length) := []) : AbilityBody :=
  ⟨slots, bindTargetNames slots slots (fun i => ⟨i.val, by simp [i.isLt, TargetSlot.supports]⟩) body, distinctSlots, []⟩

/-- Two occurrences related by the word "other", with typed operands for both. -/
def AbilityBody.withDifferentTargets (first second : TargetSlot)
    (body : TargetBinder [first,second] [first,second]) : AbilityBody :=
  withTargets [first,second] body [(⟨0,by simp⟩,⟨1,by simp⟩)]

def AbilityBody.withTarget (slot : TargetSlot)
    (body : TargetRef [slot] slot.kind → List (Instruction [slot])) : AbilityBody :=
  withTargets [slot] body

/-- Declare one targeted division. The same typed operand remains available
to subsequent instructions, including when resolution asks for another choice. -/
def AbilityBody.withDivision (range : TargetRange) (domain : DivisionDomain) (total : NumberExpr [])
    (body : TargetRef [.divided range domain] .division → List (Instruction [.divided range domain])) : AbilityBody :=
  {withTarget (.divided range domain) body with divisionTotals := [total]}

abbrev EntryCondition := ControllerCondition

inductive DamageSources | any | controlledByThisController
  deriving DecidableEq, Repr

structure DamageMultiplier where
  sources : DamageSources
  factor : Nat
  sourceFilter : ObjectFilter := .any
  deriving DecidableEq, Repr

inductive LifeRestriction | gain | lose | pay
  deriving DecidableEq, Repr

/-- Match a whole instruction or an individual card draw (CR 121.2a). -/
inductive DrawMatch | individual | multiple (minimum : Nat := 2)
  deriving DecidableEq, Repr

inductive DrawCondition | always | emptyHand | emptyLibrary
  deriving DecidableEq, Repr

inductive DrawPlayer | drawer | controller
  deriving DecidableEq, Repr

inductive DrawInstead
  | draw (who : List DrawPlayer) (count : Nat)
  | loseLife (who : DrawPlayer) (amount : Nat)
  | putTopIntoHand (who : DrawPlayer)
  | win (who : DrawPlayer)
  deriving DecidableEq, Repr

structure DrawReplacement where
  affects : RelativePlayers := .controller
  event : DrawMatch := .individual
  when_ : DrawCondition := .always
  instead : List DrawInstead
  deriving DecidableEq, Repr

/-- CR 701.7b. Apply the change to each matching proposed token, using its
characteristics at creation. Copies keep the proposed copiable face. -/
inductive TokenCreationChange
  | copies (count : Nat)
  | substitute (tokens : List TokenSpec)
  deriving DecidableEq, Repr

structure TokenReplacement where
  affects : RelativePlayers := .controller
  matching : FaceCriterion := .any
  change : TokenCreationChange
  deriving DecidableEq, Repr

inductive CounterRuleAction | forbidPlacement | forbidRemoval | multiplyPlacement (factor : Nat)
  deriving DecidableEq, Repr

structure CounterRule where
  domain : CounterDomain
  kind : Option CounterKind := none
  effectsOnly : Bool := false
  action : CounterRuleAction
  deriving DecidableEq, Repr

inductive EntryPlacer | controller | owner | opponentOfController | specified (p : Player)
  deriving DecidableEq, Repr

structure EntryCounters where
  kind : CounterKind
  count : ObjectQuantity
  placer : EntryPlacer := .controller
  deriving DecidableEq, Repr

inductive EntryDamageQuantity
  | fixedIfDamaged (count : Nat)
  | damageReceived
  deriving DecidableEq, Repr

/-- An entry placement based on damage dealt to the specified players this turn. -/
structure DamageEntryCounters where
  kind : CounterKind
  damaged : RelativePlayers
  quantity : EntryDamageQuantity
  deriving DecidableEq, Repr

inductive HandSizeChange | add (delta : Int) | set (limit : Nat) | unlimited
  deriving DecidableEq, Repr

structure ActivationCost where
  tapGroup : Option TapGroupCost := none
  zoneCosts : List ZoneCost := []
  mana : PrintedManaCost := {}
  tapSource : Bool := false
  untapSource : Bool := false
  life : Nat := 0
  spendCounters : List CounterKind := []
  removeCountersFromSource : List (CounterKind × Nat) := []
  /-- A signed loyalty symbol makes this a loyalty ability, including a zero cost. -/
  loyalty : Option LoyaltySymbol := none
  revealCosts : List RevealCost := []
  deriving DecidableEq, Repr

/-- CR 603.2d. An active effect can add occurrences of abilities of the
matching objects. The optional cause is tested on the original event. -/
structure TriggerIncrease where
  abilitiesOf : ObjectFilter := .any
  controllers : RelativePlayers := .everyone
  cause : Option Trigger := none
  additional : Nat := 1
  deriving DecidableEq, Repr

structure StaticRules where
  entersPrepared : Bool := false
  untapRules : List StaticUntapRule := []
  additionalTriggers : List TriggerIncrease := []
  handSizeChanges : List (RelativePlayers × HandSizeChange) := []
  chooseNameAsEnters : Option FaceCriterion := none
  chooseColorAsEnters : Bool := false
  counterRules : List CounterRule := []
  entersWith : List EntryCounters := []
  entersWithDamage : List DamageEntryCounters := []
  sunburst : Bool := false
  costRules : List CostRule := []
  manaSpending : List (RelativePlayers × ManaSpending) := []
  millMultipliers : List (RelativePlayers × Nat) := []
  lifeGainMultipliers : List (RelativePlayers × Nat) := []
  drawLimits : List (RelativePlayers × Nat) := []
  librarySearchLimits : List (RelativePlayers × Nat) := []
  /-- CR 701.25b. This occurrence permits its controller to inspect extra cards. -/
  additionalSurveilCards : Nat := 0
  drawReplacements : List DrawReplacement := []
  tokenReplacements : List TokenReplacement := []
  lifeRestrictions : List (RelativePlayers × LifeRestriction) := []
  damageRules : List DamageRule := []
  damageMultipliers : List DamageMultiplier := []
  castPermissions : List CastPermission := []
  /-- CR 609.4. These conditions change when a spell may be cast from an already permitted zone. -/
  castAsThoughFlash : List CastCondition := []
  /-- "You may play lands from your graveyard", relative to the source's controller. -/
  playLandsFrom : List LandPermission := []
  additionalLandPlays : Nat := 0
  prohibitions : List Prohibition := []
  entersTappedIf : List EntryCondition := []
  deriving DecidableEq, Repr

/-- CR 113.3. Each kind supplies the data used at its own point in play. -/
inductive AbilityText
  | scoped (scope : AbilityScope) (text : AbilityText)
  | staticRules (rules : StaticRules)
  | castAddition (addition : SpellAddition)
  | splice (onto : FaceCriterion) (price : SpellAdditionPrice)
  | specialAction (action : CardSpecialAction)
  | spell (body : AbilityBody)
  | spellIfPaid (test : SpellAdditionTest) (body : AbilityBody)
  | modalSpell (modes : ModalAbility)
  | modalSpellIfPaid (modes : ModalAbility) (test : SpellAdditionTest) (limit : ModeLimit)
  | activated (cost : ActivationCost) (body : AbilityBody) (timing : ActionTiming := .asInstant)
  | triggered (condition : Trigger) (body : AbilityBody) (interveningIf : Option (RuleCondition []) := none)
  | modalActivated (cost : ActivationCost) (modes : ModalAbility) (timing : ActionTiming := .asInstant)
  | modalTriggered (condition : Trigger) (modes : ModalAbility) (interveningIf : Option (RuleCondition []) := none)
  deriving DecidableEq, Repr

/-- A permanent can have several additive allowances, or an unrestricted one. -/
inductive BlockAllowance | additional (count : Nat) | anyNumber
  deriving DecidableEq, Repr

inductive CombatRestriction
  | minimumAttackers (count : Nat) | minimumBlockers (count : Nat)
  | maximumAttackers (count : Nat) | maximumBlockers (count : Nat)
  | forbidBlocks (blockers : DamageObjectMatch) (attackers : DamageObjectMatch := .any)
  | cannotBlock (attacker : ObjectFilter) | cannotBeBlocked | cannotBeBlockedBy (blocker : ObjectFilter)
  deriving DecidableEq, Repr

/-- CR 113.6 (deck construction). An explicit exception on this card's text. -/
inductive CopyLimit | atMost (copies : Nat) | unlimited
  deriving DecidableEq, Repr

inductive OpeningAbility | beginOnBattlefield | reveal
  deriving DecidableEq, Repr

/-- One copiable outcome of an as-entry choice (CR 208.2b, 707.2). -/
structure EntryForm where
  stats : Stats
  subtypes : List Subtype := []
  keywords : List Keyword := []
  deriving DecidableEq, Repr

inductive AttachmentAbility
  | equip (quality : ObjectFilter := .any) (planeswalker : Bool := false)
  | fortify | reconfigure
  deriving DecidableEq, Repr

/-- A definition may supply the whole characteristic or add to its printed value. -/
inductive DefinedSet (α : Type)
  | exactly (members : List α) | including (members : List α) | all
  deriving DecidableEq, Repr

inductive DefiningKeyword | changeling | devoid
  deriving DecidableEq, Repr

def DefiningKeyword.keyword : DefiningKeyword → Keyword
  | .changeling => .changeling
  | .devoid => .devoid

/-- CR 604.3a. These declarations unconditionally define the source's own
characteristic. Conditional changes and changes to other objects are continuous rules. -/
inductive CharacteristicDefinition
  | keyword (name : DefiningKeyword)
  | colors (value : DefinedSet Color)
  | subtypes (family : SubtypeFamily) (value : DefinedSet Subtype)
  | stats (formula : StatDefinition)
  deriving DecidableEq, Repr

/-- Match the object before it moves. Its owner determines whose private zone
it would enter, even when another player controls the object. -/
structure ZoneMovePattern where
  object : ObjectFilter := .any
  owner : RelativePlayers := .everyone
  fromZone : Option ZoneKind := none
  deriving DecidableEq, Repr

/-- One ordered list on the face covers intrinsic, named, and inline abilities. -/
inductive Ability (α : Type)
  | continuous (rule : ContinuousRule) (grantTime : Option Nat := none)
  | enchant (quality : EnchantQuality)
  /-- “This object can't be enchanted/equipped by …”. Consult the incoming source's derived characteristics. -/
  | rejectsAttachment (sources : ObjectFilter)
  | forbidsAttachment (sources : ObjectFilter) (recipients : EnchantQuality)
  | crew (minimumPower : Nat)
  | attachmentActivation (kind : AttachmentAbility) (cost : ActivationCost)
  | bearerBonus (host : ObjectFilter) (delta : Stats)
  | bearerGrants (host : ObjectFilter) (granted : Ability α)
  | protectsPlayer (who : RelativePlayers) (quality : ProtectionQuality) (link : Option AbilityLink := none)
  | opening (action : OpeningAbility)
  | exileInsteadOfGraveyard (pattern : ZoneMovePattern)
  | counterLimit (kind : CounterKind) (maximum : Nat)
  | deckLimit (limit : CopyLimit)
  | defines (definition : CharacteristicDefinition) (grantedAt : Option Nat := none)
  | chooseEntryForm (first second : EntryForm) (more : List EntryForm := [])
  | chooseOpponentAsEnters
  | circleColors (count : Nat)
  | tapForCircledColors (linked : Bool := true)
  | blockAllowance (allowance : BlockAllowance)
  | combatRestriction (rule : CombatRestriction)
  | combatRequirement (rule : CombatRequirement)
  | combatCost (rule : CombatCostRule)
  | keyword (k : Keyword)
  | graveyardCast (permission : GraveyardCast) (grantedAt : Option Nat := none)
  | cycling (cost : ResourcePrice) (searchFor : Option ObjectFilter := none)
  | stackAlternative (permission : StackCastAlternative) (grantedAt : Option Nat := none)
  | tapForMana (m : Mana) (otherOutputs : List Mana := [])
  | named (key : α) (grantedAt : Option Nat := none)
  | text (definition : AbilityText) (grantedAt : Option Nat := none)
  | linked (link : AbilityLink) (definition : AbilityText)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Ability.defineStats (formula : StatDefinition) (grantedAt : Option Nat := none) : Ability α :=
  .defines (.stats formula) grantedAt

/-- A keyword's rules meaning and a spelled-out definition use identical data. -/
def Ability.definition? : Ability α → Option (CharacteristicDefinition × Option Nat)
  | .defines d time => some (d,time)
  | .keyword .changeling => some (.keyword .changeling,none)
  | .keyword .devoid => some (.keyword .devoid,none)
  | _ => none

def Ability.keyword? : Ability α → Option Keyword
  | .keyword k => some k
  | .defines (.keyword k) _ => some k.keyword
  | _ => none

def Ability.graveyardCast? : Ability α → Option GraveyardCast
  | .graveyardCast permission _ => some permission
  | _ => none

def Ability.stackAlternative? : Ability α → Option StackCastAlternative
  | .stackAlternative permission _ => some permission
  | _ => none

def Ability.link? : Ability α → Option AbilityLink
  | .linked link _ => some link
  | _ => none

def Ability.key? : Ability α → Option α
  | .named key _ => some key
  | _ => none

end Qedh
