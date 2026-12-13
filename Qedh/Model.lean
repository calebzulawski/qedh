import Qedh.Rules.CR202ManaCost
import Qedh.Stickers
import Qedh.Rules.CR500Schedule
import Qedh.Rules.CR700Modes
import Qedh.Rules.CR702SpellAdditionChoices
import Qedh.Rules.CR702HandAbilities

namespace Qedh

/-- Ability identifiers belong to the chosen card vocabulary. The core never
dispatches on a card name. A missing cost differs from a cost of zero. -/
structure Face (α : Type) where
  name : String
  types : List CardType
  /-- CR 201.3. An alternate printing supplies the original English name here. -/
  interchangeableName : Option String := none
  supertypes : List Supertype := []
  subtypes : List Subtype := []
  colors : List Color := []
  cost : Option PrintedManaCost := none
  /-- CR 709.4b. A combined cost can retain its separate printed glyphs. -/
  separateCostGlyphs : Option (List ManaSymbol) := none
  startingLoyalty : StartingNumber := 0
  startingDefense : StartingNumber := 0
  stats : Option Stats := none
  /-- On a starred axis, the numeric part of the printed box is its fixed offset. -/
  starred : List StatAxis := []
  abilities : List (Ability α) := []
  /-- Other simultaneous canonical names, e.g. the other half of a split card. -/
  additionalNames : List String := []
  colorIndicator : List Color := []
  handModifier : Option Int := none
  lifeModifier : Option Int := none
  /-- Colored symbols in printed rules text can differ from the mana an ability produces. -/
  rulesManaSymbols : List ManaSymbol := []
  /-- CR 207.5. Per-copy deck markings belong to the copiable face. -/
  circledColors : List Color := []
  deriving DecidableEq, Repr

/-- CR 716.2b, 721.2b, 723.2b. An inset belongs to the copiable characteristics. -/
structure InsetFace (α : Type) where
  kind : InsetKind
  face : Face α
  deriving DecidableEq, Repr

def Face.rulesName (face : Face α) : String := face.interchangeableName.getD face.name

def Face.isBasicLand (face : Face α) := face.types.contains .land && face.supertypes.contains .basic

/-- CR 201.2a. A nameless object has no name to share with another object. -/
def Face.rulesName? (face : Face α) : Option String :=
  let name := face.rulesName
  if name.isEmpty then none else some name

/-- CR 201.2–3. Nameless objects contribute no name to an intersection. -/
def Face.rulesNames (f : Face α) : List String :=
  (f.rulesName?.toList ++ f.additionalNames.filter (!·.isEmpty)).eraseDups

def Face.hasName (f : Face α) (english : String) := f.rulesNames.contains english

/-- Compare the current canonical names, allowing typographic apostrophes in a supplied list. -/
def Face.hasListedName (f : Face α) (names : List String) : Bool :=
  f.rulesNames.any fun name =>
    let key := EnglishName.canonicalSpelling name
    names.any fun n => EnglishName.canonicalSpelling n == key

def Face.sharesName (f g : Face α) := f.rulesNames.any g.hasName

/-- CR 105.2, 202.2. Printed colors include a color indicator or a token's
specified colors. Derive the colored symbols in the printed cost as well. -/
def Face.baseColors (face : Face α) := Color.normalize (face.colors ++ face.colorIndicator ++ (face.cost.map PrintedManaCost.colors).getD [])

def Face.keywords (face : Face α) : List Keyword :=
  face.abilities.filterMap Ability.keyword?

def Face.manaCostGlyphs (face : Face α) : List ManaSymbol :=
  face.separateCostGlyphs.getD ((face.cost.map PrintedManaCost.glyphs).getD [])

def Face.hasAftermath (face : Face α) : Bool :=
  face.abilities.any (fun a => a.graveyardCast? == some .aftermath)

/-- CR 709.5a–b. The type line applies to both doors, and the copiable
characteristics retain both sets of door text. -/
structure RoomFaces (α : Type) where
  left : Face α
  right : Face α
  deriving DecidableEq, Repr

def RoomFaces.door (faces : RoomFaces α) : Door → Face α
  | .left => faces.left
  | .right => faces.right

def Face.roomFaces? (left right : Face α) : Option (RoomFaces α) := do
  let room := Subtype.classified .enchantment "Room"
  guard (left.subtypes.contains room || right.subtypes.contains room)
  let shared := fun face : Face α => {face with
    types := (left.types ++ right.types).eraseDups
    supertypes := (left.supertypes ++ right.supertypes).eraseDups
    subtypes := (left.subtypes ++ right.subtypes).eraseDups}
  return ⟨shared left, shared right⟩

def Face.tapMana (face : Face α) : List Mana :=
  face.abilities.flatMap fun
    | .tapForMana m alternatives => m :: alternatives
    | .tapForCircledColors true => face.circledColors.map Mana.colored
    | _ => []

/-- CR 114.1–3. The effect supplies at least one ability and may supply a name. -/
structure EmblemDefinition (α : Type) where
  first : Ability α
  additional : List (Ability α) := []
  name : Option String := none
  deriving DecidableEq, Repr

/-- The alternative carries its own Oracle characteristics, including those
inherited by a flipped card. A meld record names its shared back face. -/
inductive OracleLayout | transformingDoubleFaced | split | flip | doubleFaced | meld | adventure | omen | preparation
  deriving DecidableEq, Repr

def OracleLayout.insetKind? : OracleLayout → Option InsetKind
  | .adventure => some .adventure
  | .omen => some .omen
  | .preparation => some .preparation
  | _ => none

structure OracleCardFaces (α : Type) where
  layout : OracleLayout
  front : Face α
  alternative : Face α
  deriving DecidableEq, Repr

/-- A finite table of unique ability identifiers and a default interpretation
for any other identifier in the chosen vocabulary. -/
structure Rulebook (α : Type) where
  entries : List (α × AbilityText)
  unique : (entries.map Prod.fst).Nodup
  defaultText : AbilityText := .staticRules {}
  oracleCards : List (Face α) := []
  oracleCardFaces : List (OracleCardFaces α) := []
  stickerSheets : List (StickerSheet α) := []
  emblems : List (String × EmblemDefinition α) := []
  deriving DecidableEq, Repr

def Rulebook.empty : Rulebook α := { entries := [], unique := by simp }

def Rulebook.lookup [DecidableEq α] (book : Rulebook α) (key : α) : AbilityText :=
  (book.entries.lookup key).getD book.defaultText

/-- CR 702.79a, 702.93a. The condition describes the departing object.
The instruction returns the new object under its owner's control. -/
def AbilityText.returnUnlessMarked (kind : CounterKind) : AbilityText :=
  .triggered (.selfLeaves (some .graveyard) (.neg (.hasCounter kind)))
    {instructions := [.putOnBattlefield .eventArrival (.ownerOf .eventArrival) (counters := [kind])]}

/-- CR 702.40, 702.69. Both keywords use the same copy instruction and
retargeting choice. The number expression specifies when to read the count. -/
def AbilityText.castCopyTrigger (count : NumberExpr []) : AbilityText :=
  .scoped (.only [.stack]) (.triggered .selfCasts {instructions := [.copyTriggeringSpell count true]})

def Ability.text? [DecidableEq α] (book : Rulebook α) : Ability α → Option AbilityText
  | .named key _ => some (book.lookup key)
  | .text definition _ | .linked _ definition => some definition
  | .keyword .persist => some (.returnUnlessMarked .minusOne)
  | .keyword .undying => some (.returnUnlessMarked .plusOne)
  | .keyword .storm => some (.castCopyTrigger (.priorSpellCasts .everyone))
  | .keyword .gravestorm => some (.castCopyTrigger .permanentsToGraveyardThisTurn)
  | .cycling price searchFor => some (AbilityText.cycling price searchFor)
  | .keyword .prowess => some (.scoped (.only [.battlefield])
      (.triggered (.casts .controller (.neg (.hasType .creature)))
        {instructions := [.untilEndOfTurn .source (.stats ⟨1,1⟩)]}))
  | .keyword .exalted => some (.triggered (.attacks {player := .controller, alone := true})
      {instructions := [.untilEndOfTurn (.one .eventSubject) (.stats ⟨1,1⟩)]})
  | .keyword (.afflict n) => some (.triggered (.blocking {kinds := [.becomesBlocked], creature := .thisObject})
      {instructions := [.changeLife (.one (.defendingPlayerOf .source)) (-(n : Int))]})
  | .keyword (.bushido n) => some (.triggered (.blocking {kinds := [.blocks,.becomesBlocked], creature := .thisObject})
      {instructions := [.untilEndOfTurn .source (.stats ⟨n,n⟩)]})
  | .continuous .. | .enchant _ | .rejectsAttachment _ | .forbidsAttachment .. | .crew _ | .attachmentActivation .. | .bearerBonus .. | .bearerGrants .. | .protectsPlayer .. | .defines .. | .chooseEntryForm .. | .chooseOpponentAsEnters | .circleColors _ | .tapForCircledColors _ | .keyword _ | .graveyardCast .. | .stackAlternative .. | .tapForMana .. | .blockAllowance _ | .combatRestriction _ | .combatRequirement _ | .combatCost _ | .exileInsteadOfGraveyard _ | .counterLimit .. | .deckLimit _ | .opening _ => none

/-- CR 702.47. A spell retains the revealed text even when the card that
supplied it leaves the hand during payment. -/
structure SplicedText (α : Type) where
  choice : SpliceChoice
  price : SpellAdditionPrice
  abilities : List (Ability α)
  deriving DecidableEq, Repr

/-- A slot retains its identity across zone changes. Each new object in that slot
gets a new generation (CR 400.7). Lower positions are on top. -/
structure Card (α : Type) where
  printed : Face α
  owner : Player
  place : Place
  position : Nat := 0
  generation : Nat := 0
  tapped : Bool := false
  kind : ObjectKind := .card
  ceased : Bool := false
  phasedOut : Option PhasedOut := none
  lastLoyaltyTurn : Option Nat := none
  /-- Plot belongs to the exiled object. Changing zones clears this designation. -/
  plottedOn : Option Nat := none
  /-- This incarnation arrived as the result of a discard in the given turn. -/
  discardedOn : Option Nat := none
  castingChoice : Option CastingChoice := none
  /-- Casting history is distinct from the choices inherited by a spell copy. -/
  castRecord : Option CastRecord := none
  /-- CR 400.7g. The selected acquired ability continues on this stack
  incarnation at its grant timestamp. It is evaluated in the ability layer. -/
  stackCastGrant : Option StackCastGrant := none
  declaredCost : Option CostDeclaration := none
  /-- The proposal can read these choices before its total cost is locked. -/
  proposedAdditions : List SpellAdditionChoice := []
  splices : List (SplicedText α) := []
  chosenModes : ModeChoices := []
  targetCounts : List Nat := []
  divisions : List TargetDivision := []
  announcedX : Nat := 0
  manaSpentToCast : List Mana := []
  damage : Nat := 0
  regeneration : List (RegenerationRule × ResolutionSubject) := []
  combatEffects : List CombatEffect := []
  counters : List CounterKind := []
  stickers : List (PlacedSticker α) := []
  linkedCardNames : List (AbilityLink × String) := []
  chosenColors : List (Option AbilityLink × Color) := []
  arrivalLinks : List LinkKey := []
  chosenCardNames : List String := []
  chosenSubtypes : List Subtype := []
  chosenPlayer : Option Player := none
  /-- CR 310.9. A designation of this battlefield object, independent of its copiable face. -/
  protector : Option Player := none
  /-- The actual back face if it is up. Copy effects don't change which physical face is up. -/
  backFaceUp : Option (Face α) := none
  /-- Physical back for an explicitly represented transforming card or token.
  Catalogued cards can obtain their back face from the rulebook instead. -/
  transformingBack : Option (Face α) := none
  /-- CR 701.27g, 701.28f. Count both actions on this incarnation. -/
  faceChanges : Nat := 0
  /-- CR 709.1. The physical split card retains the characteristics of each half. -/
  splitRight : Option (Face α) := none
  /-- CR 709.3, 702.102. The announcement or copied spell selects its halves. -/
  splitCast : Option SplitChoice := none
  unlockedDoors : UnlockedDoors := {}
  inset : Option (InsetFace α) := none
  /-- The stack spell's inset identity also applies to copies of that spell. -/
  castInset : Option InsetKind := none
  /-- CR 716.3d. Permission belongs to one exile incarnation and its resolver. -/
  adventuredFor : Option Player := none
  /-- CR 723.3c. Each designation identifies the copy created with it. -/
  preparedSpell : Option Ref := none
  preparedFrom : Option Ref := none
  entryForms : List (Nat × EntryForm) := []
  /-- The witnessed read-ahead amount stays on the proposed entrant until it enters. -/
  startingLore : Option Nat := none
  enteredBattlefieldOn : Option Nat := none
  counterStamps : List (CounterKind × Nat) := []
  attachment : Option Attachment := none
  objectTimestamp : Nat := 0
  attachmentTimestamp : Nat := 0
  /-- Player who has continuously controlled this object since their most recent turn began. -/
  controlledSinceTurnBegan : Option Player := none
  /-- Number of that player's upkeeps already begun when they acquired this permanent. -/
  controlAcquired : PerPlayer (Option Nat) := .both none
  deriving DecidableEq, Repr

def Card.attachedTo (c : Card α) : Option Ref := c.attachment.bind (·.target.ref?)

def Card.roomFaces? (c : Card α) : Option (RoomFaces α) :=
  c.splitRight.bind c.printed.roomFaces?

def RoomFaces.install (faces : RoomFaces α) (c : Card α) : Card α :=
  {c with printed := faces.left, splitRight := some faces.right}

def Card.isToken (c : Card α) := c.kind == .token

def Card.changeCounters (c : Card α) (kind : CounterKind) (delta : Int) : Card α :=
  if delta ≥ 0 then { c with counters := List.replicate delta.toNat kind ++ c.counters }
  else { c with counters := (List.replicate (min (-delta).toNat (c.counters.count kind)) kind).foldl List.erase c.counters }

/-- CR 607.2d. A chosen name belongs to its declaring ability. -/
def Card.namesFor (c : Card α) : Option AbilityLink → List String
  | none => c.chosenCardNames
  | some link => c.linkedCardNames.filterMap fun (writer,name) => if writer == link then some name else none

def Card.rememberName (c : Card α) (link : Option AbilityLink) (name : String) : Card α :=
  match link with
  | none => {c with chosenCardNames := c.chosenCardNames ++ [name]}
  | some l => {c with linkedCardNames := c.linkedCardNames ++ [(l,name)]}

/-- CR 607.2d. The color read by a linked ability belongs to this incarnation. -/
def Card.colorFor (c : Card α) (link : Option AbilityLink) : Option Color :=
  c.chosenColors.lookup link

def Card.rememberColor (c : Card α) (link : Option AbilityLink) (color : Color) : Card α :=
  {c with chosenColors := (link,color) :: c.chosenColors}

/-- CR 613.7k. Retimestamp retained stickers together, in their previous relative order. -/
def Card.enteringStickers (c : Card α) (place : Place) (firstTime : Nat) : List (PlacedSticker α) :=
  if c.stickers.isEmpty || !(place.zone c.owner).isPublic then [] else
    PlacedSticker.retimestamp c.stickers firstTime

def Card.enter (c : Card α) (place : Place) (position : Nat := 0) (castingChoice : Option CastingChoice := none) (firstStickerTime : Nat := 0) (objectTimestamp : Nat := 0) : Card α :=
  { printed := c.printed, kind := c.kind, owner := c.owner, place, position, objectTimestamp, generation := c.generation + 1,
    transformingBack := c.transformingBack
    splitRight := c.splitRight
    inset := c.inset
    unlockedDoors := match c.place, place with
      | .stack .., .battlefield _ =>
        if c.roomFaces?.isSome then
          (c.splitCast.bind SplitChoice.door?).elim {} (fun door => ({} : UnlockedDoors).set door true)
        else {}
      | _, _ => {}
    stickers := c.enteringStickers place firstStickerTime
    backFaceUp := match c.place, place with | .stack .., .battlefield _ => c.backFaceUp | _, _ => none
    divisions := match c.place, place with | .stack .., .battlefield _ => c.divisions | _, _ => []
    targetCounts := match c.place, place with | .stack .., .battlefield _ => c.targetCounts | _, _ => []
    announcedX := match c.place, place with | .stack .., .battlefield _ => c.announcedX | _, _ => 0
    declaredCost := match c.place, place with | .stack .., .battlefield _ => c.declaredCost | _, _ => none
    manaSpentToCast := match c.place, place with | .stack .., .battlefield _ => c.manaSpentToCast | _, _ => []
    castRecord := match c.place, place with | .stack .., .battlefield _ => c.castRecord | _, _ => none
    castingChoice := match c.place, place with
      | _, .stack .. => castingChoice | .stack .., .battlefield _ => c.castingChoice | _, _ => none }

structure Values (α : Type) where
  face : Face α
  controller : Option Player
  /-- CR 202.3b. A back face uses its physical front for mana value until overwritten by a copy effect. -/
  manaValueBasis : Option PrintedManaCost := none
  room : Option (RoomFaces α) := none
  inset : Option (InsetFace α) := none
  deriving DecidableEq, Repr

structure Object (α : Type) where
  ref : Ref
  card : Card α
  values : Values α
  /-- Captured after layer 7b when subsequent effects can change these values. -/
  basePT : Option Stats := none
  deriving DecidableEq, Repr

def Object.zone (o : Object α) : Zone := o.card.place.zone o.card.owner

def Face.manaValue (face : Face α) (x := 0) : Nat :=
  (face.cost.map (fun cost => cost.value x)).getD 0

def Object.manaValue (o : Object α) : Nat :=
  let x := if o.zone == .stack then o.card.announcedX else 0
  o.values.manaValueBasis.elim (o.values.face.manaValue x) (·.value x)

def FaceCriterion.matchesCharacteristics (f : Face α) (manaValue : Nat) : FaceCriterion → Bool
  | .any => true
  | .hasType t => f.types.contains t
  | .hasSupertype t => f.supertypes.contains t
  | .hasSubtype t => f.subtypes.contains t
  | .hasColor c => f.colors.contains c
  | .manaValue v => manaValue == v
  | .neg a => !a.matchesCharacteristics f manaValue
  | .both a b => a.matchesCharacteristics f manaValue && b.matchesCharacteristics f manaValue
  | .either a b => a.matchesCharacteristics f manaValue || b.matchesCharacteristics f manaValue

def Face.startingNumber (f : Face α) : CounterCharacteristic → StartingNumber
  | .loyalty => f.startingLoyalty | .defense => f.startingDefense

/-- CR 306.5 and 310.4. A counter on an object of another type does not confer the characteristic. -/
def Object.counterCharacteristic? (o : Object α) (which : CounterCharacteristic) : Option Nat := do
  guard (o.values.face.types.contains which.cardType)
  if o.zone == .battlefield then return o.card.counters.count which.counter
  return (o.values.face.startingNumber which).eval (if o.zone == .stack then o.card.announcedX else 0)

/-- CR 400.7d, 601.2b, 707.10. Once the proposal locks, the same declaration
can be read on the spell, its copies, and the resulting permanent. -/
def Card.spellAdditions (c : Card α) : List SpellAdditionChoice :=
  c.declaredCost.elim c.proposedAdditions (·.choices.spellAdditions)

def Card.spliceAbilities (c : Card α) : List (Ability α) :=
  c.splices.flatMap SplicedText.abilities

def Card.stackAlternative? (c : Card α) : Option StackCastAlternative :=
  match c.castingChoice with
  | some (.byAction (.usingAlternative _ alternative _)) => some alternative
  | _ => none

/-- CR 702.138b. The cast record survives permanent resolution. A stack
copy inherits decisions about costs but has no cast record of its own. -/
def Card.escaped (c : Card α) : Bool :=
  c.castRecord.any (fun cast => cast.origin == some (.graveyard cast.caster)) &&
    match c.castingChoice with
    | some (.byAction (.fromGraveyard _ (.escape ..))) => true
    | _ => false

def ObjectQuantity.eval (o : Object α) : ObjectQuantity → Nat
  | .fixed n => n
  | .manaValue => o.manaValue
  | .announcedX => o.card.announcedX
  | .spellAdditionCount which => which.eval o.card.spellAdditions
  | .colorsSpentToCast =>
    (o.card.manaSpentToCast.filterMap fun | .colored color => some color | .colorless => none).eraseDups.length
  | .returnedManaValue component =>
    ((o.card.declaredCost.bind (fun cost => cost.zoneChanges.find? (·.component == component))).bind
      PaidZoneChange.returned).elim 0 ReturnedPermanent.manaValue
  | .ifUsedAlternative kind value =>
    if o.card.stackAlternative?.any (·.kind == kind) then value.eval o else 0
  | .ifEscaped n => if o.card.escaped then n else 0
  | .characteristic which => (o.counterCharacteristic? which).getD 0
  | .counters k => o.card.counters.count k

/-- CR 120.1a. The same recipient restriction applies during targeting
and when a resolving effect would deal damage without targeting. -/
def Object.canReceiveDamage (o : Object α) : Bool :=
  o.zone == .battlefield && o.values.face.types.any [CardType.creature,.planeswalker,.battle].contains

/-- CR 208.5 gives a creature with missing power or toughness a value of zero. -/
def Object.creatureStats (o : Object α) : Option Stats :=
  if o.values.face.types.contains .creature then some (o.values.face.stats.getD ⟨0, 0⟩) else none

/-- CR 208.3. A noncreature permanent cannot supply power or toughness.
Elsewhere a noncreature can have a printed P/T box (for example, a Vehicle). -/
def Object.powerToughness (o : Object α) : Option Stats :=
  if o.values.face.types.contains .creature then o.creatureStats
  else if o.zone == .battlefield then none else o.values.face.stats <|>
    (if o.values.face.starred.isEmpty then none else some ⟨0,0⟩)

def Stats.get (pt : Stats) : StatAxis → Int | .power => pt.power | .toughness => pt.toughness

def Object.stat? (o : Object α) (axis : StatAxis) (view := StatView.current) : Option Int := do
  let current ← o.powerToughness
  return (match view with | .current => current | .base => o.basePT.getD current).get axis

abbrev Board (α : Type) := List (Object α)

def Board.lookup (b : Board α) (r : Ref) : Option (Object α) := b.find? (·.ref == r)

/-- CR 723.3c. The permission follows control of the exact prepared permanent. -/
def Object.preparedSource? (copy : Object α) (board : Board α) : Option (Object α) := do
  let source ← copy.card.preparedFrom
  guard (copy.zone == .exile && copy.card.kind == .cardCopy)
  let original ← board.lookup source
  guard (original.zone == .battlefield && original.card.preparedSpell == some copy.ref)
  return original

def Object.canCastPreparedCopy (copy : Object α) (board : Board α) (p : Player) : Bool :=
  (copy.preparedSource? board).any (fun source => source.values.controller == some p)

def Object.canPlayAfterAdventure (o : Object α) (p : Player) : Bool :=
  o.zone == .exile && o.card.adventuredFor == some p

def Board.inZone (b : Board α) (z : Zone) : List (Object α) :=
  orderedBy (fun a b => a.card.position ≤ b.card.position) (b.filter (·.zone == z))

def Board.handCards (b : Board α) (p : Player) : Board α := (b.inZone (.hand p)).filter (·.card.kind == .card)

inductive Layer
  | copy | faceDown | control | text | typeLine | color | ability
  | ptDefine | ptSet | ptModify | ptSwitch
  deriving DecidableEq, Repr

def ObjectFilter.matches (condition : ObjectFilter) (board : Board α) (o : Object α) : Bool :=
  match condition with
  | .colorless => o.values.face.colors.isEmpty
  | .hasColor c => o.values.face.colors.contains c
  | .goaded => o.card.combatEffects.any fun | .goadedBy _ => true | _ => false
  | .hasCounter k => o.card.counters.contains k
  | .backFaceUp => o.zone == .battlefield && o.card.backFaceUp.isSome
  | .hasCounters => !o.card.counters.isEmpty
  | .hasAttached attachment sameController =>
    board.any fun source =>
      source.zone == .battlefield && source.card.attachedTo == some o.ref &&
        (!sameController || source.values.controller == o.values.controller) && attachment.matches board source
  | .castDuring window => o.card.castRecord.any (·.window == window)
  | .castFrom zone => o.card.castRecord.any (fun cast => cast.origin.any (·.kind == zone))
  | .hasInset kind => o.values.inset.any (·.kind == kind)
  | .castAsInset kind => o.zone == .stack && o.card.castInset == some kind
  | .prepared => o.zone == .battlefield && o.card.preparedSpell.isSome
  | .livePreparedCopy => (o.preparedSource? board).isSome
  | .escaped => o.card.escaped
  | .hasCycling => o.values.face.abilities.any fun | .cycling .. => true | _ => false
  | .attachedTo host => (o.card.attachedTo.bind board.lookup).any (host.matches board)
  | .manaValue n => o.manaValue == n
  | .manaValueAtMost n => o.manaValue ≤ n
  | .evenManaValue => o.manaValue % 2 == 0
  | .hasName english => o.values.face.hasName english
  | .nameIn names => o.values.face.hasListedName names
  | .sharesNameWith r => (board.lookup r).any (fun other => o.values.face.sharesName other.values.face)
  | .subtypeChosenBy r => (board.lookup r).any (fun source => source.card.chosenSubtypes.any o.values.face.subtypes.contains)
  | .namedBy r => (board.lookup r).any (fun source => source.card.chosenCardNames.any o.values.face.hasName)
  | .any => true
  | .tapped => o.card.tapped
  | .stickered kind => o.card.stickers.any (fun m => kind.all (· == m.printed.text.kind))
  | .isToken => o.card.isToken
  | .isCard => o.card.kind == .card
  | .ofKind k => o.card.kind == k
  | .ref r => o.ref == r
  | .refs rs => rs.contains o.ref
  | .inZone z => o.zone == z
  | .hasType t => o.values.face.types.contains t
  | .hasSupertype t => o.values.face.supertypes.contains t
  | .hasStats => o.powerToughness.isSome
  | .statAtMost axis view n => (o.stat? axis view).any (· ≤ n)
  | .toughnessAtMost n => o.creatureStats.any (fun pt => pt.toughness ≤ n)
  | .damageAtLeastToughness => o.creatureStats.any (fun pt => pt.toughness ≤ (o.card.damage : Int))
  | .hasKeyword k => o.values.face.keywords.contains k
  | .neg f => !f.matches board o
  | .both left right => left.matches board o && right.matches board o
  | .either l r => l.matches board o || r.matches board o
  | .subtype t => o.values.face.subtypes.contains t
  | .existsOnBoard sub => board.any (sub.matches board)

/-- Operations performed by continuous effects in the implemented fragment. -/
inductive Modification (α : Type)
  | copyFace (face : Face α)
  | copyRoom (faces : RoomFaces α)
  | copyInset (face : Face α) (inset : InsetFace α)
  | insertName (words : String) (after : Nat)
  | setName (name : String)
  | addNames (canonical : List String)
  | grantAbilities (abilities : List (Ability α))
  | setController (p : Player)
  | typeLine (changes : List TypeLineChange)
  | setTypes (types : List CardType)
  | landTypes (change : LandTypeChange)
  | setColors (colors : List Color)
  | addColors (colors : List Color)
  | setAbilities (abilities : List (Ability α))
  | grantKeyword (keyword : Keyword)
  | loseKeyword (keyword : Keyword)
  | entryForm (form : EntryForm)
  | switchStats
  | setStat (axis : StatAxis) (value : Int)
  | setStats (stats : Stats)
  | addStats (delta : Stats)
  deriving DecidableEq, Repr

structure Attack where
  attacker : Ref
  defender : Target
  deriving DecidableEq, Repr

/-- CR 506.7, 508.6–7a. Facts established by a declaration, fixed before
any later effects can remove an attacker or reselect its defender. -/
structure DeclaredAttacks where
  turn : Nat
  player : Player
  attacks : List Attack
  required : List Ref := []
  deriving DecidableEq, Repr

/-- CR 506.4c. An attacker can stay in combat after its defender leaves combat. -/
structure PermanentAttack where
  attacker : Ref
  defender : Ref
  defenderRemoved : Bool := false
  deriving DecidableEq, Repr

structure Block where
  blocker : Ref
  attacker : Ref
  deriving DecidableEq, Repr

/-- A blocking relationship assigned by an effect. Each endpoint can leave
combat independently. Reassigning the same pair starts a fresh relationship. -/
structure AssignedBlock where
  pair : Block
  blockerRemoved : Bool := false
  attackerRemoved : Bool := false
  deriving DecidableEq, Repr

/-- Declarations survive until combat ends. Current participation can change in
the middle of a resolving spell. Keeping both lets rules distinguish “attacked”
from “is attacking”, and a blocked attacker from one with a live blocker. -/
structure CombatState where
  attackers : List Ref := []
  /-- Entered the battlefield attacking during this combat. -/
  enteredAttackers : List Ref := []
  /-- Current attacking roles assigned to permanents already on the battlefield. -/
  assignedAttackers : List Ref := []
  /-- A participating attacker without a permanent destination is currently attacking the defending player. -/
  attackedPermanents : List PermanentAttack := []
  blocks : List Block := []
  /-- Blocking relationships established on entry, separately from declared blocks. -/
  enteringBlocks : List Block := []
  assignedBlocks : List AssignedBlock := []
  /-- Incarnations removed from their original declared or entering roles. -/
  removedCreatures : List Ref := []
  /-- CR 509.3c. An effect can make a creature blocked without assigning a blocker. -/
  blockedByEffects : List Ref := []
  unblockedByEffects : List Ref := []
  /-- A later entrant in the end-of-combat step does not retroactively create a blockers step. -/
  skippedBlockers : Bool := false
  /-- Participants with first or double strike when the first damage step began. -/
  firstStrikers : List Ref := []
  deriving DecidableEq, Repr

structure Hit where
  source : Ref
  target : Target
  amount : Nat
  deriving DecidableEq, Repr

/-- Current decision point. A search records who searches and whose library is
searched. The suspended resolution does not hand anyone ordinary priority. -/
inductive Window
  | priority (holder : Player) | resolving | searching (actor libraryOwner : Player)
  | announcing (caster : Player) | manaPayment (payer : Player) | turnAction
  | ending (part : EarlyEnd)
  | assignBlockerDamage (attackers : List Hit)
  deriving DecidableEq, Repr

/-- Windows where state-based actions may be performed. -/
def Window.checksState : Window → Bool
  | .priority _ | .ending _ => true
  | _ => false

def Window.inBasicPlay : Window → Bool
  | .priority _ | .turnAction | .assignBlockerDamage _ | .searching .. | .manaPayment _ => true
  | _ => false

inductive Outcome | winner (player : Player) | draw
  deriving DecidableEq, Repr

/-- One player can lose life to several sources in one simultaneous damage event. -/
inductive LifeLossCause | effect (source : Ref) | payment | damage (sources : List (Ref × Nat))
  deriving DecidableEq, Repr

/-- Damage amount, source, recipient and combat status for an event receipt. -/
structure DamageReceipt extends Hit where
  combat : Bool
  controller : Option Player
  deriving DecidableEq, Repr

structure DamagePreventionReceipt where
  provider : Ref
  prevented : List DamageReceipt
  deriving DecidableEq, Repr

structure CounterReceipt where
  holder : CounterHolder
  kind : CounterKind
  before : Nat
  after : Nat
  actor : Option Player
  deriving DecidableEq, Repr

inductive BlockEvent
  | blocks (blocker : Ref)
  | blocksCreature (pair : Block)
  | becomesBlocked (attacker : Ref)
  | blockedByCreature (pair : Block)
  | attacksUnblocked (attacker : Ref) (defender : Option Target)
  deriving DecidableEq, Repr

def BlockEvent.kind : BlockEvent → BlockEventKind
  | .blocks _ => .blocks | .blocksCreature _ => .blocksCreature | .becomesBlocked _ => .becomesBlocked
  | .blockedByCreature _ => .blockedByCreature | .attacksUnblocked .. => .attacksUnblocked

def BlockEvent.subject : BlockEvent → Ref
  | .blocks r | .becomesBlocked r | .attacksUnblocked r _ => r
  | .blocksCreature pair => pair.blocker | .blockedByCreature pair => pair.attacker

def BlockEvent.opponent? : BlockEvent → Option Ref
  | .blocksCreature pair => some pair.attacker | .blockedByCreature pair => some pair.blocker
  | _ => none

/-- The occurrence contains no hidden card order. Its cause can still be
identified after the resolving spell or ability leaves the stack. -/
structure ShuffleEvent where
  shuffler : Player
  library : Player
  cause : StackId
  causeController : Player
  deriving DecidableEq, Repr

/-- Common characteristics used by targeting and by events concerning a spell or ability. -/
structure SpellOrAbilityInfo where
  subject : ResolutionSubject
  controller : Player
  targets : List Target := []
  deriving DecidableEq, Repr

abbrev ResolutionEvent := SpellOrAbilityInfo

/-- CR 603.10e. The countered generation and the actual destination describe
one zone change. The cause can itself be a spell or an ability. -/
structure CounteredSpell where
  spell : Ref
  controller : Player
  targets : List Target
  destination : Zone
  cause : Option SpellOrAbilityInfo
  deriving DecidableEq, Repr

/-- The old incarnation, its owner and the destination actually reached. -/
structure CardDeparture where
  card : Ref
  owner : Player
  destination : Zone
  deriving DecidableEq, Repr

/-- The completed move of an existing object, including its actual
destination after replacements (CR 603.6, 614.6). -/
structure ZoneChange where
  previous : Ref
  origin : Zone
  destination : Zone
  owner : Player
  deriving DecidableEq, Repr

def ZoneChange.arrival (change : ZoneChange) : Ref := change.previous.next

/-- CR 603.10a. A visible object moving to a hidden zone is observed by
its previous incarnation. A public arrival uses its resulting object. -/
def ZoneChange.subject (change : ZoneChange) : Ref :=
  if change.destination.isPublic then change.arrival else change.previous

abbrev GraveyardDeparture := CardDeparture
@[match_pattern] abbrev GraveyardDeparture.mk := CardDeparture.mk
abbrev GraveyardDeparture.card (departure : GraveyardDeparture) := CardDeparture.card departure
abbrev GraveyardDeparture.owner (departure : GraveyardDeparture) := CardDeparture.owner departure
abbrev GraveyardDeparture.destination (departure : GraveyardDeparture) := CardDeparture.destination departure

def CounteredSpell.item (fact : CounteredSpell) : SpellOrAbilityInfo :=
  ⟨.spell fact.spell, fact.controller, fact.targets⟩

inductive DiscardCause | ordinary | cycling (activation : Nat)
  deriving DecidableEq, Repr

structure RoomDoorEvent where
  room : Ref
  player : Player
  before : UnlockedDoors
  after : UnlockedDoors
  deriving DecidableEq, Repr

def RoomDoorEvent.unlocked (event : RoomDoorEvent) (door : Door) : Bool :=
  !event.before.has door && event.after.has door

def RoomDoorEvent.fullyUnlocked (event : RoomDoorEvent) : Bool :=
  !event.before.full && event.after.full

/-- The lore count before and after one simultaneous placement on a permanent. -/
structure ChapterAdvance where
  saga : Ref
  before : Nat
  after : Nat
  turn : Nat
  deriving DecidableEq, Repr

inductive GameEvent | stickerPlaced (id : StickerId) (subject : Ref) (kind : StickerKind) (announced : Option (Player × String))
  | resolved (event : ResolutionEvent)
  | roomDoorsChanged (event : RoomDoorEvent)
  | phased (direction : PhaseDirection) (object : Ref) (controller : Player)
  | faceChanged (action : FaceChange) (object : Ref)
  | dayNightChanged (before : Option DayNight) (after : DayNight)
  | becameTarget (item : SpellOrAbilityInfo) (target : Target)
  | spellCountered (fact : CounteredSpell)
  | cardsMilled (player : Player) (cards : List CardDeparture)
  | cardsDiscarded (player : Player) (cards : List CardDeparture) (cause : DiscardCause := .ordinary)
  | cardsLeftGraveyards (cards : List GraveyardDeparture)
  | changedZones (changes : List ZoneChange)
  | blocking (fact : BlockEvent)
  | attackersDeclared (player : Player) (attacks : List Attack)
  | crews (creature vehicle : Ref) | becameCrewed (vehicle : Ref) (crew : List Ref)
  | attachmentChanged (event : AttachmentEvent) (source : Ref) (host : AttachmentTarget)
  | chaosEnsued (planes : List Ref) (planarController : Player)
  | countersChanged (change : CounterReceipt)
  | loreAdvanced (advance : ChapterAdvance)
  | sacrificed (player : Player) (object : Ref) (to : Zone) (counters : List CounterKind)
  | leftBattlefield (object : Ref) (to : Zone) (counters : List CounterKind)
  | enteredBattlefield (object : Ref) | died (object : Ref)
  | stepBegan (active : Player) (step : TurnStep) (start : StepStart := .ordinary) (priorUpkeeps : Nat := 0)
  | tappedForMana (player : Player) (source : Ref) (mana : Mana)
  | tapped (object : Ref) | untapped (object : Ref)
  | tappedForSpellCost (object : Ref) (cause : SpellTapCause)
  | spellCast (player : Player) (spell : Ref) (prior : PerPlayer Nat := .both 0)
  | spellCopied (player : Player) (spell : Ref)
  | castingManaSpent (player : Player) (spell : Ref) (prior : Nat) (spent : List Mana)
  | tokenCreated (player : Player) (token : Ref)
  | revealed (player : Player) (card : Ref)
  | searched (searcher : Player) (zone : Zone)
  | scried (player : Player) (requested looked putOnBottom : Nat)
  | surveilled (player : Player) (looked : Nat) (putInGraveyard : List Ref)
  | explored (event : ExploreEvent)
  | connived (event : ConniveEvent)
  | amassed (event : AmassEvent)
  | proliferated (event : ProliferateEvent)
  | evolved (object : Ref)
  | libraryShuffled (event : ShuffleEvent)
  | cardDrawn (player : Player) (card : Ref) (ordinal : Nat)
  | damageDealt (hits : List DamageReceipt)
  | damagePrevented (receipt : DamagePreventionReceipt)
  | excessDamageDealt (recipient : Ref) (amount : Nat) (hits : List DamageReceipt)
  | lostLife (player : Player) (amount : Nat) (cause : LifeLossCause)
  | gainedLife (player : Player) (amount : Nat) (source : Ref)
  | reflexiveActionOmitted
  | resolvingCost (payer : Option Player) (paid : Bool)
  deriving DecidableEq, Repr

/-- The single object named by these events, in the generation in which the event occurred. -/
def GameEvent.subject? : GameEvent → Option Ref
  | .explored event => some event.object
  | .connived event => some event.object
  | .amassed event => event.army
  | .evolved r => some r
  | .roomDoorsChanged event => some event.room
  | .changedZones [change] => some change.subject
  | .damagePrevented ⟨_, hit :: rest⟩ => do
    let .object r := hit.target | none
    guard (rest.all (·.target == .object r))
    pure r
  | .phased _ object _ => some object
  | .faceChanged _ object => some object
  | .resolved ⟨.spell r, _, _⟩ => some r
  | .becameTarget _ (.object r) => some r
  | .spellCountered fact => some fact.spell
  | .cardsMilled _ [departure] | .cardsDiscarded _ [departure] _ | .cardsLeftGraveyards [departure] => some departure.card
  | .countersChanged ⟨.object r, _, _, _, _⟩ => some r
  | .loreAdvanced advance => some advance.saga
  | .attachmentChanged _ r _ => some r
  | .crews r _ => some r
  | .blocking fact => some fact.subject
  | .attackersDeclared _ [a] => some a.attacker
  | .spellCast _ r _ | .spellCopied _ r | .castingManaSpent _ r .. | .enteredBattlefield r | .leftBattlefield r .. | .sacrificed _ r .. | .died r | .tapped r | .untapped r
  | .tokenCreated _ r | .revealed _ r | .cardDrawn _ r _ | .tappedForMana _ r _ | .tappedForSpellCost r _ => some r
  | _ => none

def GameEvent.castOrCopiedSpell? : GameEvent → Option Ref
  | .spellCast _ r _ | .spellCopied _ r => some r
  | _ => none

/-- CR 400.7e, 603.6. A departure to a public zone identifies exactly one
new generation. On entry the event already names the arriving object. -/
def GameEvent.publicArrival? : GameEvent → Option Ref
  | .surveilled _ _ [card] => some card
  | .changedZones [change] => if change.destination.isPublic then some change.arrival else none
  | .spellCountered fact => if fact.destination.isPublic then some fact.spell.next else none
  | .cardsMilled _ [departure] | .cardsDiscarded _ [departure] _ | .cardsLeftGraveyards [departure] => if departure.destination.isPublic then some departure.card.next else none
  | .leftBattlefield old to _ | .sacrificed _ old to _ => if to.isPublic then some old.next else none
  | .died old => some old.next
  | .enteredBattlefield r => some r
  | _ => none

/-- CR 400.7e. Each member of a simultaneous zone change can be found
independently in its first public destination. -/
def GameEvent.publicArrivals (event : GameEvent) : List Ref :=
  match event with
  | .surveilled _ _ cards => cards
  | .changedZones changes => changes.filterMap fun change =>
    if change.destination.isPublic then some change.arrival else none
  | .cardsMilled _ cards | .cardsDiscarded _ cards _ | .cardsLeftGraveyards cards => cards.filterMap fun c =>
    if c.destination.isPublic then some c.card.next else none
  | _ => event.publicArrival?.toList

def GameEvent.liveArrivals (event : GameEvent) (board : Board α) : List Ref :=
  event.publicArrivals.filter fun r => (board.lookup r).isSome

theorem GameEvent.mem_live_graveyard_arrivals (cards : List GraveyardDeparture) (board : Board α) (r : Ref) :
    r ∈ (GameEvent.cardsLeftGraveyards cards).liveArrivals board ↔
      (∃ c ∈ cards, c.destination.isPublic = true ∧ c.card.next = r) ∧ (board.lookup r).isSome = true := by
  simp [liveArrivals, publicArrivals, List.mem_filterMap]

/-- A grouped declaration names a single defender only if every included
attacker was declared at that defender. -/
def GameEvent.attackedDefender? : GameEvent → Option Target
  | .attackersDeclared _ (first :: rest) =>
    if rest.all (·.defender == first.defender) then some first.defender else none
  | .blocking (.attacksUnblocked _ defender) => defender
  | _ => none

/-- Count identical declarations separately. Changes to unrelated entries on
the derived face do not change this occurrence's identity. -/
structure StateTriggerOccurrence (α : Type) where
  declaration : Ability α
  ordinal : Nat
  original : Nat
  deriving DecidableEq, Repr

inductive AbilityOrigin (α : Type)
  | activation (cost : ActivationCost) (mode : Nat := 0)
  | trigger (condition : Trigger) (event : GameEvent) (interveningIf : Option (RuleCondition []) := none)
  | stateTrigger (condition : RuleCondition []) (occurrence : StateTriggerOccurrence α)
      (interveningIf : Option (RuleCondition []) := none)
  deriving DecidableEq, Repr

/-- CR 400.7f. One Aura as it enchanted the trigger subject. Its attachment
timestamp distinguishes this link from a later attachment of the same object. -/
structure EnchantingAura where
  original : Ref
  attachmentTime : Nat
  arrivedInGraveyard : Bool
  deriving DecidableEq, Repr

def EnchantingAura.current (a : EnchantingAura) : Ref :=
  if a.arrivedInGraveyard then a.original.next else a.original

/-- CR 603.7. A registration exists independently of the object that created
it. The stored source supplies last known information after that object leaves. -/
structure DelayedAbility (α : Type) where
  creator : StackId
  source : Object α
  controller : Player
  condition : Trigger
  lifetime : DelayedLifetime
  body : AbilityBody
  interveningIf : Option (RuleCondition []) := none
  link : Option AbilityLink := none
  /-- X inherited from the cost of the spell or ability that supplied it (CR 107.3m–n). -/
  inheritedX : Nat := 0
  deriving DecidableEq, Repr

/-- The first occurrence is in the trigger origin. For a one-shot registration
the controller can choose any of the simultaneous matches. -/
structure DelayedOrigin where
  creator : StackId
  alternatives : List GameEvent := []
  deriving DecidableEq, Repr

/-- CR 608.2h, 707.10. A copy uses the original decisions and available
payment information, with the face taken from the copiable layer. -/
structure SpellCopySource (α : Type) where
  spell : Object α
  face : Face α
  payments : Board α := []
  room : Option (RoomFaces α) := none
  inset : Option (InsetFace α) := none
  deriving DecidableEq, Repr

/-- The source reference includes its generation. Index selects the occurrence
on its derived face at creation. Identical activations get distinct identities. -/
structure AbilityInstance (α : Type) where
  id : Nat
  source : Ref
  index : Nat
  key : Option α
  controller : Player
  origin : AbilityOrigin α
  program : AbilityProgram
  /-- Public object snapshots retained by this ability, keyed by exact generation. -/
  lastKnown : Board α := []
  declaredCost : Option CostDeclaration := none
  enchantingAuras : List EnchantingAura := []
  delayed : Option DelayedOrigin := none
  targetCounts : List Nat := []
  divisions : List TargetDivision := []
  link : Option AbilityLink := none
  /-- X inherited from the cost of the spell or ability that supplied it (CR 107.3m–n). -/
  inheritedX : Nat := 0
  departedSpell : Option (SpellCopySource α) := none
  /-- Face changes on the source when this ability joined the stack,
  or when its delayed registration was created. -/
  sourceFaceChanges : Nat := 0
  copied : Bool := false
  deriving DecidableEq, Repr

def AbilityOrigin.subject? : AbilityOrigin α → Option Ref
  | .trigger _ event _ => event.subject?
  | _ => none

def GameEvent.revealedCard? : GameEvent → Option Ref
  | .revealed _ card => some card
  | _ => none

def AbilityOrigin.revealedCard? : AbilityOrigin α → Option Ref
  | .trigger _ event _ => event.revealedCard?
  | _ => none

/-- An unplaced one-shot trigger may still have several candidate events.
Only the chosen occurrence continues revealing a card after placement. -/
def AbilityInstance.keepsRevealWhileWaiting (a : AbilityInstance α) (r : Ref) : Bool :=
  a.origin.revealedCard? == some r ||
    a.delayed.any (fun d => d.alternatives.any (fun event => event.revealedCard? == some r))

def AbilityOrigin.triggeringSpell? : AbilityOrigin α → Option Ref
  | .trigger _ event _ => event.castOrCopiedSpell?
  | _ => none

def AbilityOrigin.targetingObject? : AbilityOrigin α → Option StackId
  | .trigger _ (.becameTarget item _) _ => item.subject.stackId?
  | _ => none

def AbilityOrigin.publicArrival? : AbilityOrigin α → Option Ref
  | .trigger _ event _ => event.publicArrival?
  | _ => none

def AbilityOrigin.blockingPartner? : AbilityOrigin α → Option Ref
  | .trigger _ (.blocking fact) _ => fact.opponent?
  | _ => none

def AbilityInstance.costTaps (a : AbilityInstance α) : List Ref :=
  match a.origin with
  | .activation cost _ => if cost.tapGroup.isSome then (a.declaredCost.toList.flatMap (·.choices.tappedForCost)) else []
  | _ => []

/-- CR 608.2k. Identity is determined by the announcement or event alone. -/
def AbilityMention.ref? (a : AbilityInstance α) : AbilityMention → Option Ref
  | .zonePayment component which => do
    let paid ← a.declaredCost
    paid.paymentIdentity? component which
  | .tappedForCost i => a.costTaps[i]?
  | .eventSubject => a.origin.subject?
  | .eventArrival => a.origin.publicArrival?
  | .blockingPartner => a.origin.blockingPartner?
  | .triggeringSpell => a.origin.triggeringSpell?

def AbilityInstance.lastKnownSource (a : AbilityInstance α) := a.lastKnown.lookup a.source

def AbilityInstance.rememberObject (a : AbilityInstance α) (o : Object α) :=
  {a with lastKnown := o :: a.lastKnown.filter (·.ref != o.ref)}

@[simp] theorem AbilityInstance.lookup_rememberObject (a : AbilityInstance α) (o : Object α) :
    (a.rememberObject o).lastKnown.lookup o.ref = some o := by simp [rememberObject,Board.lookup]

def NumberExpr.readsSource : NumberExpr slots → Bool
  | .objectQuantity .source _ | .stickerValue (.onObject .source) _ | .powerOf .source | .statOf .source .. => true
  | .objectQuantity .attachedObject _ | .powerOf .attachedObject | .statOf .attachedObject ..
  | .objectQuantity (.bearer _) _ | .powerOf (.bearer _) | .statOf (.bearer _) .. | .manaSpentToCastSource _ => true
  | .add a b | .multiply a b => a.readsSource || b.readsSource
  | .divide a _ _ => a.readsSource
  | _ => false

def ResolvingChange.readsSource : ResolvingChange (NumberExpr slots) → Bool
  | .fixed _ => false
  | .setStat _ value => value.readsSource
  | .setStats p t => p.readsSource || t.readsSource
  | .adjustStats p t => [p,t].any fun | .plus n | .minus n => n.readsSource

def ResolutionCost.readsSource : ResolutionCost slots → Bool
  | .manaCostOf _ => true
  | .resources _ x => x.readsSource
  | .repeated cost count => cost.readsSource || count.readsSource
  | _ => false

def Instruction.readsSourceCharacteristics : Instruction slots → Bool
  | .noteNumber value _ => value.readsSource
  | .ifLastNoted _ body _ | .withNotedNumber _ body => body.readsSourceCharacteristics
  | .withNumber value body | .withMilled _ value body => value.readsSource || body.readsSourceCharacteristics
  | .withSurveilled .. | .continueSurveil .. => true
  | .explore .. | .connive .. | .withAmassed .. => true
  | .fight .. | .changeFace .. | .detain .. => true
  | .delay .. | .reflexive .. | .finishReflexive .. | .exileObjects .. | .returnToHand .. | .withZoneMoves .. | .nextUntap .. | .additionalPhases .. | .repeatPhase .. | .addBeginningSteps .. | .skipNextCombat .. => true
  | .withCaptured _ _ body => body.readsSourceCharacteristics
  | .withResult (.gainControl ..) _ | .withResult (.move (.bearer _) _) _ | .withResult (.move .attachedObject _) _ => true
  | .offerCardPlays .. | .withCountersPlaced .. | .divideAmong .. | .sacrifice .. | .withSelection .. | .assignBlocks .. | .becomeUnblocked .. | .divideIntoPiles .. | .choosePile .. | .chooseNumber .. => true
  | .withResult _ body => body.readsSourceCharacteristics
  | .sticker _ _ _ _ _ body => body.readsSourceCharacteristics
  | .becomePlotted (.namedBySource _) | .becomeCopy (.namedBySource _) ..
    | .continuous (.namedBySource _) .. | .regeneration (.namedBySource _) _ | .discardCards (.namedBySource _) | .removeFromCombat (.namedBySource _) | .untapObjects (.namedBySource _) | .putCountersBy (.namedBySource _) .. | .mayPutCountersBy (.namedBySource _) .. => true
  | .exchange .. | .multiplyStats .. | .doubleCounters .. | .assignAttacker .. | .tapObjects .. | .requireCombatThisTurn .. | .goad .. | .becomeBlocked .. | .attachOneOf .. | .attachToPlayer .. | .putOnBattlefield .. | .putAttacking .. | .putBlocking .. | .createBlockingTokens .. | .createAttackingTokens .. | .createAttachedTokens .. | .attach .. | .unattach .. | .copyCounters .source .. | .dealDamage .. | .distribute .. => true
  | .becomePlotted (.one _) | .becomeCopy (.one _) ..
    | .continuous (.one _) .. | .regeneration (.one _) _ | .discardCards (.one _) | .removeFromCombat (.one _) | .untapObjects (.one _) | .putCountersBy (.one _) .. | .mayPutCountersBy (.one _) .. => true
  | .becomePlotted (.bearer _) | .becomeCopy (.bearer _) ..
    | .continuous (.bearer _) .. | .regeneration (.bearer _) _ | .discardCards (.bearer _) | .removeFromCombat (.bearer _) | .untapObjects (.bearer _) | .putCountersBy (.bearer _) .. | .mayPutCountersBy (.bearer _) .. => true
  | .continuous _ c cs _ => c.readsSource || cs.any ResolvingChange.readsSource
  | .search .. | .revealCards .. | .withInspection .. | .damageTarget .. | .damagePlayer .. | .putInLibrary .. | .shuffleLibrary .. => true
  | .grantPlayerProtection _ .chosenName _ => true
  | .grantPlayerProtection _ (.chosenColor _) _ => true
  | .chooseColor _ w u b r g artifacts _ =>
    w.readsSourceCharacteristics || u.readsSourceCharacteristics || b.readsSourceCharacteristics ||
      r.readsSourceCharacteristics || g.readsSourceCharacteristics || artifacts.readsSourceCharacteristics
  | .ifPaysCost _ _ cost a b _ => cost.readsSource || a.readsSourceCharacteristics || b.readsSourceCharacteristics
  | .chooseBetween _ a b | .byPlayer _ a b | .sequence a b => a.readsSourceCharacteristics || b.readsSourceCharacteristics
  | .createTokensBy _ _ n _ | .scry _ n | .adjustLife _ _ n | .drawCardsBy _ n | .skipTurns _ n | .addManaAmount _ _ n | .putCountersBy _ _ n | .mayPutCountersBy _ _ n => n.readsSource
  | _ => false

def AbilityOrigin.interveningIf? : AbilityOrigin α → Option (RuleCondition [])
  | .trigger _ _ condition | .stateTrigger _ _ condition => condition
  | .activation .. => none

def AbilityInstance.needsSourceSnapshot (a : AbilityInstance α) :=
  a.origin.interveningIf?.isSome ||
    a.program.possibleBodies.any fun body =>
      !body.targetSlots.isEmpty || body.instructions.any Instruction.readsSourceCharacteristics

/-- Preserve the source for target rechecks and other characteristic reads.
An attached source can also supply its bearer's identity. -/
def AbilityInstance.rememberSource (a : AbilityInstance α) (o : Object α) :=
  if a.needsSourceSnapshot || o.card.attachment.isSome || o.card.protector.isSome then a.rememberObject o else a

structure StackedAbility (α : Type) where
  ability : AbilityInstance α
  targets : List Target
  position : Nat
  /-- CR 701.20a. These exact incarnations stay revealed while the original entry remains. -/
  revealedCards : List Ref := []
  deriving DecidableEq, Repr

/-- CR 405. Spells and noncard abilities share a single top-first ordering. -/
inductive StackObject (α : Type)
  | spell (object : Object α)
  | ability (entry : StackedAbility α)
  deriving DecidableEq, Repr

structure ContinuousSource where
  ref : Ref
  rule : ContinuousRule
  grantTime : Option Nat := none
  deriving DecidableEq, Repr

structure Effect (α : Type) where
  layer : Layer
  timestamp : Nat
  selector : ObjectFilter := .any
  change : Modification α
  characteristicDefining : Bool := false
  duration : Duration := .indefinite
  /-- Snapshot of the resolving object that created this effect, including its chosen targets. -/
  resolvedFrom : Option (StackObject α) := none
  staticSource : Option ContinuousSource := none
  /-- Further operations of this same effect in this layer, in instruction order. -/
  additional : List (Modification α) := []
  deriving DecidableEq, Repr

def Effect.anyChange (e : Effect α) (test : Modification α → Bool) :=
  test e.change || e.additional.any test

structure BoundInstruction where
  slots : List TargetSlot
  op : Instruction slots
  targets : TargetBindings slots
  chosenSticker : Option StickerId := none
  deriving DecidableEq, Repr

/-- A resolution waiting for the owner to order simultaneous arrivals. The
source and bound instructions survive the pause, including invalid target slots. -/
structure GraveyardChoice (α : Type) where
  owner : Player
  cards : List Ref
  origin : StackObject α
  remaining : List BoundInstruction := []
  deriving DecidableEq, Repr

/-- An object referred to on the stack can itself be a noncard ability. -/
inductive DamageSourceChoice | object (ref : Ref) | ability (id : Nat)
  deriving DecidableEq, Repr

structure ActiveDamageRule where
  origin : Ref
  controller : Player
  rule : DamageRule
  duration : Duration
  chosen : Option DamageSourceChoice := none
  /-- CR 609.7a. A chosen permanent spell can become this permanent. -/
  permanent : Option Ref := none
  /-- A resolving prevention shield can bind a specific recipient. -/
  recipient : Option Target := none
  deriving DecidableEq, Repr

structure ReplacementRuleId where
  source : Ref
  ability : Nat
  index : Nat
  deriving DecidableEq, Repr

/-- CR 120.1–2. The original source may have left its zone. -/
structure DamageEvent (α : Type) where
  source : Ref
  characteristics : Option (Object α)
  target : Target
  amount : Nat
  combat : Bool := false
  deriving DecidableEq, Repr

inductive DamageEffectId
  | staticRule (rule : ReplacementRuleId)
  | multiplier (rule : ReplacementRuleId)
  | created (index : Nat)
  | shieldCounter (permanent : Ref)
  | playerProtection (index : Nat)
  deriving DecidableEq, Repr

inductive DamageModification
  | multiply (factor : Nat) | increase (amount : Nat)
  | prevent | preventWith (afterwards : PreventionFollowUp) | preventFixed (amount : Nat)
  | spendPrevention (amount : Nat)
  | useShieldCounter
  | redirect (destination : Target) (remaining : Option Nat)
  deriving DecidableEq, Repr

inductive StaticDamageRule
  | rule (id : ReplacementRuleId) (controller : Player) (rule : DamageRule)
  | multiplier (id : ReplacementRuleId) (controller : Player) (rule : DamageMultiplier)
  | protection (id : DamageEffectId) (source : Ref) (controller : Player) (recipient : Target)
      (quality : ProtectionQuality)
  deriving DecidableEq, Repr

structure DamageOccurrence where
  id : DamageEffectId
  modification : DamageModification
  deriving DecidableEq, Repr

structure DamagePacket (α : Type) where
  event : DamageEvent α
  affected : Player
  unpreventable : Bool
  unused : List DamageOccurrence
  /-- Both portions of a redirected packet inherit its consumed occurrences. -/
  used : List DamageEffectId := []
  deriving DecidableEq, Repr

structure DamageSelection where
  effect : DamageEffectId
  /-- A counter shield or a finite prevention pool can apply to several packets. -/
  packet : Option Nat
  deriving DecidableEq, Repr

structure DamageReplacementOption where
  selection : DamageSelection
  packets : List (Nat × DamageReceipt)
  /-- The amount the player must distribute when several packets can share a pool. -/
  allocation : Option Nat := none
  deriving DecidableEq, Repr

structure PendingPreventionAction where
  source : Ref
  controller : Player
  recipient : Target
  amountPrevented : Nat
  action : PreventionFollowUp
  deriving DecidableEq, Repr

/-- Damage amounts and shield spending are staged until the whole batch is ready. -/
structure PendingDamage (α : Type) where
  before : Board α
  packets : List (DamagePacket α)
  rules : List ActiveDamageRule
  staticRules : List StaticDamageRule := []
  shieldsUsed : List Ref := []
  preventionActions : List PendingPreventionAction := []
  preventions : List DamagePreventionReceipt := []
  resumeWindow : Window
  deriving DecidableEq, Repr

abbrev DrawRuleId := ReplacementRuleId

namespace DrawRuleId
export ReplacementRuleId (mk rec recOn casesOn)
abbrev source (id : DrawRuleId) := ReplacementRuleId.source id
abbrev ability (id : DrawRuleId) := ReplacementRuleId.ability id
abbrev index (id : DrawRuleId) := ReplacementRuleId.index id
end DrawRuleId

structure TokenOccurrence where
  id : ReplacementRuleId
  rule : TokenReplacement
  deriving DecidableEq, Repr

structure TokenCreationGroup (α : Type) where
  creator : Player
  faces : List (Face α)
  remaining : List TokenOccurrence
  /-- A batch copying one Room shares its two copiable door faces. -/
  copiedRoom : Option (RoomFaces α) := none
  copiedInset : Option (InsetFace α) := none
  deriving DecidableEq, Repr

/-- No proposed token has entered while a player is choosing a replacement.
Earlier creators' final proposals stay in the same simultaneous batch. -/
structure TokenCreationChoice (α : Type) where
  current : TokenCreationGroup α
  later : List (TokenCreationGroup α)
  ready : List (Card α)
  plan : TokenEntryPlan
  previousWindow : Window
  deriving DecidableEq, Repr

structure DrawOccurrence where
  id : DrawRuleId
  controller : Player
  rule : DrawReplacement
  deriving DecidableEq, Repr

inductive DrawStage | group (count : Nat) | individual
  deriving DecidableEq, Repr

inductive DrawTask
  | attempt (drawer : Player) (stage : DrawStage) (rules : List DrawOccurrence) (afterDraw : DrawFollowUp)
      (used : List DrawRuleId := [])
  | loseLife (who : Player) (amount : Nat) (source : Ref)
  | putTopIntoHand (who : Player)
  | win (who : Player)
  deriving DecidableEq, Repr

inductive DrawWork
  | original (player : Player) (stage : DrawStage) (afterDraw : DrawFollowUp)
  | descendant (task : DrawTask)
  deriving DecidableEq, Repr

inductive DrawDecision
  | replace (stage : DrawStage) (used : List DrawRuleId) (available : List DrawOccurrence) (options : List DrawRuleId)
  | reveal (card : Ref)
  deriving DecidableEq, Repr

structure DrawChoice where
  player : Player
  question : DrawDecision
  remaining : List DrawWork := []
  deriving DecidableEq, Repr

inductive EntryNameReturn | enterWithCounters (counters : List CounterKind) (attachment : EntryAttachment) (arrivalLink : Option LinkKey := none)
  | enterBlocking (request : EntryBlock) | enterAttacking (request : EntryAttack)
  | finishSpell | finishSpellAttacking (defender : Option Target)
  | resumeInstructions | resumeWithAttachment (target : Option AttachmentTarget)
  deriving DecidableEq, Repr

structure TokenNameRequest where
  index : Nat
  chooser : Player
  criterion : FaceCriterion
  link : Option AbilityLink := none
  deriving DecidableEq, Repr

inductive CardNameUse (α : Type)
  | remember (object : Ref)
  | enter (object : Ref) (controller : Player) (tapped : Bool) (supplied : List String)
      (remaining : List FaceCriterion) (afterEntry : EntryNameReturn)
  | tokens (proposed : List (Card α)) (index : Nat) (remaining : List TokenNameRequest) (plan : TokenEntryPlan := {}) (link : Option AbilityLink := none)
  deriving DecidableEq, Repr

inductive EntryFormUse (α : Type)
  | entering (object : Ref) (controller : Player) (tapped : Bool) (names : List String)
      (selected : List Nat) (afterEntry : EntryNameReturn)
  | tokens (proposed : List (Card α)) (index : Nat) (plan : TokenEntryPlan := {})
  deriving DecidableEq, Repr

/-- A bounded entry choice reuses the same number input as an instruction. -/
inductive EntryNumberUse (α : Type)
  | card (object : Ref) (controller : Player) (tapped : Bool) (names : List String)
      (forms : List Nat) (afterEntry : EntryNameReturn) (host : Option AttachmentTarget) (colors : List Color := [])
  | tokens (proposed : List (Card α)) (index : Nat) (plan : TokenEntryPlan)
  deriving DecidableEq, Repr

inductive AttachmentChoiceUse (α : Type)
  | move (source : Ref)
  | card (object : Ref) (controller : Player) (tapped : Bool) (names : List String) (forms : List Nat)
      (afterEntry : EntryNameReturn) (startingLore : Option Nat := none) (colors : List Color := [])
  | tokens (accepted : List (Card α)) (current : Card α) (remaining : List (Card α)) (plan : TokenEntryPlan)
  deriving DecidableEq, Repr

inductive CombatEntryUse (α assignment : Type)
  | card (object : Ref) (controller : Player) (tapped : Bool) (names : List String)
      (forms : List Nat) (attachment : Option AttachmentTarget) (startingLore : Option Nat := none) (colors : List Color := [])
  | tokens (proposed : List (Card α)) (selected : List assignment) (remaining : List Ref)
  deriving DecidableEq, Repr

inductive AttackingUse (α : Type)
  | entry (continuation : CombatEntryUse α Attack)
  | existing
  deriving DecidableEq, Repr

structure ChoiceBody (result : TargetSlot) where
  slots : List TargetSlot
  op : Instruction (result :: slots)
  outer : TargetBindings slots
  sticker : Option StickerId
  deriving DecidableEq, Repr

abbrev SelectionBody := ChoiceBody .objectsResult
abbrev PileBody := ChoiceBody .pilesResult
abbrev HolderBody := ChoiceBody .holdersResult
abbrev NumberBody := ChoiceBody .numberResult
abbrev DivisionBody := ChoiceBody .divisionResult

def DivisionBody.bind (body : DivisionBody) (shares : List (Target × Nat))
    (valid : (TargetBinding.division shares).fits .divisionResult = true) : BoundInstruction :=
  ⟨.divisionResult :: body.slots, body.op, body.outer.bindDivision shares valid, body.sticker⟩

/-- The options and bounds as they were observed when the instruction was reached. -/
structure DivisionOffer where
  options : List Target
  minimum : Nat
  maximum : Nat
  maximumRecipients : Option Nat := none
  deriving DecidableEq, Repr

def SelectionBody.bind (body : SelectionBody) (refs : List Ref) : BoundInstruction :=
  ⟨.objectsResult :: body.slots, body.op, body.outer.bindObjects refs, body.sticker⟩

def PileBody.bind (body : PileBody) (piles : List (List Ref)) : BoundInstruction :=
  ⟨.pilesResult :: body.slots, body.op, body.outer.bindPiles piles, body.sticker⟩

def HolderBody.bind (body : HolderBody) (holders : List CounterHolder) : BoundInstruction :=
  ⟨.holdersResult :: body.slots, body.op, body.outer.bindHolders holders, body.sticker⟩

def NumberBody.bind (body : NumberBody) (number : Nat) : BoundInstruction :=
  ⟨.numberResult :: body.slots, body.op, body.outer.bindNumber (Int.ofNat number), body.sticker⟩

/-- The resolved search description retains the distinction between an
unqualified quantity, a stated quality, and an undefined quality. -/
structure SearchPlan where
  zone : Zone
  quality : SearchCriterion
  quantity : SearchQuantity
  deriving DecidableEq, Repr

structure OpenSearch where
  plan : SearchPlan
  portion : Option (List Ref)
  deriving DecidableEq, Repr

/-- Each printed request binds its own found cards. Intervening instructions
retain their original order even when CR 701.23h combines the searches. -/
structure LibraryFind where
  quality : SearchCriterion
  quantity : SearchQuantity
  use : SelectionBody
  following : List BoundInstruction := []
  deriving DecidableEq, Repr

structure CombinedSearch where
  owner : Player
  portion : Option (List Ref)
  requests : List LibraryFind
  deriving DecidableEq, Repr

/-- Private inspection at the beginning of a simultaneous library action. -/
structure LibraryLook where
  player : Player
  amount : Nat
  cards : List Ref
  deriving DecidableEq, Repr

/-- Both lists are in eventual top-to-bottom order. The action determines
the destination of the second group. -/
structure LibrarySplit where
  top : List Ref
  rest : List Ref
  deriving DecidableEq, Repr

abbrev LibrarySplit.bottom (split : LibrarySplit) := split.rest

inductive LibrarySplitAction | scry | surveil
  deriving DecidableEq, Repr

/-- Each player inspects their own portion before anyone submits an answer.
Earlier answers are retained privately until every player has chosen. -/
structure PendingLibrarySplit where
  chosen : List (LibraryLook × LibrarySplit)
  current : LibraryLook
  later : List LibraryLook
  after : Option SelectionBody := none
  deriving DecidableEq, Repr

abbrev PendingScry := PendingLibrarySplit
/-- A checked move and its destination after replacements. The reference
identifies the incarnation to move when the common event commits. -/
structure PlannedZoneMove where
  object : Ref
  owner : Player
  destination : Place
  isCard : Bool
  deriving DecidableEq, Repr

inductive OrderedZone | library | graveyard
  deriving DecidableEq, Repr

structure ZoneMoveOrder where
  owner : Player
  zone : OrderedZone
  objects : List Ref
  deriving DecidableEq, Repr

/-- Keep a chosen top-first order separate from the original selection.
The selection order is still used to bind the resulting objects. -/
structure PendingZoneMoves where
  moves : List PlannedZoneMove
  libraryPosition : LibraryPosition Nat
  pending : List ZoneMoveOrder
  ordered : List ZoneMoveOrder := []
  body : SelectionBody
  deriving DecidableEq, Repr

/-- CR 404.3. All owners choose their orders before a simultaneous sacrifice
moves any permanent or generates any departure triggers. -/
inductive GraveyardOrderUse
  | move
  | mill (selected : List Ref)
  | millBatch (selected ordered : List Ref) (remaining : List (Player × List Ref)) (body : Option SelectionBody)
  | discard (selected ordered : List Ref) (remaining : List (Player × List Ref))
  | discardCountingNonlands (selected ordered : List Ref) (remaining : List (Player × List Ref)) (body : NumberBody)
  | sacrifice (player : Player) (permanents ordered : List Ref) (remaining : List (Player × List Ref))
  deriving DecidableEq, Repr

/-- What to do after accepting a finite choice, before continuing the
saved text. Mana production adds the selected units before the saved text resumes. -/
inductive ChoiceContinuation
  | instructions (text : List BoundInstruction)
  | addMana (units : List Mana)
  | changeDoor (room : Ref) (change : DoorChange) (door : Door)
  deriving DecidableEq, Repr

/-- A finite choice binds an answer to its consequence. The branches are
ordinary instruction data with their lexical bindings captured at the offer. -/
structure ChoiceMenu (β : Type) where
  branches : List (β × ChoiceContinuation)
  deriving DecidableEq, Repr

def ChoiceMenu.options (menu : ChoiceMenu β) := menu.branches.map Prod.fst

def ChoiceMenu.select? [DecidableEq β] (menu : ChoiceMenu β) (answer : β) :=
  menu.branches.lookup answer

theorem ChoiceMenu.select_iff [DecidableEq β] (menu : ChoiceMenu β) (answer : β) :
    (menu.select? answer).isSome = true ↔ answer ∈ menu.options := by
  simp only [ChoiceMenu.select?, ChoiceMenu.options, List.lookup_isSome_iff, beq_iff_eq, List.mem_map]
  constructor <;> rintro ⟨pair, member, same⟩ <;> exact ⟨pair, member, same.symm⟩

/-- CR 700.3. A pile assignment is scoped to these distinct eligible objects. -/
structure PileOffer where
  objects : List Ref
  count : Nat
  membership : PileMembership := {}
  deriving DecidableEq, Repr

/-- CR 107.1c, 700.3. A number choice can be unbounded or index existing piles. -/
inductive NumberOffer
  | range (minimum : Nat) (maximum : Option Nat)
  | pile (groups : List (List Ref))
  | oneOf (options : List Nat)
  deriving DecidableEq, Repr

/-- Distinct live objects selected together from the offered domain. -/
structure ObjectGroupOffer where
  options : List Ref
  count : Nat
  deriving DecidableEq, Repr

def ObjectGroupOffer.accepts (offer : ObjectGroupOffer) (refs : List Ref) : Bool :=
  refs.length == offer.count && refs.eraseDups == refs && refs.all offer.options.contains

/-- CR 608.2d. A mixed selection can include distinct permanents and players
without targeting them. The domain is recorded without enumerating subsets. -/
structure HolderGroupOffer where
  options : List CounterHolder
  range : TargetRange := {}
  requiresCounters : Bool := false
  deriving DecidableEq, Repr

def HolderGroupOffer.accepts (offer : HolderGroupOffer) (holders : List CounterHolder) : Bool :=
  offer.range.admits holders.length && decide holders.Nodup && holders.all offer.options.contains

theorem HolderGroupOffer.accepts_iff (offer : HolderGroupOffer) (holders : List CounterHolder) :
    offer.accepts holders = true ↔ offer.range.admits holders.length = true ∧
      holders.Nodup ∧ ∀ holder ∈ holders, holder ∈ offer.options := by
  simp [HolderGroupOffer.accepts, Bool.and_eq_true, List.all_eq_true, and_assoc]

/-- The answer type determines how to present and bind a value. Selecting
a live object additionally requires the same incarnation at answer time. -/
inductive InstructionChoice
  | mana (menu : ChoiceMenu (List Mana))
  | object (menu : ChoiceMenu Ref)
  /-- Select a recorded incarnation from a menu that already used last known information. -/
  | recordedObject (menu : ChoiceMenu Ref)
  | objects (offer : ObjectGroupOffer) (body : SelectionBody)
  | holders (offer : HolderGroupOffer) (body : HolderBody)
  | yesNo (menu : ChoiceMenu Bool)
  | door (menu : ChoiceMenu Door)
  | number (offer : NumberOffer) (body : NumberBody)
  | numberMenu (menu : ChoiceMenu Nat)
  | piles (offer : PileOffer) (body : PileBody)
  deriving DecidableEq, Repr

def InstructionChoice.produceMana (options : List (List Mana)) : InstructionChoice :=
  .mana ⟨options.map fun units => (units, .addMana units)⟩

def InstructionChoice.bindObject (options : List Ref) (body : SelectionBody) : InstructionChoice :=
  .object ⟨options.map fun r => (r, .instructions [body.bind [r]])⟩

/-- Target assignments are collected in bottom-to-top stack order. The
reversed prefix accumulates while the copy batch is still off the stack. -/
structure SpellCopyBatch (α : Type) where
  source : SpellCopySource α
  remaining : Nat
  chosenRev : List (List Target) := []
  deriving DecidableEq, Repr

inductive ColorChoiceUse (α : Type)
  | instructions (menu : ChoiceMenu ColorChoice)
  | entering (object : Ref) (controller : Player) (tapped : Bool) (names : List String)
      (forms : List Nat) (colors : List Color) (afterEntry : EntryNameReturn)
      (host : Option AttachmentTarget) (startingLore : Option Nat)
  | tokens (proposed : List (Card α)) (index : Nat) (link : Option AbilityLink) (plan : TokenEntryPlan)
  deriving DecidableEq, Repr

inductive ResolutionQuestion (α : Type)
  | damageReplacement
  | librarySplit (action : LibrarySplitAction) (batch : PendingLibrarySplit)
  | offerSearch (plan : SearchPlan) (body : SelectionBody)
  | findCards (search : OpenSearch) (body : SelectionBody)
  | findCardGroups (search : CombinedSearch)
  | divide (offer : DivisionOffer) (body : DivisionBody)
  | selectObject (options : List Ref) (body : SelectionBody)
  | entryAttacker (blocker : Ref) (options : List Ref) (use : CombatEntryUse α Block)
  | reselectDefenders (creatures : List Ref) (optional : Bool)
  | entryDefender (options : List Target) (entrant : Ref) (use : AttackingUse α)
  | attachmentOrder (tokens : List (Card α)) (ordered indices : List Nat) (later : List (Player × List Nat))
      (plan : TokenEntryPlan := {})
  | attachmentChoice (options : List AttachmentTarget) (use : AttachmentChoiceUse α)
  | entryForm (options : List EntryForm) (use : EntryFormUse α)
  | entryNumber (options : NumberOffer) (use : EntryNumberUse α)
  | subtype (family : SubtypeFamily) (object : Ref)
  | cardName (criterion : FaceCriterion) (options : List CardNameChoice) (use : CardNameUse α)
  | color (options : List ColorChoice) (use : ColorChoiceUse α)
  | sticker (task : StickerTask) (options : List StickerId) (body : BoundInstruction)
  | namePosition (task : StickerTask) (id : StickerId) (wordCount : Nat) (body : BoundInstruction)
  | drawChoice
  | tokenCreation
  | payMana (cost : Cost) (ifPaid ifDeclined : BoundInstruction)
  | payCost (requirement : CostRequirement) (cost : BoundCost) (ifPaid ifDeclined : BoundInstruction)
  | playLand (land : Ref)
  | castOfferedCard (card : Ref) (zone : Zone) (face : CastFace) (price : CastPrice)
      (castEffect : CardCastEffect := .none) (otherFaces : List CastFace := []) (landOption : Bool := false)
  | castCardCopy (copy : Ref) (price : CastPrice) (faces : List CastFace := [.front])
  | changeTargets (subject : StackId) (change : TargetChange) (optional : Bool) (current : List Target)
  | copyAbilityTargets (original : Nat) (current : List Target)
  | copyTargets (original : Ref) (current : List Target) (batch : Option (SpellCopyBatch α) := none)
  | destruction (object : Ref) (options : List DestructionReplacement) (allowRegeneration : Bool)
  | damageSource (rule : DamageRule) (duration : Duration) (options : List DamageSourceChoice)
  | redistributeLife (players : List Player)
  | libraryOrder (cards : List Ref) (position : LibraryPosition Nat) (ordered : List Ref)
      (later : List (Player × List Ref))
  | shuffleOutcome (library : Player) (held : List Ref)
  | zoneMoveOrder (batch : PendingZoneMoves)
  | graveyardOrder (cards : List Ref) (use : GraveyardOrderUse := .move)
  | instructionChoice (choice : InstructionChoice)
  | manaOutput (symbol : ManaSymbol)
  deriving DecidableEq, Repr

@[match_pattern] abbrev ResolutionQuestion.scry (batch : PendingScry) : ResolutionQuestion α :=
  .librarySplit .scry batch

@[match_pattern] abbrev ResolutionQuestion.castFromExile (card : Ref) (face : CastFace) (price : CastPrice) : ResolutionQuestion α :=
  .castOfferedCard card .exile face price

structure ResolutionPrompt (α : Type) where
  owner : Player
  question : ResolutionQuestion α
  origin : StackObject α
  remaining : List BoundInstruction := []
  deriving DecidableEq, Repr

/-- CR 610.3. The exact relocated object and the event that will return it. -/
structure ZoneReturn where
  untilLeaves : Ref
  object : Ref
  returnTo : Place
  deriving DecidableEq, Repr

/-- Choices made by the returning permanent’s controller as it enters. -/
structure ReturnEntryChoice where
  object : Ref
  player : Player
  names : List String := []
  forms : List Nat := []
  attachTo : Option AttachmentTarget := none
  startingLore : Option Nat := none
  colors : List Color := []
  deriving DecidableEq, Repr

inductive InspectionAudience
  | everyone
  | player (viewer : Player)
  deriving DecidableEq, Repr

/-- CR 701.20a,e. A grant covers the exact incarnations inspected within
one part of an effect. Nested grants end independently. -/
structure InspectionScope where
  id : Nat
  item : StackId
  audience : InspectionAudience
  cards : List Ref
  deriving DecidableEq, Repr

/-- CR 603.12. Only matching events from the currently executing action are
retained. Each match keeps the relevant information from its event board. -/
structure ReflexiveScope (α : Type) where
  creator : StackId
  source : Object α
  controller : Player
  condition : Trigger
  whenOccurs : Bool
  occurrences : List (GameEvent × Board α) := []
  deriving DecidableEq, Repr

/-- Facts about actions and events in the current turn. -/
structure TurnActivity where
  damageReceived : PerPlayer Nat := .both 0
  lifeLost : PerPlayer Nat := .both 0
  /-- Indexed by the controller of the source at the time of combat damage to a player. -/
  combatDamageTypes : PerPlayer (List Subtype) := .both []
  /-- CR 700.10. Sources of successful activations, by incarnation. -/
  activationSources : List Ref := []
  deriving DecidableEq, Repr

structure State (α : Type) extends CombatState where
  cards : List (Card α)
  /-- CR 607.2e. Resolution notes can be written after the source leaves play. -/
  linkedInformation : List (LinkKey × LinkedValue) := []
  /-- Most recent declaration first. Creatures entering attacking have no declaration. -/
  attackHistory : List DeclaredAttacks := []
  /-- CR 508.5. The latest defending player per attacking incarnation, including a known absence. -/
  lastDefendingPlayers : List (Ref × Option Player) := []
  effects : List (Effect α) := []
  durationWatches : List DurationWatch := []
  /-- CR 704.5k. Timestamps of world acquisitions. A preexisting world without an entry has timestamp zero. -/
  worldTenures : List (Ref × Nat) := []
  /-- CR 702.16p. Each active grant remembers which attachments qualified when it began. -/
  attachmentProtection : List (AttachmentProtectionGrant × List AttachmentOccurrence) := []
  stickerSheets : PerPlayer (List (StickerSheet α)) := .both []
  active : Player := .one
  step : TurnStep := .precombatMain
  turn : Nat := 1
  turnOrder : Option TurnRecord := none
  turnPhases : TurnPhases := {}
  phasingDone : Bool := false
  /-- Count actual upkeep beginnings for each player across consecutive and extra turns. -/
  upkeepsStarted : PerPlayer Nat := .both 0
  nextUntapRules : PerPlayer (List UntapRule) := .both []
  passed : Bool := false
  /-- Permanents dealt positive damage by a source with deathtouch since the last SBA check. -/
  deathtouchDamage : List Ref := []
  damageRules : List ActiveDamageRule := []
  playerProtections : List PlayerProtection := []
  damageChoice : Option (PendingDamage α) := none
  resolutionPrompt : Option (ResolutionPrompt α) := none
  inspections : List InspectionScope := []
  reflexiveScopes : List (ReflexiveScope α) := []
  /-- Public objects that left the visible board during resolution. A continuation
  can still read their last known characteristics. -/
  resolutionDepartures : Board α := []
  /-- Public payment objects retained by each spell, keyed by the spell generation. -/
  spellPaymentObjects : List (Ref × Board α) := []
  stackAbilities : List (StackedAbility α) := []
  /-- CR 725. Stack abilities in exile await the next state-based check. -/
  exiledAbilities : List (StackedAbility α) := []
  /-- The resolving spell can still execute text or suspend after exiling itself. -/
  endingAfterResolution : Option EarlyEnd := none
  waiting : List (AbilityInstance α) := []
  /-- The remaining members of an APNAP placement already in progress. -/
  placingTriggerIds : List Nat := []
  delayedAbilities : List (DelayedAbility α) := []
  zoneReturns : List ZoneReturn := []
  /-- Entry witnesses are scoped to the current move. An unanswerable or invalid
  choice rejects the entire transition, including any partial batch. -/
  returnInputs : Option (List ReturnEntryChoice) := some []
  nextAbilityId : Nat := 0
  baseMaximumHandSize : PerPlayer Int := .both 7
  drawsThisTurn : PerPlayer Nat := .both 0
  spellsCastThisTurn : PerPlayer Nat := .both 0
  dayNight : Option DayNight := none
  /-- Only the previous active player's casts feed the untap check. -/
  previousTurnSpellCount : Option Nat := none
  /-- Each untap step performs its day/night check once, before untapping. -/
  dayNightChecked : Bool := false
  manaSpentCastingThisTurn : PerPlayer Nat := .both 0
  permanentsToGraveyardThisTurn : Nat := 0
  creatureDeathsThisTurn : Nat := 0
  turnActivity : TurnActivity := {}
  drawChoice : Option DrawChoice := none
  tokenChoice : Option (TokenCreationChoice α) := none
  failedDraw : PerPlayer Bool := .both false
  window : Window := .priority .one
  mana : PerPlayer (List Mana) := .both []
  life : PerPlayer Int := .both 20
  playerCounters : PerPlayer (List CounterKind) := .both []
  landsPlayed : PerPlayer Nat := .both 0
  landLimit : PerPlayer Nat := .both 1
  outcome : Option Outcome := none
  deriving DecidableEq, Repr

/-- Older or abbreviated positions after ordinary combat may have a declaration
but no explicit phase history. A nonempty attack proves the blockers step occurred.
Without that evidence the earlier blocker and damage windows remain unknown. -/
def State.currentTurnPhases (s : State α) : TurnPhases :=
  if s.turnPhases.firstCombat.isNone && s.turnPhases.plan.isNone &&
      [.postcombatMain,Phase.ending].contains s.step.phase then
    let declared := s.attackHistory.any fun d => d.turn == s.turn && !d.attacks.isEmpty
    {s.turnPhases with firstCombat := some (if declared then .played true else .unrecordedBlocks)}
  else s.turnPhases

def State.currentTurnRecord (s : State α) : TurnRecord :=
  s.turnOrder.getD (TurnRecord.alternating s.active s.turn)

/-- The current procedure, including a suspended spell's origin and its
remaining instructions. A search can admit a cast while it awaits found cards. -/
inductive GameProcedure (α : Type)
  | finished (outcome : Outcome)
  | damage (choice : PendingDamage α) (enclosing : Option (ResolutionPrompt α))
  | tokens (choice : TokenCreationChoice α) (enclosing : Option (ResolutionPrompt α))
  | draw (choice : DrawChoice) (enclosing : Option (ResolutionPrompt α))
  | instructions (prompt : ResolutionPrompt α)
  | searching (actor library : Player) (enclosing : Option (ResolutionPrompt α))
  | openWindow (window : Window)
  deriving DecidableEq, Repr

def State.procedure (s : State α) : GameProcedure α :=
  match s.outcome, s.damageChoice, s.tokenChoice, s.drawChoice with
  | some outcome, _, _, _ => .finished outcome
  | _, some choice, _, _ => .damage choice s.resolutionPrompt
  | _, _, some choice, _ => .tokens choice s.resolutionPrompt
  | _, _, _, some choice => .draw choice s.resolutionPrompt
  | none, none, none, none => match s.window, s.resolutionPrompt with
    | .resolving, some prompt => .instructions prompt
    | .searching p library, prompt => .searching p library prompt
    | window, _ => .openWindow window

def GameProcedure.allowsBasicPlay : GameProcedure α → Bool
  | .searching .. => true
  | .openWindow w => w.inBasicPlay
  | _ => false

def GameProcedure.awaitingInput : GameProcedure α → Bool
  | .damage .. | .tokens .. | .draw .. | .instructions .. | .searching .. => true
  | .finished _ | .openWindow _ => false

def GameProcedure.priorityDue? : GameProcedure α → Option Player
  | .openWindow (.priority p) => some p
  | _ => none

theorem State.priorityDue_iff (s : State α) (p : Player) :
    s.procedure.priorityDue? = some p ↔ s.outcome = none ∧ s.tokenChoice = none ∧
      s.drawChoice = none ∧ s.damageChoice = none ∧ s.window = .priority p := by
  cases o : s.outcome <;> cases t : s.tokenChoice <;> cases d : s.drawChoice <;> cases hit : s.damageChoice <;>
    simp [procedure, GameProcedure.priorityDue?, o, t, d, hit]
  cases s.window <;> cases s.resolutionPrompt <;> simp

def State.sticker? (s : State α) (id : StickerId) : Option (Sticker α) := do
  let sheet ← (s.stickerSheets id.owner)[id.sheet]?
  sheet.stickers[id.index]?

/-- The graveyard-specific view used by earlier replay clients. -/
def State.graveyardChoice (s : State α) : Option (GraveyardChoice α) := do
  let pending ← s.resolutionPrompt
  let .graveyardOrder cards _ := pending.question | none
  return ⟨pending.owner, cards, pending.origin, pending.remaining⟩

def State.phase (s : State α) := s.step.phase

def Subtype.basicMana : Subtype → Option Mana
  | .classified .land "Plains" => some (.colored .white)
  | .classified .land "Island" => some (.colored .blue)
  | .classified .land "Swamp" => some (.colored .black)
  | .classified .land "Mountain" => some (.colored .red)
  | .classified .land "Forest" => some (.colored .green)
  | _ => none

/-- CR 109.4c/e/f/g. These command-zone objects are controlled by their owner.
Planechase assigns its planar controller separately. -/
def Card.baseController (c : Card α) : Option Player :=
  if c.place == .command && (c.kind == .emblem ||
      c.printed.types.any [CardType.vanguard, .scheme, .conspiracy].contains)
  then some c.owner else c.place.controller

/-- CR 712.6. A nonmodal card presents its back only on the stack or battlefield. -/
def Card.visibleBack? (c : Card α) : Option (Face α) :=
  match c.place with
  | .stack .. | .battlefield _ => c.backFaceUp
  | _ => none

/-- CR 709.3b, 709.4, 702.102b. The two halves contribute separate names
and glyphs, while their printed costs combine for payment and mana value. -/
def Face.combineSplit (left right : Face α) : Face α :=
  {left with
    additionalNames := left.additionalNames ++ right.rulesNames
    types := (left.types ++ right.types).eraseDups
    supertypes := (left.supertypes ++ right.supertypes).eraseDups
    subtypes := (left.subtypes ++ right.subtypes).eraseDups
    colors := left.baseColors ++ right.baseColors
    colorIndicator := []
    cost := match left.cost, right.cost with
      | some a, some b => some (a.combine b)
      | some a, none => some a
      | none, other => other
    separateCostGlyphs := some (left.manaCostGlyphs ++ right.manaCostGlyphs)
    abilities := left.abilities ++ right.abilities
    rulesManaSymbols := left.rulesManaSymbols ++ right.rulesManaSymbols
    circledColors := left.circledColors ++ right.circledColors}

def Card.splitFace? (c : Card α) (halves : SplitChoice) : Option (Face α) :=
  if let some faces := c.roomFaces? then
    (halves.door?).map faces.door
  else
    c.splitRight.map fun right => match halves with
      | .left => c.printed
      | .right => right
      | .fused => c.printed.combineSplit right

def RoomFaces.combined (faces : RoomFaces α) : Face α :=
  faces.left.combineSplit faces.right

def RoomFaces.lockedFace (faces : RoomFaces α) : Face α :=
  {name := "", types := faces.left.types, subtypes := faces.left.subtypes, supertypes := faces.left.supertypes}

/-- CR 709.5. Locked doors on the battlefield contribute no name, cost
or text. The shared type line remains active with either designation. -/
def RoomFaces.visible (faces : RoomFaces α) (place : Place) (doors : UnlockedDoors)
    (cast : Option SplitChoice) : Face α :=
  match place with
  | .battlefield _ =>
    match doors.left, doors.right with
    | true, true => faces.combined
    | true, false => faces.left
    | false, true => faces.right
    | false, false => faces.lockedFace
  | .stack .. => faces.door ((cast.bind SplitChoice.door?).getD .left)
  | _ => faces.combined

def Card.characteristicFace (c : Card α) : Face α :=
  if let some inset := c.inset then
    if (c.place.zone c.owner) == .stack && c.castInset == some inset.kind then inset.face
    else c.printed
  else
  if let some faces := c.roomFaces? then faces.visible c.place c.unlockedDoors c.splitCast else
  match c.splitRight with
  | none => c.visibleBack?.getD c.printed
  | some right => match c.place with
    | .stack .. => match c.splitCast with
      | some .right => right
      | some .fused => c.printed.combineSplit right
      | _ => c.printed
    | _ => c.printed.combineSplit right

def Card.baseObject (c : Card α) (slot : Nat) : Object α :=
  let face := c.characteristicFace
  let values : Values α :=
    { face := {face with colors := face.baseColors}
      controller := c.baseController
      manaValueBasis := c.visibleBack?.map fun _ => c.printed.cost.getD {}
      room := c.roomFaces?
      inset := c.inset.filter (fun _ => (c.place.zone c.owner) != .stack || c.castInset.isNone) }
  {ref := ⟨slot, c.generation⟩, card := c, values}

/-- The reference can describe the previous incarnation in a look-back event.
Queries about current visibility additionally check the live board. -/
def State.hasRevealGrant (s : State α) (r : Ref) : Bool :=
  s.inspections.any (fun scope => scope.audience == .everyone && scope.cards.contains r) ||
    s.waiting.any (·.keepsRevealWhileWaiting r) || s.stackAbilities.any (·.revealedCards.contains r) ||
    s.cards.any (fun c => !c.ceased && c.place.zone c.owner == .stack && c.castRecord.isSome &&
      c.declaredCost.any (fun cost => cost.revealPayments.any (·.cards.contains r)))

def State.hasInspection (s : State α) (r : Ref) : Bool :=
  s.inspections.any (fun scope => scope.audience != .everyone && scope.cards.contains r) || s.hasRevealGrant r

def State.baseBoard (s : State α) : Board α :=
  s.cards.zipIdx.filterMap fun (c, i) => if c.ceased || c.phasedOut.isSome then none else some (c.baseObject i)

end Qedh
