import Qedh.Rules.CR202ManaCost
import Qedh.Stickers
import Qedh.Rules.CR500Schedule
import Qedh.Rules.CR700Modes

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

def Ability.text? [DecidableEq α] (book : Rulebook α) : Ability α → Option AbilityText
  | .named key _ => some (book.lookup key)
  | .text definition _ | .linked _ definition => some definition
  | .keyword .persist => some (.returnUnlessMarked .minusOne)
  | .keyword .undying => some (.returnUnlessMarked .plusOne)
  | .keyword (.afflict n) => some (.triggered (.blocking {kinds := [.becomesBlocked], creature := .thisObject})
      {instructions := [.changeLife (.one (.defendingPlayerOf .source)) (-(n : Int))]})
  | .keyword (.bushido n) => some (.triggered (.blocking {kinds := [.blocks,.becomesBlocked], creature := .thisObject})
      {instructions := [.untilEndOfTurn .source (.stats ⟨n,n⟩)]})
  | .continuous .. | .enchant _ | .rejectsAttachment _ | .forbidsAttachment .. | .crew _ | .attachmentActivation .. | .bearerBonus .. | .bearerGrants .. | .defines .. | .chooseEntryForm .. | .chooseOpponentAsEnters | .circleColors _ | .tapForCircledColors _ | .keyword _ | .tapForMana .. | .blockAllowance _ | .combatRestriction _ | .combatRequirement _ | .combatCost _ | .exileInsteadOfGraveyard _ | .counterLimit .. | .deckLimit _ | .opening _ => none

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
  lastLoyaltyTurn : Option Nat := none
  /-- Plot belongs to the exiled object. Changing zones clears this designation. -/
  plottedOn : Option Nat := none
  castingChoice : Option CastingChoice := none
  /-- Casting history is distinct from the choices inherited by a spell copy. -/
  castRecord : Option CastRecord := none
  declaredCost : Option CostDeclaration := none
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
  arrivalLinks : List LinkKey := []
  chosenCardNames : List String := []
  chosenSubtypes : List Subtype := []
  chosenPlayer : Option Player := none
  /-- CR 310.9. A designation of this battlefield object, independent of its copiable face. -/
  protector : Option Player := none
  /-- The face actually cast transformed, retained from the stack onto the battlefield. -/
  backFaceUp : Option (Face α) := none
  entryForms : List (Nat × EntryForm) := []
  counterStamps : List (CounterKind × Nat) := []
  attachment : Option Attachment := none
  objectTimestamp : Nat := 0
  attachmentTimestamp : Nat := 0
  /-- Player who has continuously controlled this object since their most recent turn began. -/
  controlledSinceTurnBegan : Option Player := none
  deriving DecidableEq, Repr

def Card.attachedTo (c : Card α) : Option Ref := c.attachment.bind (·.target.ref?)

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

/-- CR 613.7k. Retimestamp retained stickers together, in their previous relative order. -/
def Card.enteringStickers (c : Card α) (place : Place) (firstTime : Nat) : List (PlacedSticker α) :=
  if c.stickers.isEmpty || !(place.zone c.owner).isPublic then [] else
    PlacedSticker.retimestamp c.stickers firstTime

def Card.enter (c : Card α) (place : Place) (position : Nat := 0) (castingChoice : Option CastingChoice := none) (firstStickerTime : Nat := 0) (objectTimestamp : Nat := 0) : Card α :=
  { printed := c.printed, kind := c.kind, owner := c.owner, place, position, objectTimestamp, generation := c.generation + 1,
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

def Face.startingNumber (f : Face α) : CounterCharacteristic → StartingNumber
  | .loyalty => f.startingLoyalty | .defense => f.startingDefense

/-- CR 306.5 and 310.4. A counter on an object of another type does not confer the characteristic. -/
def Object.counterCharacteristic? (o : Object α) (which : CounterCharacteristic) : Option Nat := do
  guard (o.values.face.types.contains which.cardType)
  if o.zone == .battlefield then return o.card.counters.count which.counter
  return (o.values.face.startingNumber which).eval (if o.zone == .stack then o.card.announcedX else 0)

def ObjectQuantity.eval (o : Object α) : ObjectQuantity → Nat
  | .fixed n => n
  | .manaValue => o.manaValue
  | .announcedX => o.card.announcedX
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
  | .castDuring window => o.card.castRecord.any (·.window == window)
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

/-- CR 508.6–7a. Facts established by one nonempty declaration, fixed before
any later effects can remove an attacker or reselect its defender. -/
structure DeclaredAttacks where
  turn : Nat
  player : Player
  attacks : List Attack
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

/-- Damage that was actually dealt, after prevention and redirection. -/
structure DamageReceipt extends Hit where
  combat : Bool
  controller : Option Player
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

abbrev GraveyardDeparture := CardDeparture
@[match_pattern] abbrev GraveyardDeparture.mk := CardDeparture.mk
abbrev GraveyardDeparture.card (departure : GraveyardDeparture) := CardDeparture.card departure
abbrev GraveyardDeparture.owner (departure : GraveyardDeparture) := CardDeparture.owner departure
abbrev GraveyardDeparture.destination (departure : GraveyardDeparture) := CardDeparture.destination departure

def CounteredSpell.item (fact : CounteredSpell) : SpellOrAbilityInfo :=
  ⟨.spell fact.spell, fact.controller, fact.targets⟩

inductive GameEvent | stickerPlaced (id : StickerId) (subject : Ref) (kind : StickerKind) (announced : Option (Player × String))
  | resolved (event : ResolutionEvent)
  | spellCountered (fact : CounteredSpell)
  | cardsMilled (player : Player) (cards : List CardDeparture)
  | cardsDiscarded (player : Player) (cards : List CardDeparture)
  | cardsLeftGraveyards (cards : List GraveyardDeparture)
  | blocking (fact : BlockEvent)
  | attackersDeclared (player : Player) (attacks : List Attack)
  | crews (creature vehicle : Ref) | becameCrewed (vehicle : Ref) (crew : List Ref)
  | attachmentChanged (event : AttachmentEvent) (source : Ref) (host : AttachmentTarget)
  | chaosEnsued (planes : List Ref) (planarController : Player)
  | countersChanged (change : CounterReceipt)
  | sacrificed (player : Player) (object : Ref) (to : Zone) (counters : List CounterKind)
  | leftBattlefield (object : Ref) (to : Zone) (counters : List CounterKind)
  | enteredBattlefield (object : Ref) | died (object : Ref)
  | stepBegan (active : Player) (step : TurnStep) (start : StepStart := .ordinary) (priorUpkeeps : Nat := 0)
  | tappedForMana (player : Player) (source : Ref) (mana : Mana) | untapped (object : Ref)
  | spellCast (player : Player) (spell : Ref) | tokenCreated (player : Player) (token : Ref)
  | revealed (player : Player) (card : Ref)
  | searched (searcher : Player) (zone : Zone)
  | scried (player : Player) (requested looked putOnBottom : Nat)
  | libraryShuffled (event : ShuffleEvent)
  | cardDrawn (player : Player) (card : Ref) (ordinal : Nat)
  | damageDealt (hits : List DamageReceipt)
  | excessDamageDealt (recipient : Ref) (amount : Nat) (hits : List DamageReceipt)
  | lostLife (player : Player) (amount : Nat) (cause : LifeLossCause)
  | gainedLife (player : Player) (amount : Nat) (source : Ref)
  deriving DecidableEq, Repr

/-- The single object named by these events, in the generation in which the event occurred. -/
def GameEvent.subject? : GameEvent → Option Ref
  | .resolved ⟨.spell r, _, _⟩ => some r
  | .spellCountered fact => some fact.spell
  | .cardsMilled _ [departure] | .cardsDiscarded _ [departure] | .cardsLeftGraveyards [departure] => some departure.card
  | .countersChanged ⟨.object r, _, _, _, _⟩ => some r
  | .attachmentChanged _ r _ => some r
  | .blocking fact => some fact.subject
  | .attackersDeclared _ [a] => some a.attacker
  | .spellCast _ r | .enteredBattlefield r | .leftBattlefield r .. | .sacrificed _ r .. | .died r | .untapped r
  | .tokenCreated _ r | .revealed _ r | .cardDrawn _ r _ | .tappedForMana _ r _ => some r
  | _ => none

/-- CR 400.7e, 603.6. A departure to a public zone identifies exactly one
new generation. On entry the event already names the arriving object. -/
def GameEvent.publicArrival? : GameEvent → Option Ref
  | .spellCountered fact => if fact.destination.isPublic then some fact.spell.next else none
  | .cardsMilled _ [departure] | .cardsDiscarded _ [departure] | .cardsLeftGraveyards [departure] => if departure.destination.isPublic then some departure.card.next else none
  | .leftBattlefield old to _ | .sacrificed _ old to _ => if to.isPublic then some old.next else none
  | .died old => some old.next
  | .enteredBattlefield r => some r
  | _ => none

/-- CR 400.7e. Each member of a simultaneous zone change can be found
independently in its first public destination. -/
def GameEvent.publicArrivals (event : GameEvent) : List Ref :=
  match event with
  | .cardsMilled _ cards | .cardsDiscarded _ cards | .cardsLeftGraveyards cards => cards.filterMap fun c =>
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

inductive AbilityOrigin
  | activation (cost : ActivationCost) (mode : Nat := 0)
  | trigger (condition : Trigger) (event : GameEvent) (interveningIf : Option (RuleCondition []) := none)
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

/-- The source reference includes its generation. Index selects the occurrence
on its derived face at creation. Identical activations get distinct identities. -/
structure AbilityInstance (α : Type) where
  id : Nat
  source : Ref
  index : Nat
  key : Option α
  controller : Player
  origin : AbilityOrigin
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
  deriving DecidableEq, Repr

def AbilityOrigin.subject? : AbilityOrigin → Option Ref
  | .trigger _ event _ => event.subject?
  | .activation .. => none

def AbilityOrigin.publicArrival? : AbilityOrigin → Option Ref
  | .trigger _ event _ => event.publicArrival?
  | .activation .. => none

def AbilityOrigin.blockingPartner? : AbilityOrigin → Option Ref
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
  | .triggeringSpell => match a.origin with | .trigger _ (.spellCast _ ref) _ => some ref | _ => none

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

def Instruction.readsSourceCharacteristics : Instruction slots → Bool
  | .noteNumber value _ => value.readsSource
  | .ifLastNoted _ body _ | .withNotedNumber _ body => body.readsSourceCharacteristics
  | .withNumber value body | .withMilled _ value body => value.readsSource || body.readsSourceCharacteristics
  | .delay .. | .exileObjects .. | .returnToHand .. | .nextUntap .. | .additionalPhases .. | .repeatPhase .. | .addBeginningSteps .. | .skipNextCombat .. => true
  | .withCaptured _ _ body => body.readsSourceCharacteristics
  | .withResult (.gainControl ..) _ | .withResult (.move (.bearer _) _) _ | .withResult (.move .attachedObject _) _ => true
  | .offerCardPlays .. | .withCountersPlaced .. | .divideAmong .. | .sacrifice .. | .withSelection .. | .assignBlocks .. | .becomeUnblocked .. => true
  | .withResult _ body => body.readsSourceCharacteristics
  | .sticker _ _ _ _ _ body => body.readsSourceCharacteristics
  | .becomePlotted (.namedBySource _) | .becomeCopy (.namedBySource _) ..
    | .continuous (.namedBySource _) .. | .regeneration (.namedBySource _) _ | .discardCards (.namedBySource _) | .removeFromCombat (.namedBySource _) | .untapObjects (.namedBySource _) | .putCountersBy (.namedBySource _) .. => true
  | .exchange .. | .multiplyStats .. | .doubleCounters .. | .assignAttacker .. | .tapObjects .. | .requireCombatThisTurn .. | .goad .. | .becomeBlocked .. | .attachOneOf .. | .attachToPlayer .. | .putOnBattlefield .. | .putAttacking .. | .putBlocking .. | .createBlockingTokens .. | .createAttackingTokens .. | .createAttachedTokens .. | .attach .. | .unattach .. | .copyCounters .source .. | .dealDamage .. | .distribute .. => true
  | .becomePlotted (.one _) | .becomeCopy (.one _) ..
    | .continuous (.one _) .. | .regeneration (.one _) _ | .discardCards (.one _) | .removeFromCombat (.one _) | .untapObjects (.one _) | .putCountersBy (.one _) .. => true
  | .becomePlotted (.bearer _) | .becomeCopy (.bearer _) ..
    | .continuous (.bearer _) .. | .regeneration (.bearer _) _ | .discardCards (.bearer _) | .removeFromCombat (.bearer _) | .untapObjects (.bearer _) | .putCountersBy (.bearer _) .. => true
  | .continuous _ c cs _ => c.readsSource || cs.any ResolvingChange.readsSource
  | .search .. | .revealCards .. | .damageTarget .. | .damagePlayer .. | .putInLibrary .. | .shuffleLibrary .. => true
  | .ifPaysCost _ _ (.manaCostOf _) _ _ => true
  | .ifPaysCost _ _ (.resources _ x) a b => x.readsSource || a.readsSourceCharacteristics || b.readsSourceCharacteristics
  | .chooseBetween _ a b | .byPlayer _ a b | .sequence a b | .ifPaysCost _ _ _ a b => a.readsSourceCharacteristics || b.readsSourceCharacteristics
  | .createTokensBy _ _ n _ | .scry _ n | .adjustLife _ _ n | .drawCardsBy _ n | .skipTurns _ n | .addManaAmount _ _ n | .putCountersBy _ _ n => n.readsSource
  | _ => false

def AbilityOrigin.interveningIf? : AbilityOrigin → Option (RuleCondition [])
  | .trigger _ _ condition => condition
  | .activation .. => none

def AbilityInstance.needsSourceSnapshot (a : AbilityInstance α) :=
  a.origin.interveningIf?.isSome ||
    a.program.possibleBodies.any fun body => body.instructions.any Instruction.readsSourceCharacteristics

/-- Preserve the identity of an attached source's bearer through any kind of ability operand. -/
def AbilityInstance.rememberSource (a : AbilityInstance α) (o : Object α) :=
  if a.needsSourceSnapshot || o.card.attachment.isSome || o.card.protector.isSome then a.rememberObject o else a

structure StackedAbility (α : Type) where
  ability : AbilityInstance α
  targets : List Target
  position : Nat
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
  deriving DecidableEq, Repr

structure ReplacementRuleId where
  source : Ref
  ability : Nat
  index : Nat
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
  | enterBlocking (request : EntryBlock) | enterAttacking (request : EntryAttack) | finishSpell | resumeInstructions | resumeWithAttachment (target : Option AttachmentTarget)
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

inductive AttachmentChoiceUse (α : Type)
  | move (source : Ref)
  | card (object : Ref) (controller : Player) (tapped : Bool) (names : List String) (forms : List Nat) (afterEntry : EntryNameReturn)
  | tokens (accepted : List (Card α)) (current : Card α) (remaining : List (Card α)) (plan : TokenEntryPlan)
  deriving DecidableEq, Repr

inductive CombatEntryUse (α assignment : Type)
  | card (object : Ref) (controller : Player) (tapped : Bool) (names : List String)
      (forms : List Nat) (attachment : Option AttachmentTarget)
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

/-- Both lists are in eventual top-to-bottom order. -/
structure LibrarySplit where
  top : List Ref
  bottom : List Ref
  deriving DecidableEq, Repr

/-- Each player inspects their own portion before anyone submits an answer.
Earlier answers are retained privately until every player has chosen. -/
structure PendingScry where
  chosen : List (LibraryLook × LibrarySplit)
  current : LibraryLook
  later : List LibraryLook
  deriving DecidableEq, Repr

/-- CR 404.3. All owners choose their orders before a simultaneous sacrifice
moves any permanent or generates any departure triggers. -/
inductive GraveyardOrderUse
  | move
  | mill (selected : List Ref)
  | millBatch (selected ordered : List Ref) (remaining : List (Player × List Ref)) (body : Option SelectionBody)
  | discard (selected ordered : List Ref) (remaining : List (Player × List Ref))
  | sacrifice (player : Player) (permanents ordered : List Ref) (remaining : List (Player × List Ref))
  deriving DecidableEq, Repr

/-- What to do after accepting a finite choice, before continuing the
saved text. Mana production adds the selected units before the saved text resumes. -/
inductive ChoiceContinuation
  | instructions (text : List BoundInstruction)
  | addMana (units : List Mana)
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

/-- The answer type determines how to present and bind a value. Selecting
a live object additionally requires the same incarnation at answer time. -/
inductive InstructionChoice
  | mana (menu : ChoiceMenu (List Mana))
  | object (menu : ChoiceMenu Ref)
  | yesNo (menu : ChoiceMenu Bool)
  deriving DecidableEq, Repr

def InstructionChoice.produceMana (options : List (List Mana)) : InstructionChoice :=
  .mana ⟨options.map fun units => (units, .addMana units)⟩

def InstructionChoice.bindObject (options : List Ref) (body : SelectionBody) : InstructionChoice :=
  .object ⟨options.map fun r => (r, .instructions [body.bind [r]])⟩

inductive ResolutionQuestion (α : Type)
  | scry (batch : PendingScry)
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
  | subtype (family : SubtypeFamily) (object : Ref)
  | cardName (criterion : FaceCriterion) (options : List CardNameChoice) (use : CardNameUse α)
  | sticker (task : StickerTask) (options : List StickerId) (body : BoundInstruction)
  | namePosition (task : StickerTask) (id : StickerId) (wordCount : Nat) (body : BoundInstruction)
  | drawChoice
  | tokenCreation
  | payMana (cost : Cost) (ifPaid ifDeclined : BoundInstruction)
  | payCost (requirement : CostRequirement) (cost : BoundCost) (ifPaid ifDeclined : BoundInstruction)
  | playLand (land : Ref)
  | castOfferedCard (card : Ref) (zone : Zone) (face : CastFace) (price : CastPrice)
  | castCardCopy (copy : Ref) (price : CastPrice)
  | changeTargets (subject : StackId) (change : TargetChange) (optional : Bool) (current : List Target)
  | copyAbilityTargets (original : Nat) (current : List Target)
  | copyTargets (original : Ref) (current : List Target)
  | destruction (object : Ref) (options : List DestructionReplacement) (allowRegeneration : Bool)
  | damageSource (rule : DamageRule) (duration : Duration) (options : List DamageSourceChoice)
  | redistributeLife (players : List Player)
  | libraryOrder (cards : List Ref) (position : LibraryPosition Nat) (ordered : List Ref)
      (later : List (Player × List Ref))
  | shuffleOutcome (library : Player) (held : List Ref)
  | graveyardOrder (cards : List Ref) (use : GraveyardOrderUse := .move)
  | instructionChoice (choice : InstructionChoice)
  | manaOutput (symbol : ManaSymbol)
  deriving DecidableEq, Repr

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
  stickerSheets : PerPlayer (List (StickerSheet α)) := .both []
  active : Player := .one
  step : TurnStep := .precombatMain
  turn : Nat := 1
  turnOrder : Option TurnRecord := none
  turnPhases : TurnPhases := {}
  nextUntapRules : PerPlayer (List UntapRule) := .both []
  passed : Bool := false
  /-- Permanents dealt positive damage by a source with deathtouch since the last SBA check. -/
  deathtouchDamage : List Ref := []
  damageRules : List ActiveDamageRule := []
  resolutionPrompt : Option (ResolutionPrompt α) := none
  /-- Public objects that changed zones during the current resolution. A continuation
  can still read the characteristics they had immediately before departure. -/
  resolutionDepartures : Board α := []
  /-- Public payment objects retained by each spell, keyed by the spell generation. -/
  spellPaymentObjects : List (Ref × Board α) := []
  stackAbilities : List (StackedAbility α) := []
  /-- CR 725. Stack abilities in exile await the next state-based check. -/
  exiledAbilities : List (StackedAbility α) := []
  /-- The resolving spell can still execute text or suspend after exiling itself. -/
  endingAfterResolution : Option EarlyEnd := none
  waiting : List (AbilityInstance α) := []
  delayedAbilities : List (DelayedAbility α) := []
  zoneReturns : List ZoneReturn := []
  /-- Entry witnesses are scoped to the current move. An unanswerable or invalid
  choice rejects the entire transition, including any partial batch. -/
  returnInputs : Option (List ReturnEntryChoice) := some []
  nextAbilityId : Nat := 0
  baseMaximumHandSize : PerPlayer Int := .both 7
  drawsThisTurn : PerPlayer Nat := .both 0
  creatureDeathsThisTurn : Nat := 0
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
  | tokens (choice : TokenCreationChoice α) (enclosing : Option (ResolutionPrompt α))
  | draw (choice : DrawChoice) (enclosing : Option (ResolutionPrompt α))
  | instructions (prompt : ResolutionPrompt α)
  | searching (actor library : Player) (enclosing : Option (ResolutionPrompt α))
  | openWindow (window : Window)
  deriving DecidableEq, Repr

def State.procedure (s : State α) : GameProcedure α :=
  match s.outcome, s.tokenChoice, s.drawChoice with
  | some outcome, _, _ => .finished outcome
  | _, some choice, _ => .tokens choice s.resolutionPrompt
  | _, _, some choice => .draw choice s.resolutionPrompt
  | none, none, none => match s.window, s.resolutionPrompt with
    | .resolving, some prompt => .instructions prompt
    | .searching p library, prompt => .searching p library prompt
    | window, _ => .openWindow window

def GameProcedure.allowsBasicPlay : GameProcedure α → Bool
  | .searching .. => true
  | .openWindow w => w.inBasicPlay
  | _ => false

def GameProcedure.awaitingInput : GameProcedure α → Bool
  | .tokens .. | .draw .. | .instructions .. | .searching .. => true
  | .finished _ | .openWindow _ => false

def GameProcedure.priorityDue? : GameProcedure α → Option Player
  | .openWindow (.priority p) => some p
  | _ => none

theorem State.priorityDue_iff (s : State α) (p : Player) :
    s.procedure.priorityDue? = some p ↔ s.outcome = none ∧ s.tokenChoice = none ∧
      s.drawChoice = none ∧ s.window = .priority p := by
  cases o : s.outcome <;> cases t : s.tokenChoice <;> cases d : s.drawChoice <;>
    simp [procedure, GameProcedure.priorityDue?, o, t, d]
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

def Card.baseObject (c : Card α) (slot : Nat) : Object α :=
  let face := c.visibleBack?.getD c.printed
  let values : Values α :=
    { face := {face with colors := face.baseColors}
      controller := c.baseController
      manaValueBasis := c.visibleBack?.map fun _ => c.printed.cost.getD {} }
  {ref := ⟨slot, c.generation⟩, card := c, values}

def State.baseBoard (s : State α) : Board α :=
  s.cards.zipIdx.filterMap fun (c, i) => if c.ceased then none else some (c.baseObject i)

end Qedh
