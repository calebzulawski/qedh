import Std
import Qedh.Rules.CR205SubtypeNames

namespace Qedh

/-- A structurally recursive stable sort keeps closed examples reducible by
the Lean kernel, including proofs by `decide`. -/
private def insertBy (before : β → β → Bool) (x : β) : List β → List β
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: insertBy before x ys

def orderedBy (before : β → β → Bool) (xs : List β) : List β :=
  xs.foldr (insertBy before) []

private theorem insertBy_perm (before : β → β → Bool) (x : β) (ys : List β) :
    (insertBy before x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [insertBy]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

/-- Sorting retains every occurrence, independently of the comparison used. -/
theorem orderedBy_perm (before : β → β → Bool) (xs : List β) : (orderedBy before xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insertBy_perm before x _).trans (.cons x ih)

/-- Ordering by position puts every smaller position before every larger one. -/
theorem orderedBy_positions (position : β → Nat) (xs : List β) :
    (orderedBy (fun a b => position a ≤ position b) xs).Pairwise (fun a b => position a ≤ position b) := by
  let before := fun a b => decide (position a ≤ position b)
  have insert_sorted (x : β) (ys : List β) (sorted : ys.Pairwise (fun a b => position a ≤ position b)) :
      (insertBy before x ys).Pairwise (fun a b => position a ≤ position b) := by
    induction ys with
    | nil => simp [insertBy]
    | cons y ys ih =>
      obtain ⟨lower, rest⟩ := List.pairwise_cons.mp sorted
      simp only [insertBy]
      split
      · rename_i h
        have xy : position x ≤ position y := of_decide_eq_true h
        exact .cons (List.forall_mem_cons.mpr ⟨xy, fun z hz => Nat.le_trans xy (lower z hz)⟩) sorted
      · rename_i h
        have yx : position y ≤ position x := Nat.le_of_lt (Nat.lt_of_not_ge (fun hxy => h (decide_eq_true hxy)))
        apply List.Pairwise.cons _ (ih rest)
        intro z hz
        rcases List.mem_cons.mp ((insertBy_perm before x ys).mem_iff.mp hz) with h | h
        · simpa [h] using yx
        · exact lower z h
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact insert_sorted x _ ih

structure Ref where
  slot : Nat
  generation : Nat := 0
  deriving DecidableEq, Repr

def Ref.next (r : Ref) : Ref := {r with generation := r.generation + 1}

/-- A card declaration names its linked abilities. A grant gives a new instance of
the same declaration its own identity (CR 607.5). -/
structure AbilityLink where
  declaration : String
  acquiredAt : Option Nat := none
  deriving DecidableEq, Repr

inductive Player | one | two
  deriving DecidableEq, Repr

def Player.opponent : Player → Player | .one => .two | .two => .one

/-- The two entries are stored explicitly in a snapshot. -/
structure PerPlayer (α : Type) where
  one : α
  two : α
  deriving DecidableEq, Repr

def PerPlayer.both (x : α) : PerPlayer α := ⟨x, x⟩

def PerPlayer.get (xs : PerPlayer α) : Player → α
  | .one => xs.one
  | .two => xs.two

instance : CoeFun (PerPlayer α) (fun _ => Player → α) := ⟨PerPlayer.get⟩

def PerPlayer.set (xs : PerPlayer α) (p : Player) (x : α) : PerPlayer α :=
  match p with | .one => { xs with one := x } | .two => { xs with two := x }

inductive RelativePlayers | controller | opponents | everyone
  deriving DecidableEq, Repr

def RelativePlayers.includes (controller p : Player) : RelativePlayers → Bool
  | .controller => p == controller
  | .opponents => p == controller.opponent
  | .everyone => true

inductive Color | white | blue | black | red | green
  deriving DecidableEq, Repr

/-- CR 105.4. Some effects offer artifacts as a separate alternative to a color. -/
inductive ColorChoice | color (value : Color) | artifacts
  deriving DecidableEq, Repr

inductive Mana | colored (color : Color) | colorless
  deriving DecidableEq, Repr

inductive ManaComponent | unit (type : Mana) | generic (amount : Nat)
  deriving DecidableEq, Repr

inductive ManaSymbol
  | single (part : ManaComponent) | hybrid (left right : ManaComponent)
  | phyrexian (color : Color) | hybridPhyrexian (left right : Color) | snow | variable
  deriving DecidableEq, Repr

structure Cost where
  exact : List Mana := []
  generic : Nat := 0
  deriving DecidableEq, Repr

/-- The fixed portion is a shorthand for ordinary symbols. The ordered symbols
retain every variable, hybrid and Phyrexian occurrence on the printed face. -/
structure PrintedManaCost extends Cost where
  symbols : List ManaSymbol := []
  deriving DecidableEq, Repr

instance : Coe Cost PrintedManaCost := ⟨fun c => {toCost := c}⟩

inductive SymbolPayment | mana (part : ManaComponent) | life
  deriving DecidableEq, Repr

/-- Colored and specifically colorless symbols reserve matching units. Every
remaining unit can pay one generic symbol. Only required kinds need checking. -/
abbrev Payable (pool : List Mana) (cost : Cost) : Prop :=
  cost.exact.length + cost.generic ≤ pool.length ∧
  ∀ m ∈ cost.exact, cost.exact.count m ≤ pool.count m

inductive CardType
  | artifact | battle | conspiracy | creature | dungeon | enchantment | instant
  | kindred | land | phenomenon | plane | planeswalker | scheme | sorcery | vanguard
  deriving DecidableEq, Repr

inductive Supertype | basic | legendary | ongoing | snow | world
  deriving DecidableEq, Repr

/-- The family disambiguates identical English words on different type lines.
Unrecognized spellings from custom data or older snapshots remain inspectable. -/
inductive Subtype
  | classified (family : SubtypeFamily) (name : String)
  | unclassified (name : String)
  deriving DecidableEq, Repr

def Subtype.englishName : Subtype → String
  | .classified _ n | .unclassified n => n

def Subtype.family? : Subtype → Option SubtypeFamily
  | .classified f _ => some f | .unclassified _ => none

def EnglishName.canonicalSpelling (s : String) : String :=
  String.mk (s.toList.map fun c => if c == '’' then Char.ofNat 39 else c)

abbrev Subtype.canonicalSpelling := EnglishName.canonicalSpelling

def SubtypeFamily.choose? (family : SubtypeFamily) (spelling : String) : Option Subtype :=
  let n := Subtype.canonicalSpelling spelling
  if family.names.contains n then some (.classified family n) else none

def Subtype.named (spelling : String) : Subtype :=
  match SubtypeFamily.all.filterMap (·.choose? spelling) with
  | [t] => t | _ => .unclassified spelling

abbrev Subtype.plains := Subtype.classified .land "Plains"
abbrev Subtype.island := Subtype.classified .land "Island"
abbrev Subtype.swamp := Subtype.classified .land "Swamp"
abbrev Subtype.mountain := Subtype.classified .land "Mountain"
abbrev Subtype.forest := Subtype.classified .land "Forest"

def CardType.subtypeFamily? : CardType → Option SubtypeFamily
  | .artifact => some .artifact | .enchantment => some .enchantment | .land => some .land
  | .planeswalker => some .planeswalker | .instant | .sorcery => some .spell
  | .creature | .kindred => some .creature | .plane => some .plane
  | .dungeon => some .dungeon | .battle => some .battle
  | .conspiracy | .phenomenon | .scheme | .vanguard => none

structure TypeLine where
  supertypes : List Supertype := []
  types : List CardType := []
  subtypes : List Subtype := []
  deriving DecidableEq, Repr

inductive TypeLineChange
  | setTypes (types : List CardType) | addTypes (types : List CardType) | removeTypes (types : List CardType)
  | setSubtypes (family : SubtypeFamily) (subtypes : List Subtype)
  | setAllSubtypes (family : SubtypeFamily)
  | addSubtypes (subtypes : List Subtype) | removeSubtypes (subtypes : List Subtype)
  | addSupertypes (types : List Supertype) | removeSupertypes (types : List Supertype)
  deriving DecidableEq, Repr

/-- Characteristics of a face, used for card-name choices and qualified land types. -/
inductive FaceCriterion
  | any | hasType (value : CardType) | hasSubtype (value : Subtype) | hasSupertype (value : Supertype)
  | hasColor (value : Color) | manaValue (amount : Nat)
  | neg (test : FaceCriterion) | both (left right : FaceCriterion) | either (left right : FaceCriterion)
  deriving DecidableEq, Repr

/-- CR 702.16a, j–k. A card name is an explicit kind of quality. -/
inductive ProtectionQuality
  | characteristic (test : FaceCriterion)
  | spells (test : FaceCriterion := .any)
  | named (name : String)
  | chosenName
  | chosenColor (link : AbilityLink)
  | colorless | everything
  | fromPlayer (player : Player)
  deriving DecidableEq, Repr

/-- CR 701.3c. Reattaching the same permanent gives the attachment a new identity. -/
structure AttachmentOccurrence where
  object : Ref
  timestamp : Nat
  deriving DecidableEq, Repr

/-- CR 702.16p. The derived grant identifies its source attachment, the
recipient, the protected quality and any linked choice that supplied it. -/
structure AttachmentProtectionGrant where
  source : AttachmentOccurrence
  host : Ref
  quality : ProtectionQuality
  controllers : RelativePlayers
  choice : Option AbilityLink := none
  deriving DecidableEq, Repr

/-- CR 702.16n/p. Each exception belongs to a single grant of protection. -/
inductive ProtectionAuraException
  | none | grantingAura | aura (source : Ref) | allAuras
  | alreadyAttached (controllers : RelativePlayers := .controller)
  | capturedAttachments (grant : AttachmentProtectionGrant)
  deriving DecidableEq, Repr

structure CardNameChoice where
  spelling : String
  canonical : String
  deriving DecidableEq, Repr

inductive BasicLandType | plains | island | swamp | mountain | forest
  deriving DecidableEq, Repr

def BasicLandType.subtype : BasicLandType → Subtype
  | .plains => .plains | .island => .island | .swamp => .swamp | .mountain => .mountain | .forest => .forest

/-- CR 205.3i. Other subtype families continue to use the shared Subtype data. -/
inductive LandType | basic (type : BasicLandType) | cave | desert | gate | lair | locus | mine
  | planet | powerPlant | sphere | tower | town | urzas
  deriving DecidableEq, Repr

def LandType.subtype : LandType → Subtype
  | .basic t => t.subtype
  | .cave => .classified .land "Cave" | .desert => .classified .land "Desert" | .gate => .classified .land "Gate" | .lair => .classified .land "Lair"
  | .locus => .classified .land "Locus" | .mine => .classified .land "Mine" | .planet => .classified .land "Planet"
  | .powerPlant => .classified .land "Power-Plant" | .sphere => .classified .land "Sphere" | .tower => .classified .land "Tower"
  | .town => .classified .land "Town" | .urzas => .classified .land "Urza's"

def LandType.all : List LandType :=
  [.basic .plains,.basic .island,.basic .swamp,.basic .mountain,.basic .forest,
   .cave,.desert,.gate,.lair,.locus,.mine,.planet,.powerPlant,.sphere,.tower,.town,.urzas]

def Subtype.isLandType (t : Subtype) := t.family? == some .land

inductive LandTypeChange
  | setBasic (first : BasicLandType) (more : List BasicLandType := [])
  | add (types : List LandType)
  deriving DecidableEq, Repr

/-- CR 509.1h. An attacker has neither status until blockers are declared. -/
inductive BlockStatus | undetermined | blocked | unblocked
  deriving DecidableEq, Repr

inductive Keyword | shroud | hexproof | firstStrike | doubleStrike | flash | haste | indestructible | trample | flying | reach | vigilance | defender
  | convoke | delve | improvise
  | storm | gravestorm | prowess
  | persist | undying | changeling | devoid
  | landwalk (quality : FaceCriterion) | afflict (amount : Nat) | bushido (amount : Nat)
  | decayed | exalted | menace | shadow | hexproofFromColor (color : Color)
  | intimidate | horsemanship | fear | skulk
  | daybound | nightbound | splitSecond
  | deathtouch | infect | wither | lifelink | toxic (value : Nat)
  | fuse | phasing | readAhead
  | protection (quality : ProtectionQuality) (exception : ProtectionAuraException := .none)
  deriving DecidableEq, Repr

inductive PhaseDirection | out | in_
  deriving DecidableEq, Repr

/-- CR 701.27–28. These actions share a physical face change and have
distinct events. Neither action changes face-down status. -/
inductive FaceChange | transform | convert
  deriving DecidableEq, Repr

/-- CR 732.1. The absence of a designation represents the start of the game. -/
inductive DayNight | day | night
  deriving DecidableEq, Repr

inductive StatAxis | power | toughness
  deriving DecidableEq, Repr

inductive StatView | current | base
  deriving DecidableEq, Repr

structure Stats where
  power : Int
  toughness : Int
  deriving DecidableEq, Repr

/-- Characteristics specified by an effect that creates a simple token (CR 111). -/
structure TokenSpec where
  name : Option String := none
  types : List CardType := [.creature]
  subtypes : List Subtype := []
  supertypes : List Supertype := []
  colors : List Color := []
  stats : Option Stats := none
  keywords : List Keyword := []
  deriving DecidableEq, Repr

/-- What represents a game object (CR 108.2, 111, 112 and 707). -/
inductive ObjectKind | card | token | spellCopy | cardCopy | emblem
  deriving DecidableEq, Repr

/-- CR 725. The portion of the turn an effect ends early. -/
inductive EarlyEnd | turn | combat
  deriving DecidableEq, Repr

inductive Phase | beginning | precombatMain | combat | postcombatMain | ending
  deriving DecidableEq, Repr

inductive TurnStep
  | untap | upkeep | draw | precombatMain | beginCombat | attackers | blockers | firstDamage | damage
  | endCombat | postcombatMain | endStep | cleanup
  deriving DecidableEq, Repr

/-- CR 506.8. Points named in restrictions on casting or activating. -/
inductive CombatPoint | combat | attackersDeclared | blockersDeclared | damageStep | endOfCombatStep
  deriving DecidableEq, Repr

inductive CombatLimit | before (point : CombatPoint) | after (point : CombatPoint)
  deriving DecidableEq, Repr

/-- Without a "during combat" qualification, the limit refers to the first combat of the turn. -/
structure CombatTiming where
  during : Option RelativePlayers := none
  limit : Option CombatLimit := none
  deriving DecidableEq, Repr

def CombatTiming.afterBlockers : CombatTiming := ⟨some .everyone, some (.after .blockersDeclared)⟩

inductive BeginningStep | untap | upkeep | draw
  deriving DecidableEq, Repr

def BeginningStep.position : BeginningStep → TurnStep
  | .untap => .untap | .upkeep => .upkeep | .draw => .draw

inductive StepInsertion (α : Type) | afterCurrent | beforeNext (step : α) | afterNext (step : α)
  deriving DecidableEq, Repr

/-- A phase inserted into the turn. An explicit beginning phase contains
exactly its listed steps. Main phases take their name from their actual order. -/
inductive ScheduledPhase | main | combat | beginning (first : BeginningStep) (rest : List BeginningStep)
  deriving DecidableEq, Repr

abbrev MiddlePhase := ScheduledPhase

def ScheduledPhase.fullBeginning : ScheduledPhase := .beginning .untap [.upkeep, .draw]

/-- A step in an explicitly scheduled phase can open that phase at any step. -/
inductive StepStart | ordinary | addedPhase | withinPhase
  deriving DecidableEq, Repr

def TurnStep.phase : TurnStep → Phase
  | .untap | .upkeep | .draw => .beginning
  | .precombatMain => .precombatMain
  | .postcombatMain => .postcombatMain
  | .endStep | .cleanup => .ending
  | _ => .combat

/-- CR 505.2. The timeline locates each main phase even though it has
no step. Both combat damage positions denote a combat damage step. -/
def TurnStep.ruleStep? : TurnStep → Option TurnStep
  | .precombatMain | .postcombatMain => none
  | .firstDamage => some .damage
  | step => some step

/-- Phase and step beginnings are simultaneous at the first step of a phase.
Both combat damage steps are actual combat damage steps. -/
inductive TurnBoundary | phase (phase : Phase) | step (step : TurnStep) | turn
  deriving DecidableEq, Repr

def TurnBoundary.matches (atStep : TurnStep) (boundary : TurnBoundary) (start := StepStart.ordinary) : Bool :=
  match boundary with
  | .turn => start == .ordinary && atStep == .untap
  | .step .firstDamage => atStep == .firstDamage
  | .step wanted => atStep.ruleStep? == some wanted
  | .phase wanted => atStep.phase == wanted && match start with
    | .ordinary => [.untap, .precombatMain, .beginCombat, .postcombatMain, .endStep].contains atStep
    | .addedPhase => true
    | .withinPhase => false

inductive Zone
  | library (owner : Player) | hand (owner : Player) | graveyard (owner : Player)
  | battlefield | stack | exile | command | ante
  deriving DecidableEq, Repr

/-- CR 400.1. Private zones share a kind, even when they belong to different players. -/
inductive ZoneKind | library | hand | graveyard | battlefield | stack | exile | command | ante
  deriving DecidableEq, Repr

def Zone.kind : Zone → ZoneKind
  | .library _ => .library
  | .hand _ => .hand
  | .graveyard _ => .graveyard
  | .battlefield => .battlefield
  | .stack => .stack
  | .exile => .exile
  | .command => .command
  | .ante => .ante

def Zone.isPublic : Zone → Bool
  | .hand _ | .library _ => false
  | _ => true

inductive StickerKind | name | ability | powerToughness | art
  deriving DecidableEq, Repr

/-- The sheet and sticker fields are positions in the owner's chosen materials.
Identical printed stickers, including those on duplicate Limited sheets, stay distinct. -/
structure StickerId where
  owner : Player
  sheet : Nat
  index : Nat
  deriving DecidableEq, Repr

/-- CR 702.26a,g. An indirectly phased-out permanent returns with its host. -/
structure PhasedOut where
  controller : Player
  indirectHost : Option Ref := none
  deriving DecidableEq, Repr

/-- An ability may participate in several pairs by using distinct channels (CR 607.4). -/
structure LinkKey where
  source : Ref
  link : AbilityLink
  channel : Nat := 0
  deriving DecidableEq, Repr

/-- CR 607.2d–f. A word in a card's instructions has no card-name or
subtype semantics. The constructor records which sort of value was noted. -/
inductive LinkedValue
  | word (label : String) | number (value : Int) | player (who : Player)
  | color (which : Color) | subtype (which : Subtype) | cardName (name : String)
  deriving DecidableEq, Repr

structure StickerTask where
  player : Player
  destination : Ref
  fromObject : Option Ref := none
  kind : Option StickerKind := none
  optional : Bool := false
  deriving DecidableEq, Repr

inductive StackId | spell (object : Ref) | ability (id : Nat)
  deriving DecidableEq, Repr

/-- A stack instance and its source are distinct. A mana ability that resolves
immediately has a source and produces mana without acquiring a stack identity. -/
inductive ResolutionSubject
  | spell (ref : Ref)
  | activated (id : Nat) (source : Ref) (index mode : Nat)
  | triggered (id : Nat) (source : Ref) (index : Nat)
  | delayed (id : Nat) (source : Ref) (creator : StackId)
  | tapForMana (source : Ref) (mana : Mana)
  | triggeredMana (id : Nat) (source : Ref) (index : Nat)
  deriving DecidableEq, Repr

def ResolutionSubject.stackId? : ResolutionSubject → Option StackId
  | .spell r => some (.spell r)
  | .activated id .. | .triggered id .. | .delayed id .. => some (.ability id)
  | .tapForMana .. | .triggeredMana .. => none

def ResolutionSubject.source : ResolutionSubject → Ref
  | .spell r | .activated _ r .. | .triggered _ r .. | .delayed _ r .. | .tapForMana r _ | .triggeredMana _ r _ => r

/-- CR 701.19a,c. Resolving effects can protect an incarnation or forbid
regeneration for the rest of the turn. -/
inductive RegenerationRule | protect | prohibit deriving DecidableEq, Repr

inductive DestructionReplacement | regenerate (creator : ResolutionSubject) | shieldCounter
  deriving DecidableEq, Repr

/-- CR 701.3. A link follows the individual object generation or the chosen player. -/
inductive AttachmentTarget | object (ref : Ref) | player (who : Player)
  deriving DecidableEq, Repr

def AttachmentTarget.ref? : AttachmentTarget → Option Ref
  | .object ref => some ref | .player _ => none

inductive AttachmentEvent | attached | unattached
  deriving DecidableEq, Repr

structure Attachment where
  target : AttachmentTarget
  /-- The type-changing effect created by CR 702.151b lasts for this attachment. -/
  reconfigured : Bool := false
  deriving DecidableEq, Repr

/-- An explicitly specified but missing recipient differs from an instruction that lets the controller choose. -/
inductive EntryAttachment | choose | specified (target : Option AttachmentTarget)
  deriving DecidableEq, Repr

inductive EntryBlock | choose | specified (attacker : Option Ref)
  deriving DecidableEq, Repr

inductive Target | player (p : Player) | object (r : Ref) | ability (id : Nat)
  deriving DecidableEq, Repr

inductive EntryAttack | choose | specified (defender : Option Target)
  deriving DecidableEq, Repr

inductive TokenCombatEntry | ordinary | blocking (request : EntryBlock) | attacking (request : EntryAttack)
  deriving DecidableEq, Repr

/-- Instructions that accompany a batch through token replacements and as-entry choices. -/
structure TokenEntryPlan where
  arrivalLink : Option LinkKey := none
  attachment : EntryAttachment := .choose
  combat : TokenCombatEntry := .ordinary
  tapped : Bool := false
  deriving DecidableEq, Repr

inductive PrivateZone | library | hand | graveyard
  deriving DecidableEq, Repr

def PrivateZone.ofPlayer (zone : PrivateZone) (p : Player) : Zone :=
  match zone with | .library => .library p | .hand => .hand p | .graveyard => .graveyard p

/-- Private destinations are relative to the owner, so an object cannot be in
another player's hand, library, or graveyard (CR 400.3). -/
inductive Place
  | library | hand | graveyard | battlefield (controller : Player)
  | stack (controller : Player) (targets : List Target := []) | exile | command | ante
  | copyOrigin (zone : PrivateZone) (holder : Player)
  deriving DecidableEq, Repr

def Place.zone (owner : Player) : Place → Zone
  | .library => .library owner
  | .hand => .hand owner
  | .graveyard => .graveyard owner
  | .battlefield _ => .battlefield
  | .stack _ _ => .stack
  | .exile => .exile
  | .command => .command
  | .ante => .ante
  | .copyOrigin zone holder => zone.ofPlayer holder

def Place.controller : Place → Option Player
  | .battlefield p | .stack p _ => some p
  | _ => none

/-- CR 122.1b. The keyword counter vocabulary is narrower than the set of abilities. -/
inductive CounterKeyword
  | flying | firstStrike | doubleStrike | deathtouch | decayed | exalted | haste | hexproof
  | indestructible | lifelink | menace | reach | shadow | trample | vigilance | hexproofFromColor (color : Color)
  deriving DecidableEq, Repr

def CounterKeyword.grants : CounterKeyword → Keyword
  | .flying => .flying | .firstStrike => .firstStrike | .doubleStrike => .doubleStrike
  | .deathtouch => .deathtouch | .decayed => .decayed | .exalted => .exalted | .haste => .haste
  | .hexproof => .hexproof | .indestructible => .indestructible | .lifelink => .lifelink
  | .menace => .menace | .reach => .reach | .shadow => .shadow | .trample => .trample
  | .vigilance => .vigilance | .hexproofFromColor c => .hexproofFromColor c

inductive CounterKind | energy | ticket | poison | loyalty | defense | time | fade | age | shield | stun | finality | rad | hone | lore
  | powerToughness (power toughness : Int) | keyword (which : CounterKeyword) | named (name : String)
  deriving DecidableEq, Repr

@[match_pattern] abbrev CounterKind.plusOne := CounterKind.powerToughness 1 1
@[match_pattern] abbrev CounterKind.minusOne := CounterKind.powerToughness (-1) (-1)

inductive CounterHolder | object (ref : Ref) | player (player : Player)
  deriving DecidableEq, Repr

inductive CounterSelection | all | kind (kind : CounterKind) (maximum : Option Nat := none)
  deriving DecidableEq, Repr

def CounterSelection.select (selection : CounterSelection) (counters : List CounterKind) : List CounterKind :=
  match selection with
  | .all => counters
  | .kind k maximum =>
    let matching := counters.filter (· == k)
    maximum.elim matching (fun n => matching.take n)

/-- CR 307.5a. Classify the moment immediately before a spell was announced. -/
inductive CastWindow | sorceryTime | outsideSorceryTime
  deriving DecidableEq, Repr

structure CastRecord where
  caster : Player
  window : CastWindow
  origin : Option Zone := none
  deriving DecidableEq, Repr

/-- CR 716, 721, 723. The frame determines the rules of the inset spell. -/
inductive InsetKind | adventure | omen | preparation
  deriving DecidableEq, Repr

/-- Selectors read the derived board at the point where the rule is applied. -/
inductive ObjectFilter
  | colorless | hasColor (color : Color) | goaded | attachedTo (host : ObjectFilter)
  | hasCounter (kind : CounterKind)
  | backFaceUp
  | hasCounters
  | hasAttached (attachment : ObjectFilter) (sameController : Bool := false)
  | castDuring (window : CastWindow)
  | castFrom (zone : ZoneKind) | escaped | hasCycling
  | hasInset (kind : InsetKind) | castAsInset (kind : InsetKind)
  | prepared | livePreparedCopy
  | manaValue (value : Nat) | manaValueAtMost (maximum : Nat) | evenManaValue
  | hasName (english : String) | nameIn (englishNames : List String) | sharesNameWith (object : Ref) | subtypeChosenBy (source : Ref) | namedBy (object : Ref)
  | stickered (kind : Option StickerKind := none)
  | any | tapped | isToken | isCard | ofKind (kind : ObjectKind) | ref (r : Ref) | refs (objects : List Ref) | inZone (z : Zone) | hasType (t : CardType) | hasSupertype (s : Supertype) | hasStats
  | statAtMost (axis : StatAxis) (view : StatView) (bound : Int)
  | toughnessAtMost (bound : Int) | damageAtLeastToughness | hasKeyword (keyword : Keyword)
  | neg (condition : ObjectFilter)
  | both (left right : ObjectFilter)
  | either (left right : ObjectFilter) | subtype (value : Subtype)
  | existsOnBoard (condition : ObjectFilter)
  deriving DecidableEq, Repr

/-- CR 611.2b. Conditions read current characteristics, relative to the
controller of the spell or ability that creates the effect. -/
inductive DurationCondition
  | source (test : ObjectFilter) (controlledBy : Option RelativePlayers := none)
  | existsObject (test : ObjectFilter) (controlledBy : Option RelativePlayers := none)
  | controls (object : Ref) (controller : Player)
  deriving DecidableEq, Repr

/-- CR 500.4–5, 514.2. Cleanup expiration is a turn-based action within a step. -/
inductive ExpirationPoint | begins (boundary : TurnBoundary) | ends (boundary : TurnBoundary) | cleanup
  deriving DecidableEq, Repr

/-- "Later" in a declaration is bound to the turn of resolution once. Extra
turns and skipped phases can then be handled by observing the actual timeline. -/
inductive DurationTurn | any | later | after (turn : Nat)
  deriving DecidableEq, Repr

structure DurationEndpoint where
  point : ExpirationPoint
  players : RelativePlayers := .everyone
  turn : DurationTurn := .any
  deriving DecidableEq, Repr

inductive Duration | indefinite | untilEndOfTurn | asLongAs (condition : DurationCondition)
  | until (endpoint : DurationEndpoint)
  deriving DecidableEq, Repr

/-- CR 702.16. A resolving effect fixes its beneficiary and quality. -/
structure PlayerProtection where
  player : Player
  source : Ref
  controller : Player
  quality : ProtectionQuality
  duration : Duration
  deriving DecidableEq, Repr

def Duration.untilEndOfCombat : Duration := .until ⟨.ends (.phase .combat),.everyone,.any⟩
def DurationEndpoint.yourNextTurn : DurationEndpoint := ⟨.begins .turn, .controller, .any⟩
def Duration.untilYourNextTurn : Duration := .until .yourNextTurn
def Duration.untilEndOfYourNextTurn : Duration := .until ⟨.cleanup,.controller,.later⟩

/-- Each pending stack object has its own history, even copies from the same source. -/
structure DurationWatch where
  item : StackId
  source : Ref
  controller : Player
  condition : DurationCondition
  held : Bool
  ended : Bool := false
  resolving : Bool := false
  deriving DecidableEq, Repr

/-- The two characteristics whose battlefield value is a count of counters. -/
inductive CounterCharacteristic | loyalty | defense
  deriving DecidableEq, Repr

def CounterCharacteristic.cardType : CounterCharacteristic → CardType
  | .loyalty => .planeswalker | .defense => .battle

def CounterCharacteristic.counter : CounterCharacteristic → CounterKind
  | .loyalty => .loyalty | .defense => .defense

def signedDecimal : Int → String
  | .ofNat 0 => "0"
  | .ofNat (n+1) => "+" ++ toString (n+1)
  | .negSucc n => "-" ++ toString (n+1)

/-- Shares in the order in which this occurrence's targets were chosen. -/
abbrev TargetDivision := List Nat

/-- CR 601.2d. Choosing no targets leaves nothing to distribute. -/
def TargetDivision.Valid (shares : TargetDivision) (count total : Nat) : Prop :=
  shares.length = count ∧ (∀ n ∈ shares, 0 < n) ∧ (count = 0 ∨ shares.sum = total)

instance (shares : TargetDivision) (count total : Nat) : Decidable (shares.Valid count total) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

inductive StartingNumber | fixed (n : Nat) | variable
  deriving DecidableEq, Repr

instance (n : Nat) : OfNat StartingNumber n := ⟨.fixed n⟩
instance : Coe Nat StartingNumber := ⟨.fixed⟩

def StartingNumber.eval (x : Nat) : StartingNumber → Nat
  | .fixed n => n | .variable => x

end Qedh
