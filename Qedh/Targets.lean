import Qedh.Types

namespace Qedh

/-- Predicates on a chosen target's current identity or characteristics (CR 115.9). -/
inductive TargetDescription
  | player (who : Option Player := none) | object (filter : ObjectFilter) | ability
  deriving DecidableEq, Repr

inductive StackFilter
  | any | spell (filter : ObjectFilter := .any) | permanentSpell | activated | triggered
  | controlledBy (who : RelativePlayers)
  | targetCount (count : Nat) | targeting (which : TargetDescription) | targetingOnly (which : TargetDescription)
  | both (left right : StackFilter) | either (left right : StackFilter)
  deriving DecidableEq, Repr

inductive TargetChange | all | one | any | chooseNew
  deriving DecidableEq, Repr

/-- CR 702.5. Several enchant abilities restrict the same single target. An explicit zone can describe a card outside the battlefield. -/
inductive EnchantQuality
  | object (condition : ObjectFilter) (controlledBy : Option RelativePlayers := none) (ownedBy : Option RelativePlayers := none) (otherAttachment : Option ObjectFilter := none)
  | player (who : RelativePlayers := .everyone)
  deriving DecidableEq, Repr

def EnchantQuality.permanent (condition : ObjectFilter := .any) (controlledBy : Option RelativePlayers := none) (otherAttachment : Option ObjectFilter := none) :=
  EnchantQuality.object (.both (.inZone .battlefield) condition) controlledBy none otherAttachment

/-- The same restriction can describe a single object or every member of a target group. -/
inductive ObjectTargetCriterion
  | object (condition : ObjectFilter)
  | otherObject (condition : ObjectFilter)
  | controlledObject (who : RelativePlayers) (condition : ObjectFilter)
  | inPrivateZone (zone : PrivateZone) (holders : RelativePlayers) (condition : ObjectFilter)
  | enchantObject (qualities : List EnchantQuality)
  | blockingCreature
  | attackingCreature (status : Option BlockStatus := none) (attackingPlayer : Option RelativePlayers := none)
  deriving DecidableEq, Repr

structure TargetRange where
  minimum : Nat := 0
  maximum : Option Nat := none
  deriving DecidableEq, Repr

def TargetRange.upTo (n : Nat) : TargetRange := {maximum := some n}
def TargetRange.exactly (n : Nat) : TargetRange := ⟨n,some n⟩

def TargetRange.admits (range : TargetRange) (n : Nat) : Bool :=
  range.minimum ≤ n && range.maximum.all (n ≤ ·)

/-- The members of one divided effect can include both players and permanents. -/
inductive DivisionDomain | anyDamageTarget | objects (criterion : ObjectTargetCriterion) | players
  deriving DecidableEq, Repr

inductive TargetSlot
  | divided (range : TargetRange) (domain : DivisionDomain)
  | oneObject (criterion : ObjectTargetCriterion)
  | objectGroup (range : TargetRange) (criterion : ObjectTargetCriterion)
  | playerGroup (range : TargetRange)
  | relativePlayer (who : RelativePlayers)
  | enchantPlayer (qualities : List EnchantQuality)
  | stackObject (filter : StackFilter)
  | player | anyDamageTarget | damagePlayerOr (kind : CardType)
  /-- A lexical instruction result, introduced during resolution. -/
  | objectResult | objectsResult | divisionResult | numberResult | pilesResult | holdersResult
  deriving DecidableEq, Repr

@[match_pattern] abbrev TargetSlot.object (condition : ObjectFilter) := oneObject (.object condition)
@[match_pattern] abbrev TargetSlot.controlledObject (who : RelativePlayers) (condition : ObjectFilter) :=
  oneObject (.controlledObject who condition)
@[match_pattern] abbrev TargetSlot.inPrivateZone (zone : PrivateZone) (holders : RelativePlayers) (condition : ObjectFilter) :=
  oneObject (.inPrivateZone zone holders condition)
@[match_pattern] abbrev TargetSlot.enchantObject (qualities : List EnchantQuality) := oneObject (.enchantObject qualities)
@[match_pattern] abbrev TargetSlot.blockingCreature := oneObject .blockingCreature
@[match_pattern] abbrev TargetSlot.attackingCreature (status : Option BlockStatus := none) (attackingPlayer : Option RelativePlayers := none) :=
  oneObject (.attackingCreature status attackingPlayer)
@[match_pattern] abbrev TargetSlot.anyNumberOfPlayers := playerGroup {}

def TargetSlot.groupRange? : TargetSlot → Option TargetRange
  | .divided range _ | .objectGroup range _ | .playerGroup range => some range
  | _ => none

def TargetSlot.memberSlot : TargetSlot → TargetSlot
  | .divided _ .anyDamageTarget => .anyDamageTarget
  | .divided _ (.objects c) => .oneObject c
  | .divided _ .players => .player
  | .objectGroup _ criterion => .oneObject criterion
  | .playerGroup _ => .player
  | slot => slot

/-- The sort of operand consumed by an instruction. A damage recipient can be
supplied by either kind of single target. -/
inductive TargetUse | stack | object | player | damage | players | result | objects | division | number | piles | holders
  deriving DecidableEq, Repr

def TargetSlot.kind : TargetSlot → TargetUse
  | .numberResult => .number
  | .pilesResult => .piles
  | .holdersResult => .holders
  | .divisionResult | .divided .. => .division
  | .stackObject _ => .stack
  | .oneObject _ => .object
  | .relativePlayer _ | .enchantPlayer _ | .player => .player
  | .anyDamageTarget | .damagePlayerOr _ => .damage
  | .objectsResult | .objectGroup .. => .objects
  | .objectResult => .result
  | .playerGroup _ => .players

def TargetSlot.supports (slot : TargetSlot) (use : TargetUse) : Bool :=
  slot.kind == use || (use == .damage && (slot.kind == .object || slot.kind == .player))

/-- Index in the declaring ability, independent of the number of targets chosen. -/
structure TargetRef (slots : List TargetSlot) (use : TargetUse) where
  index : Nat
  valid : slots[index]?.any (·.supports use) = true
  deriving DecidableEq, Repr

def TargetRef.atIndex (n : Nat) (ok : slots[n]?.any (TargetSlot.supports · use) = true := by decide) :
    TargetRef slots use := ⟨n, ok⟩

def TargetRef.asDamage (r : TargetRef slots use)
    (recipient : use = .player ∨ use = .object ∨ use = .damage := by decide) :
    TargetRef slots .damage := by
  refine ⟨r.index, ?_⟩
  have ok := r.valid
  cases h : slots[r.index]? with
  | none => simp [h] at ok
  | some slot => cases slot <;> cases use <;> simp_all [TargetSlot.supports, TargetSlot.kind]

/-- One binding per declaration. A lost single target keeps its place.
A target group contains its surviving members in announcement order. -/
inductive TargetBinding
  | number (value : Int)
  | piles (groups : List (List Ref))
  | division (members : List (Target × Nat))
  | single (value : Option Target)
  | objects (members : List Ref)
  | result (object : Option Ref)
  | players (members : List Player)
  | holders (members : List CounterHolder)
  deriving DecidableEq, Repr

def TargetBinding.fits : TargetSlot → TargetBinding → Bool
  | .numberResult, .number _ | .pilesResult, .piles _ => true
  | .holdersResult, .holders _ => true
  | .stackObject _, .single none | .stackObject _, .single (some (.object _))
  | .stackObject _, .single (some (.ability _)) => true
  | .oneObject _, .single (some (.object _)) | .oneObject _, .single none => true
  | .enchantPlayer _, .single (some (.player _)) | .enchantPlayer _, .single none => true
  | .relativePlayer _, .single (some (.player _)) | .relativePlayer _, .single none => true
  | .player, .single (some (.player _)) | .player, .single none => true
  | .anyDamageTarget, .single none | .anyDamageTarget, .single (some (.player _))
  | .anyDamageTarget, .single (some (.object _)) => true
  | .damagePlayerOr _, .single none | .damagePlayerOr _, .single (some (.player _))
  | .damagePlayerOr _, .single (some (.object _)) => true
  | .objectsResult, .objects _ | .objectResult, .result _ => true
  -- A group can fall below its announced minimum when individual targets become illegal.
  | .divisionResult, .division members =>
    decide (members.map Prod.fst).Nodup && members.all fun (t,n) => n > 0 && match t with
      | .player _ | .object _ => true | .ability _ => false
  | .divided range domain, .division members =>
    decide (members.map Prod.fst).Nodup && range.maximum.all (members.length ≤ ·) &&
      members.all fun (t,n) => n > 0 && match domain, t with
        | .anyDamageTarget, .object _ | .anyDamageTarget, .player _ | .objects _, .object _ | .players, .player _ => true
        | _, _ => false
  | .playerGroup range, .players ps => decide ps.Nodup && range.maximum.all (ps.length ≤ ·)
  | .objectGroup range _, .objects rs => decide rs.Nodup && range.maximum.all (rs.length ≤ ·)
  | _, _ => false

def TargetBindings.fit : List TargetSlot → List TargetBinding → Bool
  | [], [] => true
  | slot :: slots, value :: values => value.fits slot && fit slots values
  | _, _ => false

/-- A checked environment for one ability, retained if its resolution suspends. -/
structure TargetBindings (slots : List TargetSlot) where
  values : List TargetBinding
  valid : TargetBindings.fit slots values = true
  deriving DecidableEq, Repr

def TargetBindings.ofList? (slots : List TargetSlot) (values : List TargetBinding) : Option (TargetBindings slots) :=
  if h : fit slots values then some ⟨values, h⟩ else none

private theorem TargetBindings.fit_append (a : List TargetSlot) (xs : List TargetBinding)
    (ha : fit a xs = true) (hb : fit b ys = true) : fit (a ++ b) (xs ++ ys) = true := by
  induction a generalizing xs with
  | nil => cases xs <;> simp_all [fit]
  | cons slot rest ih =>
    cases xs with
    | nil => simp [fit] at ha
    | cons x xs =>
      simp only [fit, Bool.and_eq_true] at ha
      simp [fit, ha.1, ih _ ha.2]

def TargetBindings.append (inner : TargetBindings a) (outer : TargetBindings b) :
    TargetBindings (a ++ b) :=
  ⟨inner.values ++ outer.values, fit_append a inner.values inner.valid outer.valid⟩

def TargetUse.Value : TargetUse → Type
  | .number => Int
  | .piles => List (List Ref)
  | .stack => Option StackId
  | .object | .result => Option Ref
  | .player => Option Player
  | .damage => Option Target
  | .objects => List Ref
  | .division => List (Target × Nat)
  | .players => List Player
  | .holders => List CounterHolder

/-- Read a rechecked choice in the sort required by its instruction. -/
def TargetRef.read (r : TargetRef slots use) (bindings : TargetBindings slots) : use.Value :=
  let value := bindings.values[r.index]?
  match use with
  | .number => match value with | some (.number n) => n | _ => (0 : Int)
  | .piles => match value with | some (.piles groups) => groups | _ => []
  | .stack => match value with
    | some (.single (some (.object ref))) => some (.spell ref)
    | some (.single (some (.ability id))) => some (.ability id)
    | _ => none
  | .object => match value with | some (.single (some (.object ref))) => some ref | _ => none
  | .player => match value with | some (.single (some (.player p))) => some p | _ => none
  | .damage => match value with | some (.single t) => t | _ => none
  | .objects => match value with | some (.objects refs) => refs | _ => []
  | .result => match value with | some (.result ref) => ref | _ => none
  | .division => match value with | some (.division shares) => shares | _ => []
  | .players => match value with | some (.players ps) => ps | _ => []
  | .holders => match value with | some (.holders holders) => holders | _ => []

/-- Entering a binder preserves every outer binding, including any invalidated target. -/
def TargetRef.weaken (r : TargetRef slots use) (binder : TargetSlot := .objectResult) : TargetRef (binder :: slots) use :=
  ⟨r.index + 1, by simpa using r.valid⟩

/-- Bind the player affected by a simultaneous instruction. This local
operand exists only during evaluation and adds no target to the spell. -/
def TargetBindings.bindPlayer (bindings : TargetBindings slots) (p : Player) :
    TargetBindings (.player :: slots) :=
  ⟨.single (some (.player p)) :: bindings.values, bindings.valid⟩

def TargetRef.boundPlayer : TargetRef (.player :: slots) .player := ⟨0,rfl⟩

theorem TargetRef.read_boundPlayer (env : TargetBindings slots) (p : Player) :
    TargetRef.boundPlayer.read (env.bindPlayer p) = some p := rfl

def TargetBindings.bindObject (bindings : TargetBindings slots) (value : Option Ref) :
    TargetBindings (.objectResult :: slots) :=
  ⟨.result value :: bindings.values, bindings.valid⟩

def TargetBindings.bindObjects (bindings : TargetBindings slots) (refs : List Ref) :
    TargetBindings (.objectsResult :: slots) :=
  ⟨.objects refs :: bindings.values, bindings.valid⟩

def TargetBindings.bindDivision (bindings : TargetBindings slots) (shares : List (Target × Nat))
    (valid : (TargetBinding.division shares).fits .divisionResult = true) :
    TargetBindings (.divisionResult :: slots) :=
  ⟨.division shares :: bindings.values, Bool.and_eq_true_iff.mpr ⟨valid, bindings.valid⟩⟩

def TargetRef.boundDivision : TargetRef (.divisionResult :: slots) .division := ⟨0,rfl⟩

def TargetBindings.bindNumber (bindings : TargetBindings slots) (value : Int) :
    TargetBindings (.numberResult :: slots) :=
  ⟨.number value :: bindings.values, bindings.valid⟩

def TargetRef.boundNumber : TargetRef (.numberResult :: slots) .number := ⟨0,rfl⟩

def TargetBindings.bindPiles (bindings : TargetBindings slots) (groups : List (List Ref)) :
    TargetBindings (.pilesResult :: slots) :=
  ⟨.piles groups :: bindings.values, bindings.valid⟩

def TargetRef.boundPiles : TargetRef (.pilesResult :: slots) .piles := ⟨0,rfl⟩

def TargetBindings.bindHolders (bindings : TargetBindings slots) (holders : List CounterHolder) :
    TargetBindings (.holdersResult :: slots) :=
  ⟨.holders holders :: bindings.values, bindings.valid⟩

def TargetRef.boundHolders : TargetRef (.holdersResult :: slots) .holders := ⟨0,rfl⟩

def TargetRef.boundObjects : TargetRef (.objectsResult :: slots) .objects := ⟨0,rfl⟩

def TargetRef.boundObject : TargetRef (.objectResult :: slots) .result := ⟨0,rfl⟩

@[simp] theorem TargetBindings.read_boundObject (env : TargetBindings slots) (r : Option Ref) :
    TargetRef.boundObject.read (env.bindObject r) = r := rfl

@[simp] theorem TargetRef.read_weaken (i : TargetRef slots use) (env : TargetBindings slots) (r : Option Ref) :
    i.weaken.read (env.bindObject r) = i.read env := by cases use <;> rfl

end Qedh
