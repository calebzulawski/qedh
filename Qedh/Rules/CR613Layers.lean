import Qedh.Rules.CR613Dependencies
import Qedh.Rules.CR310Battles
import Qedh.Rules.CR205TypeLine
import Qedh.Rules.CR208PowerToughness
import Qedh.Rules.CR109Objects
import Qedh.Rules.CR702Protection
import Qedh.Rules.CR113AbilityScope
import Qedh.Rules.CR611Conditions

namespace Qedh

/-- CR 305.6, 306.5b, 310.4b. Type changes precede intrinsic abilities. Layer six can then remove them. -/
def Face.intrinsicAbilities (f : Face α) : List (Ability α) := Id.run do
  let mana := if f.types.contains .land then
    (f.subtypes.filterMap Subtype.basicMana).map (fun m => Ability.tapForMana m) else []
  if !f.types.contains .planeswalker && !f.types.contains .battle then return mana
  let entry := [CounterCharacteristic.loyalty,.defense].filterMap fun which => do
    guard (f.types.contains which.cardType)
    let count : ObjectQuantity := match f.startingNumber which with
      | .fixed n => .fixed n | .variable => .announcedX
    return Ability.text (.staticRules {entersWith := [⟨which.counter,count,.controller⟩]})
  let siege := if f.isSiege then [Ability.text (.triggered (.counters .thisObject (some .defense) .lastRemoved)
    {instructions := [.withResult (.exile .source) (.offerCastFromExile .controller (.result .boundObject) .transformed .withoutManaCost)]})] else []
  return mana ++ entry ++ siege

private def addIntrinsicAbilities (o : Object α) : Object α :=
  let f := o.values.face
  {o with values.face.abilities := f.abilities ++ f.intrinsicAbilities}

/-- CR 305.7. Setting basic land types removes the text abilities of the
copiable face in layer four. Later ability-granting effects still apply. -/
def LandTypeChange.apply (change : LandTypeChange) (f : Face α) : Face α :=
  if !f.types.contains .land then f else
  match change with
  | .setBasic first more => f.changeTypeLine (.setSubtypes .land ((first :: more).map BasicLandType.subtype))
  | .add ts => f.changeTypeLine (.addSubtypes (ts.map LandType.subtype))

/-- A granted ability has no link to the printed color selection on another card. -/
def Ability.asGranted (a : Ability α) (time : Option Nat := some 0) : Ability α := match a with
  | .named key _ => .named key time
  | .text definition _ => .text definition time
  | .linked link definition => .linked {link with acquiredAt := time} definition
  | .continuous rule _ => .continuous rule time
  | .defines definition _ => .defines definition time
  | .graveyardCast permission _ => .graveyardCast permission time
  | .stackAlternative permission _ => .stackAlternative permission time
  | .protectsPlayer who quality link => .protectsPlayer who (quality.atGrant time) (link.map fun l => {l with acquiredAt := time})
  | .keyword (.protection quality except) => .keyword (.protection (quality.atGrant time) except)
  | .bearerGrants host (.keyword (.protection quality except)) =>
    .bearerGrants host (.keyword (.protection (quality.atGrant time) except))
  | .keyword .changeling => .defines (.keyword .changeling) time
  | .keyword .devoid => .defines (.keyword .devoid) time
  | .tapForCircledColors _ => .tapForCircledColors false
  | a => a

/-- A copy effect gives the copying object its own occurrence of a linked pair.
Other copiable abilities keep their printed meaning. -/
def Ability.copyLinks (a : Ability α) (time : Option Nat) : Ability α :=
  match a with
  | .named key _ => .named key none
  | .text definition _ => .text definition none
  | .linked link definition => .linked {link with acquiredAt := time} definition
  | .defines definition _ => .defines definition none
  | .graveyardCast permission _ => .graveyardCast permission none
  | .stackAlternative permission _ => .stackAlternative permission none
  | .protectsPlayer who quality link => .protectsPlayer who (quality.atGrant time) (link.map fun l => {l with acquiredAt := none})
  | .keyword (.protection quality except) => .keyword (.protection (quality.atGrant time) except)
  | .bearerGrants host (.keyword (.protection quality except)) =>
    .bearerGrants host (.keyword (.protection (quality.atGrant time) except))
  | other => other

def Modification.apply (change : Modification α) (v : Values α) (grantTime : Option Nat := some 0)
    (roomView : RoomFaces α → Face α := RoomFaces.combined) : Values α :=
  match change with
  | .copyFace face =>
    {v with
      face := {face with colors := face.baseColors, abilities := face.abilities.map (·.copyLinks grantTime)}
      manaValueBasis := none
      room := none
      inset := none}
  | .copyRoom faces =>
    let linked := fun (face : Face α) => {face with abilities := face.abilities.map (·.copyLinks grantTime)}
    let room : RoomFaces α := ⟨linked faces.left, linked faces.right⟩
    let face := roomView room
    {v with face := {face with colors := face.baseColors}, manaValueBasis := none, room := some room, inset := none}
  | .copyInset face inset =>
    let linked := fun f : Face α => {f with abilities := f.abilities.map (·.copyLinks grantTime)}
    {v with
      face := linked {face with colors := face.baseColors}
      manaValueBasis := none
      room := none
      inset := some {inset with face := linked inset.face}}
  | .insertName words after => {v with face.name := insertNameSticker v.face.rulesName words after, face.interchangeableName := none}
  | .setName name => {v with face.name := name, face.interchangeableName := none, face.additionalNames := []}
  | .addNames more => {v with face.additionalNames := (v.face.additionalNames ++ more).eraseDups}
  | .grantAbilities as => {v with face.abilities := v.face.abilities ++ as.map (·.asGranted grantTime)}
  | .setController p => { v with controller := some p }
  | .typeLine changes => {v with face := changes.foldl Face.changeTypeLine v.face}
  | .setTypes types => {v with face := v.face.changeTypeLine (.setTypes types)}
  | .landTypes types => {v with face := types.apply v.face}
  | .setColors colors => { v with face.colors := Color.normalize colors }
  | .addColors colors => { v with face.colors := Color.normalize (v.face.colors ++ colors) }
  | .setAbilities as => { v with face.abilities := as.map (·.asGranted grantTime) }
  | .loseKeyword k => {v with face.abilities := v.face.abilities.filter fun ability => ability.keyword? != some k}
  | .grantKeyword k => { v with face.abilities := v.face.abilities ++ [(Ability.keyword k).asGranted grantTime] }
  | .entryForm form =>
    let f := if form.subtypes.isEmpty then v.face else v.face.changeTypeLine (.addSubtypes form.subtypes)
    {v with face := {f with stats := some form.stats, starred := [], abilities := f.abilities ++ form.keywords.map Ability.keyword}}
  | .switchStats => {v with face.stats := some (v.face.stats.getD ⟨0,0⟩).swapped}
  | .setStat axis value => {v with face.stats := some ((v.face.stats.getD ⟨0,0⟩).set axis value)}
  | .setStats stats => { v with face.stats := some stats }
  | .addStats delta =>
    let pt := v.face.stats.getD ⟨0, 0⟩
    { v with face.stats := some ⟨pt.power + delta.power, pt.toughness + delta.toughness⟩ }

private def Modification.applyToObject (change : Modification α) (o : Object α) (time : Option Nat) : Object α :=
  let view := fun (room : RoomFaces α) => room.visible o.card.place o.card.unlockedDoors o.card.splitCast
  {o with values := change.apply o.values time view}

private def Modification.needsStats : Modification α → Bool
  | .switchStats | .setStat .. | .setStats _ | .addStats _ => true
  | _ => false

/-- CR 604.3. Oracle and pregame queries use the same layer changes as live
objects. The face needs neither a fabricated zone nor a reference. -/
def Face.definedQualities (f : Face α) : Face α :=
  let start : Values α := {face := {f with colors := f.baseColors}, controller := none}
  let values := f.abilities.foldl (fun v a =>
    match a.characteristicDefinition?.bind CharacteristicDefinition.earlyEffect? with
    | some (_,change) => change.apply v
    | none => v) start
  values.face

def Face.outsideGameCharacteristics (f : Face α) (owner : Player) (board : Board α) : Face α :=
  let defined := f.definedQualities
  {defined with stats := defined.outsideGameStats? owner board}

/-- The same characteristic operation can be supplied by a static ability
or by a resolving instruction with a fixed duration. -/
def TemporaryChange.component (p : Player) : TemporaryChange → Layer × Modification α
  | .gainControl => (.control, .setController p)
  | .typeLine changes => (.typeLine, .typeLine changes)
  | .setColors colors => (.color, .setColors colors)
  | .removeAbilities => (.ability, .setAbilities [])
  | .switchStats => (.ptSwitch, .switchStats)
  | .setStat axis n => (.ptSet, .setStat axis n)
  | .setStats pt => (.ptSet, .setStats pt)
  | .stats delta => (.ptModify, .addStats delta)
  | .loseKeyword k => (.ability, .loseKeyword k)
  | .tapForMana m rest => (.ability, .grantAbilities [.tapForMana m rest])
  | .keyword k => (.ability, .grantKeyword k)
  | .landTypes types => (.typeLine, .landTypes types)

/-- CR 604.2. Read the ability and its condition from the current objects. -/
def ContinuousSource.activePlayer? (src : ContinuousSource) (b : Board α) : Option Player := do
  let o ← b.lookup src.ref
  guard (src.rule.sourceScope.includes (.zone o.zone.kind) && o.values.face.abilities.any fun
    | .continuous rule t => rule == src.rule && t == src.grantTime
    | _ => false)
  let p := o.controllerOrOwner
  guard (src.rule.condition.all (DurationCondition.holds b src.ref p))
  return p

theorem ContinuousSource.inactive_outside_scope (src : ContinuousSource) (b : Board α) (o : Object α)
    (found : b.lookup src.ref = some o) (outside : src.rule.sourceScope.includes (.zone o.zone.kind) = false) :
    src.activePlayer? b = none := by simp [activePlayer?,found,outside,guard]

theorem ContinuousSource.inactive_without_source (src : ContinuousSource) (b : Board α)
    (absent : b.lookup src.ref = none) : src.activePlayer? b = none := by simp [activePlayer?,absent]

/-- Information read by this effect to determine its instruction. Two fixed
setters can overwrite one another while their instructions remain independent. -/
structure OperationWork where
  present : Bool := true
  recipients : List Ref := []
  subtypeOperands : List (List (List Subtype)) := []
  controllerOperand : Option Player := none
  definedStats : Option (Option Int × Option Int) := none
  deriving DecidableEq, Repr

/-- The fields of a single operation are also available directly. A
multi-operation effect carries the ordered dependency inputs of its parts. -/
structure LayerWork extends OperationWork where
  operations : List OperationWork := []
  deriving DecidableEq, Repr

private def Modification.applicable (op : Modification α) (o : Object α) := match op with
  | .landTypes _ => o.values.face.types.contains .land
  | _ => !op.needsStats || o.powerToughness.isSome

/-- One layer of a started continuous effect. All operations run on the
same object identities, in their written order, at a single timestamp. -/
private structure LayerOperations (α : Type) where
  recipients : List Ref
  grantTime : Option Nat
  changes : List (Modification α)

private def LayerOperations.write (ops : LayerOperations α) (op : Modification α) (o : Object α) : Object α :=
  if ops.recipients.contains o.ref && op.applicable o then
    op.applyToObject o ops.grantTime
  else o

private def LayerOperations.applyTo (ops : LayerOperations α) (o : Object α) : Object α :=
  ops.changes.foldl (fun obj op => ops.write op obj) o

private theorem LayerOperations.unchanged_outside (ops : LayerOperations α) (o : Object α)
    (h : ops.recipients.contains o.ref = false) : ops.applyTo o = o := by
  unfold applyTo
  generalize ops.changes = changes
  induction changes with
  | nil => rfl
  | cons op cs ih => simpa only [List.foldl_cons,write,h,Bool.false_and,Bool.false_eq_true,if_false] using ih

private theorem LayerOperations.applyTo_ref (ops : LayerOperations α) (o : Object α) :
    (ops.applyTo o).ref = o.ref := by
  unfold applyTo
  generalize ops.changes = changes
  induction changes generalizing o with
  | nil => rfl
  | cons op cs ih =>
    rw [List.foldl_cons,ih]
    unfold write
    split <;> rfl

private def LayerOperations.work (ops : LayerOperations α) (b : Board α) : List OperationWork :=
  (ops.changes.foldl (fun (acc : Board α × List OperationWork) op =>
    let selected := acc.1.filter fun o => ops.recipients.contains o.ref && op.applicable o
    let w : OperationWork := {
      recipients := selected.map Object.ref
      controllerOperand := match op with | .setController p => some p | _ => none
      subtypeOperands := match op with
        | .typeLine cs => selected.map (fun o => o.values.face.typeLine.subtypeOperands cs)
        | _ => []}
    (acc.1.map (ops.write op), w :: acc.2)) (b,[])).2.reverse

private def ContinuousSource.selectsRecipient (src : ContinuousSource) (b : Board α) (p : Player)
    (o : Object α) : Bool :=
  src.rule.recipientScope.includes (.zone o.zone.kind) &&
    (src.rule.controllers == .everyone || o.values.controller.any (src.rule.controllers.includes p)) &&
    (!src.rule.otherThanSource || o.ref != src.ref) &&
    (!src.rule.onBearer || (o.zone == .battlefield && (b.lookup src.ref).any
      (fun host => host.zone == .battlefield && host.card.attachedTo == some o.ref)))

private def Effect.inScope (e : Effect α) (b : Board α) (controller : Option Player) (o : Object α) : Bool :=
  (e.staticSource.all fun src => controller.any fun p => src.selectsRecipient b p o) &&
    e.selector.matches b o

private def Effect.operation (e : Effect α) (p : Option Player) : Modification α :=
  if e.staticSource.any (·.rule.change == .gainControl) then .setController (p.getD .one) else e.change

private def Effect.grantTime (e : Effect α) := if e.layer == .text then none else some e.timestamp

private def Effect.operations (e : Effect α) (b : Board α) (p : Option Player) : LayerOperations α :=
  ⟨(b.filter (e.inScope b p)).map Object.ref, e.grantTime, e.operation p :: e.additional⟩

def Effect.work (e : Effect α) (b : Board α) : LayerWork :=
  let p := e.staticSource.bind (·.activePlayer? b)
  let present := e.staticSource.isNone || p.isSome
  if e.additional.isEmpty then
    let selected := b.filter fun o => e.change.applicable o && e.inScope b p o
    {
      present, recipients := selected.map Object.ref
      subtypeOperands := match e.change with
        | .typeLine changes => selected.map fun o => o.values.face.typeLine.subtypeOperands changes
        | _ => []
      controllerOperand := e.staticSource.bind fun src => if src.rule.change == .gainControl then p else none}
  else
    let ops := e.operations b p
    {present, recipients := ops.recipients, operations := ops.work b}

def Effect.apply (e : Effect α) (b : Board α) : Board α :=
  let p := e.staticSource.bind (·.activePlayer? b)
  if e.additional.isEmpty then
    b.map fun o =>
      if e.change.applicable o && e.inScope b p o then (e.operation p).applyToObject o e.grantTime else o
  else b.map ((e.operations b p).applyTo ·)

theorem Effect.preserves_refs (e : Effect α) (b : Board α) :
    (e.apply b).map Object.ref = b.map Object.ref := by
  unfold apply
  split
  · simp [List.map_map,Function.comp_def,apply_ite,Modification.applyToObject]
  · simp [List.map_map,Function.comp_def,LayerOperations.applyTo_ref]

private def Layer.ordersCDA (l : Layer) := Layer.control.ctorIdx ≤ l.ctorIdx && l.ctorIdx ≤ Layer.ability.ctorIdx

def Effect.sameGroup (a b : Effect α) : Bool :=
  a.layer == b.layer && (!a.layer.ordersCDA || a.characteristicDefining == b.characteristicDefining)

def Effect.dependsOn (board : Board α) (e other : Effect α) : Bool :=
  e.layer == other.layer && e.characteristicDefining == other.characteristicDefining &&
    e.work board != e.work (other.apply board)

private def Effect.fixedStatWrite (e : Effect α) : Bool :=
  e.additional.isEmpty && e.staticSource.isNone && (match e.selector with | .ref _ | .any => true | _ => false) &&
    e.change.needsStats

private def applyInOrder (b : Board α) (es : List (Effect α)) := es.foldl (fun st e => e.apply st) b

private theorem applyInOrder_refs (b : Board α) (es : List (Effect α)) :
    (applyInOrder b es).map Object.ref = b.map Object.ref := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih => exact (ih _).trans (e.preserves_refs b)

private def applyEffects (b : Board α) : List (Effect α) → Board α
  | [] => b
  | [e] => e.apply b
  | e :: f :: rest =>
    let es := e :: f :: rest
    if es.all Effect.fixedStatWrite then applyInOrder b es
    else LayerOrder.run Effect.sameGroup Effect.dependsOn (fun st x => x.apply st) b es

private theorem applyEffects_refs (b : Board α) (es : List (Effect α)) :
    (applyEffects b es).map Object.ref = b.map Object.ref := by
  match es with
  | [] => rfl
  | [e] => exact e.preserves_refs b
  | e :: f :: rest =>
    simp only [applyEffects]
    split
    · apply applyInOrder_refs
    · apply LayerOrder.run_preserves
      exact fun st x => x.preserves_refs st

private def Effect.precedes (x y : Effect α) : Bool :=
  if x.layer != y.layer then x.layer.ctorIdx < y.layer.ctorIdx
  else if x.layer.ordersCDA &&
      x.characteristicDefining != y.characteristicDefining then x.characteristicDefining
  else x.timestamp ≤ y.timestamp

private def entryFormEffects (b : Board α) : List (Effect α) :=
  b.flatMap fun o => o.card.entryForms.map fun (t,form) =>
    {layer := .copy, selector := .ref o.ref, timestamp := t, change := .entryForm form}

/-- CR 613.2, 707.2. Capture copiable characteristics before control, text,
type, color, ability and P/T changes, counters, or intrinsic mana abilities. -/
def State.copiableValues? (s : State α) (r : Ref) : Option (Values α) :=
  let copying := entryFormEffects s.baseBoard ++ s.effects.filter fun e => e.layer == .copy || e.layer == .faceDown
  ((applyEffects s.baseBoard (orderedBy Effect.precedes copying)).lookup r).map (·.values)

def State.copiableFace? (s : State α) (r : Ref) : Option (Face α) :=
  (s.copiableValues? r).map Values.face

/-- CR 613.7c. Every keyword counter of this kind has the time of its latest placement. -/
private def keywordEffects (base : Board α) : List (Effect α) :=
  base.flatMap fun o => o.card.counters.filterMap fun
    | .keyword which =>
      if o.zone == .battlefield || o.card.kind == .card then
        some {
          layer := .ability, timestamp := ((o.card.counterStamps.lookup (.keyword which)).getD 0),
          selector := .ref o.ref, change := .grantKeyword which.grants}
      else none
    | _ => none

/-- CR 123.6–9. Selectors for power/toughness read the derived type line
at layer 7b. Name and ability stickers operate at layers 3 and 6. -/
private def stickerEffects (base : Board α) : List (Effect α) :=
  base.flatMap fun o => o.card.stickers.filterMap fun m => do
    guard (o.zone == .battlefield || o.card.kind == .card)
    let make := fun layer condition (change : Modification α) =>
      ({layer, selector := ObjectFilter.both (.ref o.ref) condition, change, timestamp := m.timestamp} : Effect α)
    match m.printed.text with
    | .art _ => none
    | .name words => some (make .text .any (.insertName words m.afterWords))
    | .ability a rest => some (make .ability .any (.grantAbilities (a :: rest)))
    | .powerToughness pt =>
      let eligible := if o.zone == .battlefield then ObjectFilter.hasType .creature
        else .either (.hasType .creature) (.subtype (.classified .artifact "Vehicle"))
      some (make .ptSet eligible (.setStats pt))

def State.nextEffectTimestamp (s : State α) : Nat :=
  let clocks := s.cards.flatMap fun c => [c.objectTimestamp, c.attachmentTimestamp] ++ c.counterStamps.map Prod.snd ++ c.stickers.map PlacedSticker.timestamp ++ c.entryForms.map Prod.fst
  -- A resolved grant can outlive its effect in a link or a pending ability.
  let linkTimes := s.cards.flatMap (fun c =>
      c.arrivalLinks.filterMap (·.link.acquiredAt) ++ c.linkedCardNames.filterMap (·.1.acquiredAt) ++
      c.chosenColors.filterMap (fun (link,_) => link.bind (·.acquiredAt)))
    ++ s.linkedInformation.filterMap (·.1.link.acquiredAt)
    ++ s.waiting.filterMap (·.link.bind AbilityLink.acquiredAt)
    ++ s.stackAbilities.filterMap (·.ability.link.bind AbilityLink.acquiredAt)
    ++ s.delayedAbilities.filterMap (·.link.bind AbilityLink.acquiredAt)
  ((s.effects.map Effect.timestamp ++ clocks ++ linkTimes).foldl max 0) + 1

/-- CR 613.4c, 613.7c. A counter contributes its own instruction at
its current timestamp. Other modifiers can depend on the P/T it changes. -/
def Board.statCounterEffects (b : Board α) : List (Effect α) := b.flatMap fun o =>
  o.card.counters.filterMap fun k => do
    let (r,delta) ← match k with
      | .powerToughness x y =>
        if (o.zone == .battlefield || o.card.kind == .card) && o.values.face.types.contains .creature then
          some (o.ref, Stats.mk x y) else none
      | .hone => do
        guard (o.zone == .battlefield && o.values.face.subtypes.contains (.classified .artifact "Equipment"))
        let host ← o.card.attachedTo.bind b.lookup
        guard (host.zone == .battlefield && host.values.face.types.contains .creature)
        pure (host.ref, Stats.mk 1 0)
      | _ => none
    return {layer := .ptModify, selector := .ref r, change := .addStats delta,
            timestamp := (o.card.counterStamps.lookup k).getD 0}

/-- Printed and copied definitions act in 7a. An ability acquired in layer
six sets P/T in 7b at the timestamp of the grant (CR 604.3a, 613.4). -/
inductive StatSetting (α : Type)
  | effect (e : Effect α)
  | definition (source : Ref) (d : StatDefinition) (granted : Option Nat)
  deriving DecidableEq, Repr

def StatSetting.layer : StatSetting α → Layer
  | .effect e => e.layer
  | .definition _ _ none => .ptDefine
  | .definition _ _ (some _) => .ptSet

def StatSetting.timestamp : StatSetting α → Nat
  | .effect e => e.timestamp
  | .definition _ _ t => t.getD 0

def StatSetting.precedes (a b : StatSetting α) : Bool :=
  if a.layer == b.layer then a.timestamp ≤ b.timestamp else a.layer.ctorIdx < b.layer.ctorIdx

def StatSetting.apply (b : Board α) : StatSetting α → Board α
  | .effect e => e.apply b
  | .definition r d _ => b.map fun o => {o with values :=
      if o.ref == r then match o.powerToughness with
        | some pt => {o.values with face.stats := some (d.evaluate b o.characteristicContext pt)}
        | none => o.values
      else o.values}

def StatSetting.work (b : Board α) : StatSetting α → LayerWork
  | .effect e => e.work b
  | .definition r d _ =>
    match b.lookup r with
    | some o => if o.powerToughness.isSome then
        {recipients := [r], definedStats := some (d.power.map (·.eval b o.characteristicContext),
          d.toughness.map (·.eval b o.characteristicContext))}
      else {}
    | none => {}

private def StatSetting.isCDA : StatSetting α → Bool
  | .definition _ _ t => t.isNone
  | .effect e => e.characteristicDefining

def StatSetting.dependsOn (b : Board α) (e other : StatSetting α) : Bool :=
  e.layer == other.layer && e.isCDA == other.isCDA && e.work b != e.work (other.apply b)

def StatSetting.run (b : Board α) (es : List (StatSetting α)) :=
  LayerOrder.run (fun a b => a.layer == b.layer) StatSetting.dependsOn StatSetting.apply b es

private theorem StatSetting.run_refs (b : Board α) (es : List (StatSetting α)) :
    (StatSetting.run b es).map Object.ref = b.map Object.ref := by
  apply LayerOrder.run_preserves
  intro st e
  cases e <;> simp [StatSetting.apply,Effect.preserves_refs]

def Board.statDefinitions (b : Board α) : List (StatSetting α) :=
  b.flatMap fun o => o.values.face.abilities.filterMap fun a => do
    let (.stats d,time) ← a.definitionAt (.zone o.zone.kind) | none
    return .definition o.ref d time

private def setBaseStats (b : Board α) (effects : List (Effect α)) : Board α :=
  let definitions := b.statDefinitions
  if definitions.isEmpty then applyEffects b effects
  else StatSetting.run b (orderedBy StatSetting.precedes (definitions ++ effects.map StatSetting.effect))

private theorem setBaseStats_refs (b : Board α) (es : List (Effect α)) :
    (setBaseStats b es).map Object.ref = b.map Object.ref := by
  unfold setBaseStats
  dsimp only
  split <;> simp [applyEffects_refs,StatSetting.run_refs]

/-- CR 702.151b. The attachment remembers whether the type-changing effect
started, even if the Equipment later loses reconfigure. -/
private def reconfigureEffects (board : Board α) : List (Effect α) := board.filterMap fun o => do
  let link ← o.card.attachment
  guard (link.reconfigured && o.zone == .battlefield && (link.target.ref?.bind board.lookup).isSome)
  return {layer := .typeLine, selector := .ref o.ref, timestamp := o.card.attachmentTimestamp, change := .typeLine [.removeTypes [.creature]]}

/-- CR 604.4. Only the current attachment and its live battlefield recipient
can supply the host for a static modifier. -/
def Object.attachedPermanent? (o : Object α) (board : Board α) : Option (Object α) := do
  guard (o.zone == .battlefield)
  let r ← o.card.attachedTo
  let host ← board.lookup r
  guard (host.zone == .battlefield)
  return host

theorem Object.attachedPermanent_iff (o host : Object α) (b : Board α) :
    o.attachedPermanent? b = some host ↔ o.zone = .battlefield ∧
      ∃ r, o.card.attachedTo = some r ∧ b.lookup r = some host ∧ host.zone = .battlefield := by
  simp [attachedPermanent?,Option.bind_eq_some_iff,guard]

/-- Discover effects on a bearer at the layer where they apply. A stat bonus
thus sees the abilities left on the Equipment after the ability layer. -/
def Board.bearerEffects (board : Board α) (layer : Layer) : List (Effect α) := board.flatMap fun o => Id.run do
  let some host := o.attachedPermanent? board | return []
  return o.values.face.abilities.filterMap fun a => do
    let (condition,change) ← match a,layer with
      | .bearerBonus condition delta, .ptModify => some (condition,Modification.addStats delta)
      | .bearerGrants condition (.keyword (.protection quality except)), .ability =>
        let choice := match quality with | .chosenColor link => some link | _ => none
        let grants : List (Ability α) := (quality.forCard o.card).map fun q =>
          let exception := match except with
            | .grantingAura => .aura o.ref
            | .alreadyAttached controllers =>
              .capturedAttachments ⟨o.attachmentOccurrence,host.ref,q,controllers,choice⟩
            | other => other
          .keyword (.protection q exception)
        if grants.isEmpty then none else some (condition,.grantAbilities grants)
      | .bearerGrants condition granted, .ability => some (condition,.grantAbilities [granted])
      | _,_ => none
    return {layer, timestamp := o.card.attachmentTimestamp, selector := .both (.ref host.ref) condition, change}

/-- Discover static abilities in their stated zones on the derived face. Their
source and grant time remain available for counterfactual dependency checks. -/
def Board.continuousEffects (b : Board α) (layer : Layer) : List (Effect α) := b.flatMap fun o => Id.run do
  let p := o.controllerOrOwner
  return o.values.face.abilities.filterMap fun
    | .continuous rule grantTime => do
      let (applies,change) := rule.change.component (α := α) p
      guard (rule.sourceScope.includes (.zone o.zone.kind) && rule.additional.isEmpty && applies == layer)
      return {
        layer, change, selector := rule.selector, staticSource := some ⟨o.ref,rule,grantTime⟩,
        timestamp := max (max o.card.objectTimestamp o.card.attachmentTimestamp) (grantTime.getD 0)}
    | _ => none

private def inLayer (b : Board α) (es : List (Effect α)) (l : Layer) : List (Effect α) :=
  orderedBy Effect.precedes ((es.filter (·.layer == l)) ++ b.characteristicEffects l ++ b.continuousEffects l ++ b.bearerEffects l)

private def Ability.isContinuous : Ability α → Bool
  | .continuous .. => true
  | a => a.definesEarlyCharacteristic

private def Ability.hasMultipleParts : Ability α → Bool
  | .continuous r _ => !r.additional.isEmpty
  | .bearerGrants _ a => a.hasMultipleParts
  | _ => false

private def Modification.supplies (test : Ability α → Bool) : Modification α → Bool
  | .grantAbilities as | .setAbilities as => as.any test
  | .copyFace f => f.abilities.any test
  | .copyRoom faces => faces.left.abilities.any test || faces.right.abilities.any test
  | .copyInset f _ => f.abilities.any test
  | _ => false

def Effect.supplies (e : Effect α) (test : Ability α → Bool) :=
  e.anyChange (·.supplies test)

/-- Boards without a selection to carry can reduce each layer directly. -/
private def runLayers (b : Board α) (es : List (Effect α)) (layers : List Layer) : Board α :=
  layers.foldl (fun board l => applyEffects board (inLayer board es l)) b

private theorem runLayers_refs (b : Board α) (es : List (Effect α)) (ls : List Layer) :
    (runLayers b es ls).map Object.ref = b.map Object.ref := by
  induction ls generalizing b with
  | nil => rfl
  | cons l ls ih => exact (ih _).trans (applyEffects_refs ..)

private def applyLayerRange (b : Board α) (es : List (Effect α)) (ls : List Layer) (discover : Bool) :=
  if discover then runLayers b es ls else applyEffects b es

private theorem applyLayerRange_refs (b : Board α) (es : List (Effect α)) (ls : List Layer) (discover : Bool) :
    (applyLayerRange b es ls discover).map Object.ref = b.map Object.ref := by
  cases discover <;> simp [applyLayerRange,runLayers_refs,applyEffects_refs]

private def retainBase (o : Object α) := {o with basePT := o.powerToughness}

/-- CR 613.6. Capture live identities once, at the scheduled application of
the first part. Later parts use the same identities throughout this board read. -/
structure StartedEffect where
  source : ContinuousSource
  timestamp : Nat
  controller : Player
  recipients : List Ref
  deriving DecidableEq, Repr

def ContinuousSource.start? (src : ContinuousSource) (time : Nat) (b : Board α) : Option StartedEffect := do
  let p ← src.activePlayer? b
  let selected := b.filter fun o => src.selectsRecipient b p o && src.rule.selector.matches b o
  return ⟨src,time,p,selected.map Object.ref⟩

private def ContinuousRule.changes (r : ContinuousRule) := r.change :: r.additional

private def TemporaryChange.layer (c : TemporaryChange) := (c.component (α := Unit) .one).1

private def ContinuousRule.firstLayer (r : ContinuousRule) :=
  r.additional.foldl (fun l c => if c.layer.ctorIdx < l.ctorIdx then c.layer else l) r.change.layer

private def StartedEffect.operations (e : StartedEffect) (layer : Layer) : List (Modification α) :=
  e.source.rule.changes.filterMap fun c =>
    let (l,op) := c.component e.controller
    if l == layer then some op else none

private def StartedEffect.part (e : StartedEffect) (l : Layer) : LayerOperations α :=
  ⟨e.recipients,some e.timestamp,e.operations l⟩

def StartedEffect.applyTo (e : StartedEffect) (layer : Layer) (o : Object α) : Object α :=
  (e.part layer).applyTo o

theorem StartedEffect.unchanged_outside (e : StartedEffect) (l : Layer) (o : Object α)
    (h : e.recipients.contains o.ref = false) : e.applyTo l o = o :=
  LayerOperations.unchanged_outside _ o h

private theorem StartedEffect.applyTo_ref (e : StartedEffect) (l : Layer) (o : Object α) :
    (e.applyTo l o).ref = o.ref := LayerOperations.applyTo_ref _ o

private def StartedEffect.work (e : StartedEffect) (l : Layer) (b : Board α) : LayerWork :=
  {recipients := e.recipients, operations := (e.part l).work b}

private inductive LayerInstruction (α : Type)
  | ordinary (setting : StatSetting α)
  | start (source : ContinuousSource) (timestamp : Nat)
  | resume (started : StartedEffect)
  deriving DecidableEq, Repr

private def Board.startingEffects (b : Board α) (l : Layer) : List (LayerInstruction α) :=
  b.flatMap fun o => o.values.face.abilities.filterMap fun
    | .continuous r t => if r.sourceScope.includes (.zone o.zone.kind) && !r.additional.isEmpty && r.firstLayer == l then
        some (.start ⟨o.ref,r,t⟩ (max (max o.card.objectTimestamp o.card.attachmentTimestamp) (t.getD 0)))
      else none
    | _ => none

private def LayerInstruction.time : LayerInstruction α → Nat
  | .ordinary s => s.timestamp | .start _ t => t | .resume e => e.timestamp

private def LayerInstruction.cda : LayerInstruction α → Bool
  | .ordinary s => s.isCDA | _ => false

private def LayerInstruction.work (l : Layer) (b : Board α) : LayerInstruction α → LayerWork
  | .ordinary s => s.work b
  | .resume e => e.work l b
  | .start src t => match src.start? t b with
    | none => {present := false}
    | some e => e.work l b

private structure LayerPass (α : Type) where
  board : Board α
  started : List StartedEffect := []

private def LayerInstruction.apply (l : Layer) (st : LayerPass α) : LayerInstruction α → LayerPass α
  | .ordinary s => {st with board := s.apply st.board}
  | .resume e => {st with board := st.board.map (e.applyTo l)}
  | .start src t => match src.start? t st.board with
    | none => st
    | some e => {board := st.board.map (e.applyTo l), started := st.started ++ [e]}

private theorem LayerInstruction.apply_refs (l : Layer) (st : LayerPass α) (i : LayerInstruction α) :
    ((i.apply l st).board.map Object.ref) = st.board.map Object.ref := by
  cases i with
  | ordinary s => cases s <;> simp [apply,StatSetting.apply,Effect.preserves_refs]
  | resume => simp [apply,List.map_map,Function.comp_def,StartedEffect.applyTo_ref]
  | start src t =>
    simp only [apply]
    split <;> simp [List.map_map,Function.comp_def,StartedEffect.applyTo_ref]

private def LayerPass.run (st : LayerPass α) (es : List (Effect α)) (l : Layer) : LayerPass α :=
  let b := st.board
  let defs := if l == .ptDefine || l == .ptSet then b.statDefinitions.filter (·.layer == l) else []
  let fixed := inLayer b es l ++ (if l == .ptModify then b.statCounterEffects else [])
  let pending := (defs ++ fixed.map StatSetting.effect).map LayerInstruction.ordinary ++ b.startingEffects l ++
    (st.started.filter fun e => e.source.rule.changes.any (·.layer == l)).map LayerInstruction.resume
  let ordered := orderedBy (fun a b => if l.ordersCDA && a.cda != b.cda then a.cda else a.time ≤ b.time) pending
  let waits := fun (s : LayerPass α) (a b : LayerInstruction α) => a.cda == b.cda &&
    a.work l s.board != a.work l (b.apply l s).board
  LayerOrder.run (fun a b => !l.ordersCDA || a.cda == b.cda) waits (fun s i => i.apply l s) st ordered

private theorem LayerPass.run_refs (st : LayerPass α) (es : List (Effect α)) (l : Layer) :
    ((st.run es l).board.map Object.ref) = st.board.map Object.ref :=
  LayerOrder.run_preserves _ _ _ (fun (s : LayerPass α) => s.board.map Object.ref)
    (fun s i => LayerInstruction.apply_refs l s i) _ _

private def LayerPass.derive (b : Board α) (effects : List (Effect α)) : Board α :=
  let layers : List Layer := [.control,.text,.typeLine,.color,.ability,.ptDefine,.ptSet,.ptModify,.ptSwitch]
  (layers.foldl (fun (st : LayerPass α) l =>
    let next := st.run effects l
    match l with
    | .typeLine => {next with board := next.board.map addIntrinsicAbilities}
    | .ptSet => {next with board := next.board.map retainBase}
    | _ => next) ⟨b,[]⟩).board

private theorem LayerPass.derive_refs (b : Board α) (es : List (Effect α)) :
    (LayerPass.derive b es).map Object.ref = b.map Object.ref := by
  unfold derive
  simp only [List.foldl_cons,List.foldl_nil,LayerPass.run_refs,List.map_map,Function.comp_def,
    addIntrinsicAbilities,retainBase]

/-- CR 400.7g. The acquired ability still acts in layer six on the stack.
Only the ability whose permission was used follows the card. -/
private def stackCastGrantEffects (b : Board α) : List (Effect α) :=
  b.filterMap fun o => do
    guard (o.zone == .stack)
    let grant ← o.card.stackCastGrant
    let (ability, timestamp) : Ability α × Nat := match grant with
      | .graveyard permission time => (.graveyardCast permission,time)
      | .alternative permission time => (.stackAlternative permission,time)
    return {
      layer := .ability, timestamp, selector := .ref o.ref
      change := .grantAbilities [ability]}

/-- CR 612 and 702.47c. The text is added after copying characteristics.
It comes from the casting choices of this stack incarnation. -/
private def spliceTextEffects (b : Board α) : List (Effect α) :=
  b.filterMap fun o => do
    guard (o.zone == .stack && !o.card.splices.isEmpty)
    return {
      layer := .text, timestamp := o.card.objectTimestamp, selector := .ref o.ref
      change := .grantAbilities o.card.spliceAbilities}

/-- CR 613.4. Read base P/T immediately after 7b. Counters and other
modifiers apply in 7c. Each switch acts on the resulting numbers in 7d. -/
def State.deriveBoard (s : State α) (base : Board α) : Board α :=
  if s.effects.isEmpty && base.all (fun o => o.card.stickers.isEmpty && o.card.counters.isEmpty && o.card.entryForms.isEmpty &&
      o.card.attachment.isNone && o.card.stackCastGrant.isNone && o.card.splices.isEmpty &&
      !o.values.face.abilities.any Ability.isContinuous) then
    if base.any (fun o => o.values.face.abilities.any fun | .defineStats .. | .chooseEntryForm .. => true | _ => false) then
      setBaseStats ((base.map Object.startingPT).map addIntrinsicAbilities) []
    else base.map addIntrinsicAbilities
  else
    let ordered := orderedBy Effect.precedes (reconfigureEffects base ++ entryFormEffects base ++ keywordEffects base ++
      stickerEffects base ++ stackCastGrantEffects base ++ spliceTextEffects base ++ s.effects)
    let (copy,others) := ordered.partition (·.layer.ctorIdx ≤ Layer.faceDown.ctorIdx)
    let printed := (applyEffects base copy).map Object.startingPT
    let discover := printed.any (fun o => o.card.attachment.isSome || o.values.face.abilities.any Ability.isContinuous) ||
      others.any (·.supplies Ability.isContinuous)
    if discover && (printed.any (fun o => o.values.face.abilities.any Ability.hasMultipleParts) ||
        others.any (·.supplies Ability.hasMultipleParts)) then LayerPass.derive printed others else
    let (early,late) := others.partition (·.layer.ctorIdx ≤ Layer.typeLine.ctorIdx)
    let typed := (applyLayerRange printed early [.control,.text,.typeLine] discover).map addIntrinsicAbilities
    let (beforePT,pt) := late.partition (·.layer.ctorIdx < Layer.ptDefine.ctorIdx)
    let abilities := applyLayerRange typed beforePT [.color,.ability] discover
    let (setting,afterBase) := pt.partition (·.layer.ctorIdx ≤ Layer.ptSet.ctorIdx)
    let defined := setBaseStats abilities (if discover then inLayer abilities setting .ptDefine ++ inLayer abilities setting .ptSet else setting)
    let statBoard := defined.map retainBase
    let (modifiers,switches) := afterBase.partition (·.layer != .ptSwitch)
    let mods := if discover then inLayer statBoard modifiers .ptModify else modifiers
    let modified := applyEffects statBoard (if base.any (fun o => !o.card.counters.isEmpty) then
      orderedBy Effect.precedes (mods ++ Board.statCounterEffects statBoard) else mods)
    applyLayerRange modified switches [.ptSwitch] discover

def State.board (s : State α) : Board α := s.deriveBoard s.baseBoard

/-- CR 604.7. Objects remembered by a resolving instruction never supply
characteristics or abilities to the current layer evaluation. -/
theorem State.board_ignores_resolution_departures (s : State α) (remembered : Board α) :
    ({s with resolutionDepartures := remembered} : State α).board = s.board := rfl

/-- Even user-defined continuous effects preserve object identity and order. -/
theorem State.board_refs (s : State α) : s.board.map Object.ref = s.baseBoard.map Object.ref := by
  have keep (o : Object α) : (addIntrinsicAbilities o).ref = o.ref := by
    rfl
  unfold State.board State.deriveBoard
  split
  · split <;> simp [setBaseStats_refs,List.map_map,Function.comp_def,Object.startingPT_ref,keep]
  have choice (p : Bool) (x y : Board α) : (if p then x else y).map Object.ref =
      (if p then x.map Object.ref else y.map Object.ref) := by cases p <;> rfl
  simp only [choice,ite_self,LayerPass.derive_refs,applyLayerRange_refs,applyEffects_refs,setBaseStats_refs,List.map_map,Function.comp_def,retainBase,Object.startingPT_ref,keep]

/-- Retired token slots stay reserved. Updating live objects never renumbers
the physical slots of cards, spells, or token references. -/
def State.mapObjects (s : State α) (f : Object α → Card α) : List (Card α) :=
  (s.board.foldl (fun cards o => cards.setIfInBounds o.ref.slot (f o)) s.cards.toArray).toList

end Qedh
