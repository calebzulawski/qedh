import Qedh.Rules.CR301Artifacts
import Qedh.Rules.CR701Destruction
import Qedh.Rules.CR104Ending
import Qedh.Rules.CR102Players

namespace Qedh

inductive DeathCause | illegalAura | olderRole | zeroToughness | deathtouch | lethalDamage | zeroLoyalty | zeroDefense | legendRule | worldRule | sagaComplete
  deriving DecidableEq, Repr

inductive StateBasedAction | lose (player : Player) | die (object : Ref) (cause : DeathCause)
  | regenerate (object : Ref) (chooser : Player) (creators : List ResolutionSubject)
  | designateProtector (battle : Ref) (player : Player)
  | unattach (object : Ref)
  | ceaseAbility (id : Nat)
  | ceaseToken (object : Ref) | ceaseCopy (object : Ref)
  | cancelCounters (object : Ref) (pairs : Nat)
  | excessCounters (object : Ref) (kind : CounterKind) (count : Nat)
  | legend (controller : Player) (name : String) (members : List Ref)
  deriving DecidableEq, Repr

/-- A consequence proposed for the matching object in the current SBA batch. -/
inductive ObjectSBAResult
  | putInGraveyard (cause : DeathCause)
  | ceaseToken | ceaseCopy
  deriving DecidableEq, Repr

structure ObjectSBARule where
  clause : String
  condition : ObjectFilter
  result : ObjectSBAResult
  deriving DecidableEq, Repr

def ObjectSBARule.candidate (rule : ObjectSBARule) (board : Board α) (o : Object α) :
    Option StateBasedAction :=
  if rule.condition.matches board o then some (match rule.result with
    | .putInGraveyard cause => .die o.ref cause
    | .ceaseToken => .ceaseToken o.ref
    | .ceaseCopy => .ceaseCopy o.ref)
  else none

def cr704_5f : ObjectSBARule :=
  ⟨"704.5f", .both (.inZone .battlefield) (.toughnessAtMost 0), .putInGraveyard .zeroToughness⟩

/-- The token component of CR 704.5d. -/
def tokenOutsideBattlefield : ObjectSBARule :=
  ⟨"704.5d", .both .isToken (.neg (.inZone .battlefield)), .ceaseToken⟩

def copyOutsideZone : ObjectSBARule :=
  ⟨"704.5e", .both (.neg (.inZone .stack))
    (.either (.ofKind .spellCopy)
      (.both (.ofKind .cardCopy) (.both (.neg (.inZone .battlefield)) (.neg .livePreparedCopy)))), .ceaseCopy⟩

theorem cr704_5f_iff (board : Board α) (o : Object α) :
    cr704_5f.candidate board o = some (.die o.ref .zeroToughness) ↔
    o.zone = .battlefield ∧ ∃ pt, o.creatureStats = some pt ∧ pt.toughness ≤ 0 := by
  cases h : o.creatureStats with
  | none => simp [ObjectSBARule.candidate, cr704_5f, ObjectFilter.matches, h]
  | some pt =>
    by_cases hz : o.zone = .battlefield <;> by_cases ht : pt.toughness ≤ 0 <;>
      simp [ObjectSBARule.candidate, cr704_5f, ObjectFilter.matches, h, hz, ht]

/-- CR 704.5g in the marked-damage fragment, including indestructible. -/
def lethalMarkedDamage : ObjectSBARule :=
  ⟨"704.5g", .both (.inZone .battlefield) (.both (.neg (.toughnessAtMost 0))
    (.both .damageAtLeastToughness (.neg (.hasKeyword .indestructible)))), .putInGraveyard .lethalDamage⟩

def creatureDeathRules : List ObjectSBARule := [cr704_5f, lethalMarkedDamage]

/-- Groups retain the traversal order visible in a pending batch. Every
declaration observes the same board before any of its candidates are applied. -/
def tokenAndCreatureRules : List (List ObjectSBARule) := [[tokenOutsideBattlefield], creatureDeathRules]

def objectStateBasedRules : List (List ObjectSBARule) := [copyOutsideZone] :: tokenAndCreatureRules

def ObjectSBARule.collect (groups : List (List ObjectSBARule)) (board : Board α) : List StateBasedAction :=
  groups.flatMap fun rules => board.flatMap fun o => rules.filterMap (·.candidate board o)

def creatureDeath (o : Object α) : Option StateBasedAction :=
  creatureDeathRules.findSome? (·.candidate [] o)

/-- CR 704.5i/j. Name and controller come from the same derived board as
the other SBAs. Even a legend already due to die participates in the choice. -/
private def legendGroups (b : Board α) : List StateBasedAction := Id.run do
  let legends := b.filter fun o => o.zone == .battlefield && o.values.face.supertypes.contains .legendary
  let mut result := []
  for p in [Player.one, .two] do
    let mine := legends.filter (·.values.controller == some p)
    for name in (mine.flatMap (·.values.face.rulesNames)).eraseDups do
      let members := (mine.filter (·.values.face.hasName name)).map Object.ref
      if members.length > 1 && !result.any (fun | .legend _ _ rs => rs == members | _ => false) then
        result := .legend p name members :: result
  return result.reverse

/-- CR 704.5h, 702.2b. The damage source's deathtouch was observed at
the time it dealt damage. Destructibility is checked at this checkpoint. -/
def deathtouchLethal (s : State α) (o : Object α) : Bool :=
  o.zone == .battlefield && s.deathtouchDamage.contains o.ref && o.creatureStats.any (0 < ·.toughness) &&
    !o.values.face.keywords.contains .indestructible

private def permanentActions [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α) (o : Object α) : List StateBasedAction := Id.run do
  if o.zone != .battlefield then return []
  let pairs := min (o.card.counters.count .plusOne) (o.card.counters.count .minusOne)
  let removable := fun kind => (CounterRequest.mk (.object o.ref) kind (-1) none false).actual book board (o.card.counters.count kind) < 0
  let mut ds := if pairs > 0 && (removable .plusOne || removable .minusOne) then [.cancelCounters o.ref pairs] else []
  for kind in o.card.counters.eraseDups do
    if let some cap := o.counterLimit? kind then
      let extra := o.card.counters.count kind - cap
      if extra > 0 && removable kind then ds := .excessCounters o.ref kind extra :: ds
  if o.mustUnattach board s.attachmentProtection then ds := .unattach o.ref :: ds
  if o.values.face.isAura then
    if let some link := o.card.attachment then
      -- A creature Aura first becomes unattached (303.4d). An unattached Aura is put into its owner's graveyard at the next check.
      if (!o.values.face.types.contains .creature || link.target == .object o.ref) &&
          !o.canEnchant board link.target s.playerProtections (existing := true)
            (protectedAttachments := s.attachmentProtection) then
        ds := .die o.ref .illegalAura :: ds
    else ds := .die o.ref .illegalAura :: ds
  if o.values.face.isRole && o.card.attachedTo.any (fun host => (board.lookup host).any (·.zone == .battlefield)) &&
      board.any (fun newer => newer.zone == .battlefield && newer.values.face.isRole && newer.card.attachedTo == o.card.attachedTo &&
        newer.values.controller == o.values.controller && newer.card.attachmentTimestamp > o.card.attachmentTimestamp) then
    ds := .die o.ref .olderRole :: ds
  if deathtouchLethal s o then
    ds := .die o.ref .deathtouch :: ds
  if o.counterCharacteristic? .loyalty == some 0 then
    ds := .die o.ref .zeroLoyalty :: ds
  if s.sagaReadyToSacrifice o book then
    ds := .die o.ref .sagaComplete :: ds
  if let some eligible := o.values.controller.bind o.values.face.duelProtector? then
    let attacked := s.attackedPermanents.any fun a => !a.defenderRemoved && a.defender == o.ref &&
      s.attackingCreatures.contains a.attacker
    if o.card.protector != some eligible && (o.card.protector.isSome || !attacked) then
      ds := .designateProtector o.ref eligible :: ds
  if o.counterCharacteristic? .defense == some 0 then
    let fromBattle := fun (a : AbilityInstance α) => a.source == o.ref && match a.origin with
      | .trigger .. | .stateTrigger .. => true | _ => false
    if !o.values.face.isSiege ||
        (!s.waiting.any fromBattle && !s.stackAbilities.any (fun e => fromBattle e.ability)) then
      ds := .die o.ref .zeroDefense :: ds
  return ds

/-- CR 704.5k. The world present for the shortest time survives only if
it is unique. Ownership and control do not partition the comparison. -/
def worldRuleVictims (worlds : List (Ref × Nat)) : List Ref :=
  match worlds with
  | [] | [_] => []
  | _ :: _ :: _ =>
    let newest := (worlds.map Prod.snd).foldl max 0
    let tied := worlds.filter (·.2 == newest)
    match tied with
    | [(keep,_)] => (worlds.filter (·.1 != keep)).map Prod.fst
    | _ => worlds.map Prod.fst

def worldActions (s : State α) (board : Board α) : List StateBasedAction :=
  let worlds := board.filterMap fun o =>
    if o.isWorldPermanent then some (o.ref,(s.worldTenures.lookup o.ref).getD 0) else none
  (worldRuleVictims worlds).map fun r => .die r .worldRule

/-- CR 701.8b, 704.5f–h. Only the two damage-based actions destroy.
Other graveyard moves, including the legend rule, proceed independently. -/
def StateBasedAction.destruction? : StateBasedAction → Option Ref
  | .die r .lethalDamage | .die r .deathtouch => some r
  | _ => none

/-- CR 704.7. Collect the protection choices once per endangered permanent,
even if two actions would destroy it in the same batch. -/
def replaceDestructions (board : Board α) (actions : List StateBasedAction) : List StateBasedAction := Id.run do
  if !board.any (fun o => !o.card.regeneration.isEmpty) then return actions
  let offers := (actions.filterMap StateBasedAction.destruction?).eraseDups.filterMap fun r => do
    let o ← board.lookup r
    let options := o.card.regenerationChoices
    guard (!options.isEmpty)
    return (r, StateBasedAction.regenerate r o.controllerOrOwner options)
  return actions.filter (fun a => !a.destruction?.any (fun r => (offers.lookup r).isSome)) ++ offers.map Prod.snd

/-- Each permanent's controller supplies a choice when distinct protections
apply. A forced choice can be omitted. Reject stale and duplicate answers. -/
def regenerationSelections? (actions : List StateBasedAction) (choices : List (Ref × ResolutionSubject)) :
    Option (List (Ref × ResolutionSubject)) := do
  let offers := actions.filterMap fun | .regenerate r _ ids => some (r,ids) | _ => none
  guard ((choices.map Prod.fst).Nodup && choices.all (fun (r,_) => (offers.lookup r).isSome))
  offers.mapM fun (r,ids) => do
    match choices.lookup r, ids with
    | some selected, _ => guard (ids.contains selected); return (r,selected)
    | none, [only] => return (r,only)
    | _, _ => none

/-- CR 704.5a–c. Life and poison are current quantities. A failed draw is
remembered only until the next check, including a check that performs no actions. -/
def State.lossAtCheck [DecidableEq α] (s : State α) (b : Board α) (book : Rulebook α) (p : Player) : Bool :=
  (s.life p ≤ 0 || s.failedDraw p || 10 ≤ (s.playerCounters p).count .poison) &&
    b.permitsGameResult book .lose p

def State.finishStateBasedCheck (s : State α) : State α :=
  {s with failedDraw := .both false, deathtouchDamage := []}

/-- All members of a batch observe the same derived board (CR 704.3). -/
def pendingOn [DecidableEq α] (s : State α) (b : Board α) (book : Rulebook α := .empty) : List StateBasedAction :=
  let losses := [Player.one, .two].filterMap fun p =>
    if s.lossAtCheck b book p then some (.lose p) else none
  replaceDestructions b <| losses ++ ObjectSBARule.collect objectStateBasedRules b ++ b.flatMap (permanentActions book b s) ++ (legendGroups b ++ worldActions s b ++ s.exiledAbilities.map fun e => .ceaseAbility e.ability.id)

def pending [DecidableEq α] (s : State α) (book : Rulebook α := .empty) := pendingOn s s.board book

abbrev Stable [DecidableEq α] (s : State α) (book : Rulebook α := .empty) : Prop := pending s book = []

def State.continuingTriggerBatch (s : State α) : List (AbilityInstance α) :=
  if s.placingTriggerIds.isEmpty then [] else s.waiting.filter (fun a => s.placingTriggerIds.contains a.id)

/-- CR 603.3b. Triggers created while placing a batch wait until the current
batch has been placed by both players. -/
def State.triggersToPlace (s : State α) : List (AbilityInstance α) :=
  let continuing := s.continuingTriggerBatch
  if continuing.isEmpty then s.waiting else continuing

def State.nextTriggerController? (s : State α) : Option Player :=
  duelSeating.nextChooser? s.active (s.triggersToPlace.map AbilityInstance.controller)

inductive PriorityCheckpoint
  | stateBased (batch : List StateBasedAction) | stackTriggers (actor : Player) | grant (holder : Player)
  deriving DecidableEq, Repr

/-- CR 117.5. A priority window records who is due to receive it. This
query reports whether that player can act yet, or which work precedes it. -/
def State.priorityCheckpoint? [DecidableEq α] (s : State α) (book : Rulebook α := .empty) : Option PriorityCheckpoint := do
  let p ← s.procedure.priorityDue?
  guard (s.step != .untap)
  let batch := pending s book
  if s.continuingTriggerBatch.isEmpty && !batch.isEmpty then return .stateBased batch
  if s.waiting.isEmpty then return .grant p
  return .stackTriggers (← s.nextTriggerController?)

/-- Commit one batch. The supplied slot order chooses the relative order of
simultaneously arriving cards in each graveyard (CR 404.3). Omitted slots follow in board order. Existing graveyard cards remain below all new arrivals. -/
private def applyBatch (before s : State α) (board : Board α) (batch : List StateBasedAction) (graveOrder : List Nat) : State α :=
  let departing := (batch.filterMap fun | .die r _ => some r | _ => none).eraseDups
  let leaving := departing.map Ref.slot
  let toExile := (departing.filter fun r => board.graveyardDestination r == .exile).map Ref.slot
  let ordered := graveOrder ++ (leaving.filter (!graveOrder.contains ·)).mergeSort
  let exiles := ordered.filter toExile.contains
  let arrivals := fun owner => ordered.filter fun i =>
    !toExile.contains i && before.cards[i]?.any (·.owner == owner)
  let cards := s.cards.zipIdx.map fun (c, slot) =>
    let r : Ref := ⟨slot, c.generation⟩
    let c := match batch.findSome? (fun | .designateProtector battle p => if battle == r then some p else none | _ => none) with
      | some p => {c with protector := some p}
      | none => c
    if c.ceased then c
    else if batch.contains (.ceaseToken r) || batch.contains (.ceaseCopy r) then { c with ceased := true }
    else if batch.any (fun | .die ref _ => ref == r | _ => false) then
      if toExile.contains slot then
        c.enter .exile (exiles.idxOf slot) (firstStickerTime := before.nextEffectTimestamp+1) (objectTimestamp := before.nextEffectTimestamp)
      else c.enter .graveyard ((arrivals c.owner).idxOf slot) (firstStickerTime := before.nextEffectTimestamp+1) (objectTimestamp := before.nextEffectTimestamp)
    else if batch.contains (.unattach r) || c.attachedTo.any (fun host =>
        batch.any fun | .die victim _ | .ceaseCopy victim | .ceaseToken victim => victim == host | _ => false) then
      {c with attachment := none}
    else if c.place == .graveyard then {c with position := c.position + (arrivals c.owner).length}
    else if c.place == .exile then {c with position := c.position + exiles.length}
    else c
  let losers := batch.filterMap fun | .lose p => some p | _ => none
  { s.finishStateBasedCheck with cards, exiledAbilities := [], outcome := Outcome.ofEvent losers <|> s.outcome }

/-- Update earlier departure triggers only for the unattached-Aura SBA.
A destruction, a move to exile, or the loss of a different attachment cannot
supply the same receipt. New triggers from this batch capture simultaneous deaths. -/
def observeAuraDeaths (before after : State α) (actions : List StateBasedAction) : State α := Id.run do
  let receipts := actions.filterMap fun action => do
    let .die r .illegalAura := action | none
    let c ← before.cards[r.slot]?
    guard (c.generation == r.generation && c.attachment.isNone && after.arrivedInGraveyard r)
    return (r,c.attachmentTimestamp)
  if receipts.isEmpty then return after
  let update := fun (a : AbilityInstance α) => {a with enchantingAuras := a.enchantingAuras.map (EnchantingAura.observeOrphans receipts)}
  return {after with
    waiting := after.waiting.map update
    stackAbilities := after.stackAbilities.map fun e => {e with ability := update e.ability}}

/-- CR 725.1c/2c add a check independent of the ordinary priority procedure. -/
def State.stateBasedBatch? [DecidableEq α] (s : State α) (book : Rulebook α) : Option (List StateBasedAction) :=
  match s.procedure with
  | .openWindow (.ending _) =>
    let batch := pending s book
    if batch.isEmpty then none else some batch
  | _ => match s.priorityCheckpoint? book with
    | some (.stateBased batch) => some batch
    | _ => none

/-- One legal checkpoint round, when there is work to do. A resolving spell
can expose a transient lethal state without triggering a round. -/
def stateBasedRound [DecidableEq α] (s : State α) (graveOrder : List Nat) (keep : List Ref := [])
    (book : Rulebook α := .empty) (regeneration : List (Ref × ResolutionSubject) := []) : Option (State α) := do
  let batch ← s.stateBasedBatch? book
  let groups := batch.filterMap fun | .legend _ _ members => some members | _ => none
  guard (keep.length == groups.length)
  -- Each colliding name has one choice. A permanent can belong to two
  -- groups, so losing a comparison for either name sends it to the graveyard.
  let choices := groups.zip keep
  let removed ← if choices.all (fun (members,chosen) => members.contains chosen) then
    pure (choices.flatMap fun (members,chosen) => members.erase chosen)
    else do
      -- Earlier callers could supply independent groups' choices in any order.
      guard (keep.Nodup && keep.all groups.flatten.contains &&
        groups.all (fun rs => (keep.filter rs.contains).length == 1))
      pure (groups.flatten.filter (!keep.contains ·))
  let actions := batch ++ removed.map (fun r => .die r .legendRule)
  let before := s.board
  guard (graveOrder.Nodup && graveOrder.all (fun i => actions.any (fun | .die r _ => r.slot == i && before.graveyardDestination r == .graveyard | _ => false)))
  let shields ← regenerationSelections? actions regeneration
  let dying : List Ref := (actions.filterMap fun | .die r _ => some r | _ => none).eraseDups
  let removals := actions.flatMap fun action => match action with
    | .cancelCounters r n => [CounterRequest.mk (.object r) .plusOne (-(n : Int)) none false,
        ⟨.object r,.minusOne,-(n : Int),none,false⟩]
    | .excessCounters r kind n => [⟨.object r,kind,-(n : Int),none,false⟩]
    | _ => []
  let remembered := s.rememberSources before dying
  let (changed,receipts) := applyCounterRequests book remembered removals (fun _ => before)
  let regenerated := shields.foldl (fun st (r,creator) => st.regenerate r creator) changed
  let next := observeAuraDeaths s (applyBatch s regenerated before actions graveOrder) actions
  let next := recordTaps book s next (shields.map Prod.fst)
  let next := recordCounterReceipts book next receipts before
  let next := actions.foldl (fun st action => Id.run do
    let .unattach r := action | return st
    let some gear := s.board.lookup r | return st
    let some link := gear.card.attachment | return st
    if dying.contains r || link.target.ref?.any dying.contains then return st
    return recordEventOn book before st (.attachmentChanged .unattached r link.target)) next
  let sacrifices := actions.filterMap fun action => do
    let .die saga .sagaComplete := action | none
    return (saga,(← before.lookup saga).controllerOrOwner)
  return (recordDepartures book before next dying (sacrifices := sacrifices)).observeAttachmentProtection

/-- Reflexive at a stable or terminal state, otherwise take a complete batch
and recheck. Each player choice of graveyard order gives a possible derivation. -/
inductive SettlesWith [DecidableEq α] (book : Rulebook α) : State α → State α → Prop where
  | stable {s} : Stable s book → SettlesWith book s s
  | finished {s} : s.outcome.isSome = true → SettlesWith book s s
  | batch {s u t} (order : List Nat) {keep : List Ref} {regeneration : List (Ref × ResolutionSubject)} : stateBasedRound s order keep book regeneration = some u →
      SettlesWith book u t → SettlesWith book s t

abbrev Settles [DecidableEq α] := @SettlesWith α _ Rulebook.empty

theorem SettlesWith.endpoint [DecidableEq α] {book : Rulebook α} {s t : State α} (h : SettlesWith book s t) :
    Stable t book ∨ t.outcome.isSome = true := by
  induction h with
  | stable h => exact Or.inl h
  | finished h => exact Or.inr h
  | batch _ _ _ ih => exact ih

theorem Settles.endpoint [DecidableEq α] {s t : State α} (h : Settles s t) :
    Stable t ∨ t.outcome.isSome = true := SettlesWith.endpoint h

end Qedh
