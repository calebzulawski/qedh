import Qedh.Rules.CR117Priority
import Qedh.Rules.CR608Procedure

namespace Qedh

variable {α : Type} [DecidableEq α]

inductive Move
  | answer (actor : Option Player) (input : ResolutionAnswer)
  | finishEnding
  | finishUntap
  | chooseUntap (actor : Player) (objects : List Ref)
  | act (actor : Player) (action : Action) (payment : Payment := {})
  | stateBased (graveyardOrder : List Nat) (keepLegends : List Ref := []) (regeneration : List (Ref × ResolutionSubject) := [])
  | stackTriggers (actor : Player) (choices : List TriggerChoice)
  | concede (actor : Player)
  | withReturnEntries (choices : List ReturnEntryChoice) (move : Move)
  deriving DecidableEq, Repr

/-- Named spellings of resolution answers for play, replay and pattern matching. -/
@[match_pattern] abbrev Move.answerManaPayment (actor : Player) (payment : Option Payment) : Move :=
  .answer (some actor) (.answerManaPayment payment)
@[match_pattern] abbrev Move.answerCost (actor : Player) (payment : Option Payment) (symbols : List SymbolPayment := [])
    (zonePayments : List (Nat × Ref) := []) : Move :=
  .answer (some actor) (.answerCost payment symbols zonePayments)
@[match_pattern] abbrev Move.castOfferedCard (actor : Player) (targets : Option (List Target)) (payment : Payment := {})
    (choices : AnnouncementChoices := {}) (modes : ModeChoices := []) (face : Option CastFace := none)
    (alternative : Option (CastAbilityLocation × StackCastAlternative) := none) : Move :=
  .answer (some actor) (.castOfferedCard targets payment choices modes face alternative)
@[match_pattern] abbrev Move.castFromExile (actor : Player) (targets : Option (List Target)) (payment : Payment := {})
    (choices : AnnouncementChoices := {}) (modes : ModeChoices := []) (face : Option CastFace := none)
    (alternative : Option (CastAbilityLocation × StackCastAlternative) := none) : Move :=
  .answer (some actor) (.castFromExile targets payment choices modes face alternative)
@[match_pattern] abbrev Move.castCardCopy (actor : Player) (targets : Option (List Target)) (payment : Payment := {})
    (choices : AnnouncementChoices := {}) (modes : ModeChoices := []) (face : Option CastFace := none)
    (alternative : Option (CastAbilityLocation × StackCastAlternative) := none) : Move :=
  .answer (some actor) (.castCardCopy targets payment choices modes face alternative)
@[match_pattern] abbrev Move.chooseLandPlay (actor : Player) (accept : Bool) : Move :=
  .answer (some actor) (.chooseLandPlay accept)
@[match_pattern] abbrev Move.changeTargets (actor : Player) (targets : Option (List Target)) : Move :=
  .answer (some actor) (.changeTargets targets)
@[match_pattern] abbrev Move.chooseCopyTargets (actor : Player) (targets : List Target) : Move :=
  .answer (some actor) (.chooseCopyTargets targets)
@[match_pattern] abbrev Move.chooseLifeTotals (actor : Player) (assignment : List (Player × Int)) : Move :=
  .answer (some actor) (.chooseLifeTotals assignment)
@[match_pattern] abbrev Move.chooseDrawReveal (actor : Player) (reveal : Bool) : Move :=
  .answer (some actor) (.chooseDrawReveal reveal)
@[match_pattern] abbrev Move.chooseDrawReplacement (actor : Player) (effect : DrawRuleId) : Move :=
  .answer (some actor) (.chooseDrawReplacement effect)
@[match_pattern] abbrev Move.chooseTokenReplacement (actor : Player) (effect : ReplacementRuleId) : Move :=
  .answer (some actor) (.chooseTokenReplacement effect)
@[match_pattern] abbrev Move.chooseDestructionReplacement (actor : Player) (effect : DestructionReplacement) : Move :=
  .answer (some actor) (.chooseDestructionReplacement effect)
@[match_pattern] abbrev Move.chooseDamageSource (actor : Player) (source : DamageSourceChoice) : Move :=
  .answer (some actor) (.chooseDamageSource source)
@[match_pattern] abbrev Move.chooseDamageReplacement (actor : Player) (choice : DamageSelection)
    (shares : List (Nat × Nat) := []) : Move :=
  .answer (some actor) (.chooseDamageReplacement choice shares)
@[match_pattern] abbrev Move.chooseSticker (actor : Player) (id : Option StickerId) : Move :=
  .answer (some actor) (.chooseSticker id)
@[match_pattern] abbrev Move.chooseSubtype (actor : Player) (spelling : String) : Move :=
  .answer (some actor) (.chooseSubtype spelling)
@[match_pattern] abbrev Move.chooseAttachment (actor : Player) (host : AttachmentTarget) : Move :=
  .answer (some actor) (.chooseAttachment host)
@[match_pattern] abbrev Move.orderEntryAttachments (actor : Player) (order : List Nat) : Move :=
  .answer (some actor) (.orderEntryAttachments order)
@[match_pattern] abbrev Move.reselectDefenders (actor : Player) (answers : List Attack) : Move :=
  .answer (some actor) (.reselectDefenders answers)
@[match_pattern] abbrev Move.chooseDivision (actor : Player) (shares : List (Target × Nat)) : Move :=
  .answer (some actor) (.chooseDivision shares)
@[match_pattern] abbrev Move.chooseNumber (actor : Player) (number : Nat) : Move :=
  .answer (some actor) (.chooseNumber number)
@[match_pattern] abbrev Move.dividePiles (actor : Player) (groups : List (List Ref)) : Move :=
  .answer (some actor) (.dividePiles groups)
@[match_pattern] abbrev Move.selectObject (actor : Player) (object : Ref) : Move :=
  .answer (some actor) (.selectObject object)
@[match_pattern] abbrev Move.selectObjects (actor : Player) (objects : List Ref) : Move :=
  .answer (some actor) (.selectObjects objects)
@[match_pattern] abbrev Move.selectHolders (actor : Player) (holders : List CounterHolder) : Move :=
  .answer (some actor) (.selectHolders holders)
@[match_pattern] abbrev Move.chooseEntryAttacker (actor : Player) (attacker : Ref) : Move :=
  .answer (some actor) (.chooseEntryAttacker attacker)
@[match_pattern] abbrev Move.chooseEntryDefender (actor : Player) (defender : Target) : Move :=
  .answer (some actor) (.chooseEntryDefender defender)
@[match_pattern] abbrev Move.chooseEntryForm (actor : Player) (index : Nat) : Move :=
  .answer (some actor) (.chooseEntryForm index)
@[match_pattern] abbrev Move.chooseCardName (actor : Player) (spelling : String) : Move :=
  .answer (some actor) (.chooseCardName spelling)
@[match_pattern] abbrev Move.chooseColor (actor : Player) (answer : ColorChoice) : Move :=
  .answer (some actor) (.chooseColor answer)
@[match_pattern] abbrev Move.chooseNamePosition (actor : Player) (afterWords : Nat) : Move :=
  .answer (some actor) (.chooseNamePosition afterWords)
@[match_pattern] abbrev Move.chooseMana (actor : Player) (units : List Mana) : Move :=
  .answer (some actor) (.chooseMana units)
@[match_pattern] abbrev Move.acceptSearch (actor : Player) (accept : Bool) : Move :=
  .answer (some actor) (.acceptSearch accept)
@[match_pattern] abbrev Move.findCards (actor : Player) (found : List Ref) : Move :=
  .answer (some actor) (.findCards found)
@[match_pattern] abbrev Move.chooseScry (actor : Player) (choice : LibrarySplit) : Move :=
  .answer (some actor) (.chooseScry choice)
@[match_pattern] abbrev Move.splitLibrary (actor : Player) (choice : LibrarySplit) : Move :=
  .answer (some actor) (.splitLibrary choice)
@[match_pattern] abbrev Move.findCardGroups (actor : Player) (groups : List (List Ref)) : Move :=
  .answer (some actor) (.findCardGroups groups)
@[match_pattern] abbrev Move.shuffleOutcome (order : List Ref) : Move :=
  .answer none (.shuffleOutcome order)
@[match_pattern] abbrev Move.orderLibrary (actor : Player) (order : List Ref) : Move :=
  .answer (some actor) (.orderLibrary order)
@[match_pattern] abbrev Move.orderGraveyard (actor : Player) (order : List Ref) : Move :=
  .answer (some actor) (.orderGraveyard order)
@[match_pattern] abbrev Move.confirm (actor : Player) (answer : Bool) : Move :=
  .answer (some actor) (.confirm answer)

private def performSpecial? (book : Rulebook α) (s : State α) (p : Player) (a : SpecialAction)
    (payment : Payment) : Option (State α) := do
  let prepared ← prepareSpecial? book ⟨s,s.board,p⟩ a
  let paid ← match prepared.cost with
    | none => do
      guard (payment == {})
      pure prepared.position
    | some cost => do
      let funded ← payMana book {prepared.position with window := .manaPayment p} p cost.mana payment
      payLife? book funded p cost.life
  return prepared.finish.apply paid book

/-- The declaration is atomic. Only the locked charges enter payment, even
if activating a mana ability changes a condition on the source of a cost. -/
def PreparedCombat.pay? (prepared : PreparedCombat α) (book : Rulebook α) (p : Player)
    (payment : Payment) (choices : List CombatCostChoice := []) (order : List CombatPaymentPart := []) :
    Option (State α) := do
  guard payment.ordinary
  if choices.isEmpty && order.isEmpty && prepared.charges.isEmpty then
    guard (payment == {})
    return prepared.position
  let costs ← prepared.lock? choices
  let ops ← LockedCombatCost.paymentOrder? costs order
  let mana := (LockedCombatCost.total costs).mana
  let funded ← if mana == {} then do
    guard (payment == {})
    pure prepared.position
    else activatePaymentSources? book p {prepared.position with window := .manaPayment p} payment.taps
  guard (mana == {} || (chooseFromPool? book funded p mana).isSome)
  return (← CombatPaymentOperation.payAll? ops book funded p (some payment.spent)).1

def commitCombat? (book : Rulebook α) (s : State α) (p : Player) (d : CombatDeclaration)
    (payment : Payment) (choices : List CombatCostChoice := []) (order : List CombatPaymentPart := []) : Option (State α) := do
  let prepared := d.prepare s
  let prepared := match d with
    | .attackers attacks =>
      {prepared with position := recordTaps book s prepared.position (attacks.map Attack.attacker)}
    | .blockers _ => prepared
  let paid ← prepared.pay? book p payment choices order
  match d with
  | .attackers attacks => return finishAttack book paid attacks (s.board.requiredAttackers p)
  | .blockers pairs =>
    let b := paid.board
    let pairs := pairs.filter fun pair => (combatant b p pair.blocker).isSome
    return declareBlockers book {paid with passed := false} pairs

def applyChoice (book : Rulebook α) (s : State α) (p : Player) (a : Action)
    (payment : Payment) : Option (State α) :=
  -- A legal priority action follows an SBA check, even when the batch was empty.
  let s := if s.window.checksState then s.finishStateBasedCheck else s
  let next := { s with passed := false }
  match a with
  | .cast r ts method choices modes face => commitCast book s p r ts payment (.byAction method) choices face modes
  | .activate r index ts choices mode modes => do
    let (cost, paying) ← activation? ⟨s, s.board, p⟩ book r index ts choices mode modes
    let funded ← payMana book paying p cost.mana payment
    return (← cost.finish? book funded p r).recordActivation r
  | .pass => some (passPriority book s p)
  | .special a => (performSpecial? book s p a payment).map fun t => {t with window := .priority p, passed := false}
  | .tapForMana r m => some (produceMana next p r m book)
  | .attack rs costs order => commitCombat? book s p (.attackers (rs.map fun r => ⟨r, .player p.opponent⟩)) payment costs order
  | .attackDefenders attacks costs order => commitCombat? book s p (.attackers attacks) payment costs order
  | .block pairs costs order => commitCombat? book s p (.blockers pairs) payment costs order
  | .damage hits => some (dealCombat next hits book)
  | .discard rs => some (finishCleanup (next.discardTogether book rs) book)

def paymentFits (a : Action) (payment : Payment) : Bool :=
  match a with | .cast .. | .activate .. | .special .. | .attack .. | .attackDefenders .. | .block .. => true | _ => payment == {}

/-- Small-step semantics. A player step needs a derivation of the proposal's
legality as well as a valid realization of its choices. SBAs are a game action. -/
inductive MoveStep (book : Rulebook α) (s : State α) : Move → State α → Prop where
  | finishEnding : finishEarlyEnd? book s = some t → MoveStep book s .finishEnding (s.observeGameTransition t book)
  | finishUntap : finishUntap? book s = some t → MoveStep book s .finishUntap (s.observeGameTransition t book)
  | chooseUntap (p rs) : chooseUntap? book s p rs = some t → MoveStep book s (.chooseUntap p rs) (s.observeGameTransition t book)
  | answer (actor input) : answerResolution? book s actor input = some t →
      MoveStep book s (.answer actor input) (s.observeGameTransition t book)
  | concede (p) : s.outcome = none →
      MoveStep book s (.concede p) { s with outcome := some (.winner p.opponent) }
  | stateBased (order keep regeneration) : stateBasedRound s order keep book regeneration = some t → MoveStep book s (.stateBased order keep regeneration) (s.observeGameTransition t book)
  | stackTriggers (p choices) : stackTriggers? s p choices book = some t →
      MoveStep book s (.stackTriggers p choices) (s.observeGameTransition t book)
  | act : Legal book s p a → paymentFits a payment = true →
      applyChoice book s p a payment = some t → MoveStep book s (.act p a payment) (s.observeGameTransition t book)

variable {book : Rulebook α} {s t u : State α} {p : Player} {a : Action}

theorem MoveStep.action_legal (h : MoveStep book s (.act p a payment) t) :
    Legal book s p a := by
  cases h with | act legal _ _ => exact legal

/-- CR 116.1/3 and 117.3c. Every successful special action starts and ends
at its actor's priority window and interrupts consecutive passes. -/
theorem MoveStep.special_priority (h : MoveStep book s (.act p (.special a') payment) t) :
    s.window = .priority p ∧ t.window = .priority p ∧ t.passed = false := by
  cases h with
  | act legal _ applied =>
    refine ⟨legal.2.2.2.1, ?_⟩
    simp only [applyChoice, Option.map_eq_some_iff] at applied
    obtain ⟨_, _, rfl⟩ := applied
    exact State.observeGameTransition_preserves_priority ..

private def performMove? (book : Rulebook α) (s : State α) : Move → Option (State α)
  | .withReturnEntries .. => none
  | .finishEnding => finishEarlyEnd? book s
  | .finishUntap => finishUntap? book s
  | .chooseUntap p rs => chooseUntap? book s p rs
  | .answer actor input => answerResolution? book s actor input
  | .concede p => if s.outcome = none then some { s with outcome := some (.winner p.opponent) } else none
  | .stateBased order keep regeneration => stateBasedRound s order keep book regeneration
  | .stackTriggers p choices => stackTriggers? s p choices book
  | .act p a payment =>
    if Legal book s p a ∧ paymentFits a payment = true then
      applyChoice book s p a payment
    else none

/-- Observe continuous world tenure at every decision boundary as well as
within resolving instructions. Concession changes only the outcome. -/
private def Move.finish (m : Move) (book : Rulebook α) (s t : State α) : State α :=
  match m with | .concede _ => t | _ => s.observeGameTransition t book

def playCore? (book : Rulebook α) (s : State α) (m : Move) : Option (State α) :=
  (performMove? book s m).map (m.finish book s)

@[simp] private theorem playCore_concede (book : Rulebook α) (s : State α) (p : Player) :
    playCore? book s (.concede p) = if s.outcome = none then some {s with outcome := some (.winner p.opponent)} else none := by
  by_cases h : s.outcome = none <;> simp [playCore?, performMove?, Move.finish, h]

private theorem playCore_iff : playCore? book s m = some t ↔ MoveStep book s m t := by
  constructor
  · intro step
    obtain ⟨u, raw, rfl⟩ := Option.map_eq_some_iff.mp step
    cases m with
    | withReturnEntries _ _ => contradiction
    | finishEnding => exact MoveStep.finishEnding raw
    | finishUntap => exact MoveStep.finishUntap raw
    | chooseUntap p rs => exact MoveStep.chooseUntap p rs raw
    | answer actor input => exact MoveStep.answer actor input raw
    | stateBased order keep regeneration => exact MoveStep.stateBased order keep regeneration raw
    | stackTriggers p choices => exact MoveStep.stackTriggers p choices raw
    | concede p =>
      simp only [performMove?] at raw
      split at raw
      · cases raw
        exact .concede p ‹_›
      · contradiction
    | act p a payment =>
      simp only [performMove?] at raw
      split at raw
      · rename_i premises
        exact MoveStep.act premises.1 premises.2 raw
      · contradiction
  · intro h
    cases h <;> simp_all [playCore?, performMove?, Move.finish]

/-- Every entry decision is consumed at the event to which it belongs. The
underlying step sees all mandatory choices even if the event occurs in the
middle of another instruction or a cost payment. -/
def Transitions (book : Rulebook α) (s : State α) (move : Move) (t : State α) : Prop :=
  match move with
  | .concede _ => MoveStep book s move t
  | .withReturnEntries choices step => choices ≠ [] ∧ s.returnInputs = some [] ∧
      MoveStep book {s with returnInputs := some choices} step t ∧ t.returnInputs = some []
  | _ => MoveStep book s move t ∧ t.returnInputs = some []

def play? (book : Rulebook α) (s : State α) (move : Move) : Option (State α) :=
  let complete := fun (result : Option (State α)) => result.filter (fun t => t.returnInputs == some [])
  match move with
  | .concede _ => playCore? book s move
  | .withReturnEntries choices step =>
    if choices ≠ [] ∧ s.returnInputs = some [] then
      complete (playCore? book {s with returnInputs := some choices} step) else none
  | _ => complete (playCore? book s move)

theorem play_iff : play? book s m = some t ↔ Transitions book s m t := by
  cases m <;> simp only [play?,Transitions,Option.filter_eq_some_iff,beq_iff_eq,playCore_iff]
  split <;> simp_all [Option.filter_eq_some_iff,playCore_iff]

@[simp] theorem play_concede (book : Rulebook α) (s : State α) (p : Player) :
    play? book s (.concede p) = if s.outcome = none then some {s with outcome := some (.winner p.opponent)} else none :=
  playCore_concede book s p

theorem Transitions.action_legal (h : Transitions book s (.act p a payment) t) : Legal book s p a :=
  MoveStep.action_legal h.1

theorem Transitions.special_priority (h : Transitions book s (.act p (.special a') payment) t) :
    s.window = .priority p ∧ t.window = .priority p ∧ t.passed = false := MoveStep.special_priority h.1

instance (book : Rulebook α) (s : State α) (m : Move) (t : State α) :
    Decidable (Transitions book s m t) :=
  decidable_of_iff _ play_iff

theorem Transitions.deterministic (a : Transitions book s m t) (b : Transitions book s m u) : t = u :=
  Option.some.inj ((play_iff.mpr a).symm.trans (play_iff.mpr b))

inductive Plays (book : Rulebook α) : State α → List Move → State α → Prop where
  | nil (s) : Plays book s [] s
  | cons {s u t : State α} : Transitions book s m u → Plays book u ms t → Plays book s (m :: ms) t

def replay (book : Rulebook α) (s : State α) (moves : List Move) : Option (State α) :=
  moves.foldlM (play? book) s

theorem replay_iff : replay book s ms = some t ↔ Plays book s ms t := by
  induction ms generalizing s with
  | nil =>
    simp only [replay, List.foldlM_nil, pure, Option.some.injEq]
    exact ⟨fun h => h ▸ .nil _, fun | .nil _ => rfl⟩
  | cons m ms ih =>
    constructor
    · intro h
      cases step : play? book s m with
      | none => simp [replay, List.foldlM_cons, step] at h
      | some u =>
        exact .cons (play_iff.mp step) (ih.mp (by simpa [replay, List.foldlM_cons, step] using h))
    · intro h
      cases h with
      | cons step rest =>
        have step := play_iff.mpr step
        simpa [replay, List.foldlM_cons, step] using ih.mpr rest

instance (book : Rulebook α) (s : State α) (ms : List Move) (t : State α) :
    Decidable (Plays book s ms t) :=
  decidable_of_iff _ replay_iff

end Qedh
