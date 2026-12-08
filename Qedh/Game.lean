import Qedh.Rules.CR117Priority
import Qedh.Rules.CR601Casting

namespace Qedh

variable {α : Type} [DecidableEq α]

inductive Move
  | finishUntap
  | answerManaPayment (actor : Player) (payment : Option Payment)
  | answerCost (actor : Player) (payment : Option Payment) (symbols : List SymbolPayment := [])
  | act (actor : Player) (action : Action) (payment : Payment := {})
  | stateBased (graveyardOrder : List Nat) (keepLegends : List Ref := [])
  | stackTriggers (actor : Player) (choices : List TriggerChoice)
  | castFromExile (actor : Player) (targets : Option (List Target)) (payment : Payment := {}) (choices : AnnouncementChoices := {}) (modes : ModeChoices := [])
  | castCardCopy (actor : Player) (targets : Option (List Target)) (payment : Payment := {}) (choices : AnnouncementChoices := {}) (modes : ModeChoices := [])
  | chooseLandPlay (actor : Player) (accept : Bool)
  | changeTargets (actor : Player) (targets : Option (List Target))
  | chooseCopyTargets (actor : Player) (targets : List Target)
  | chooseLifeTotals (actor : Player) (assignment : List (Player × Int))
  | chooseDrawReveal (actor : Player) (reveal : Bool)
  | chooseDrawReplacement (actor : Player) (effect : DrawRuleId)
  | chooseTokenReplacement (actor : Player) (effect : ReplacementRuleId)
  | chooseDamageSource (actor : Player) (source : DamageSourceChoice)
  | chooseSticker (actor : Player) (id : Option StickerId)
  | chooseSubtype (actor : Player) (spelling : String)
  | chooseAttachment (actor : Player) (host : AttachmentTarget)
  | orderEntryAttachments (actor : Player) (order : List Nat)
  | reselectDefenders (actor : Player) (answers : List Attack)
  | chooseDivision (actor : Player) (shares : List (Target × Nat))
  | selectObject (actor : Player) (object : Ref)
  | chooseEntryAttacker (actor : Player) (attacker : Ref)
  | chooseEntryDefender (actor : Player) (defender : Target)
  | chooseEntryForm (actor : Player) (index : Nat)
  | chooseCardName (actor : Player) (spelling : String)
  | chooseNamePosition (actor : Player) (afterWords : Nat)
  | chooseMana (actor : Player) (units : List Mana)
  | acceptSearch (actor : Player) (accept : Bool)
  | findCards (actor : Player) (found : List Ref)
  | chooseScry (actor : Player) (choice : LibrarySplit)
  | findCardGroups (actor : Player) (groups : List (List Ref))
  | shuffleOutcome (order : List Ref)
  | orderLibrary (actor : Player) (order : List Ref)
  | orderGraveyard (actor : Player) (order : List Ref)
  | concede (actor : Player)
  deriving DecidableEq, Repr

def Window.inBasicPlay : Window → Bool
  | .priority _ | .turnAction | .assignBlockerDamage _ | .searching .. | .manaPayment _ => true
  | _ => false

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
    (payment : Payment) : Option (State α) := do
  let cost := prepared.total
  let funded ← if cost.mana == {} then do
    guard (payment == {})
    pure prepared.position
    else payMana book {prepared.position with window := .manaPayment p} p cost.mana payment
  payLife? book funded p cost.life

def commitCombat? (book : Rulebook α) (s : State α) (p : Player) (d : CombatDeclaration)
    (payment : Payment) : Option (State α) := do
  let paid ← (d.prepare s).pay? book p payment
  match d with
  | .attackers attacks => return finishAttack book paid attacks
  | .blockers pairs =>
    let b := paid.board
    let pairs := pairs.filter fun pair => (combatant b p pair.blocker).isSome
    return declareBlockers book {paid with passed := false} pairs

def applyChoice (book : Rulebook α) (s : State α) (p : Player) (a : Action)
    (payment : Payment) : Option (State α) :=
  -- A legal priority action follows an SBA check, even when the batch was empty.
  let s := if s.window.checksState then {s with deathtouchDamage := []} else s
  let next := { s with passed := false }
  match a with
  | .cast r ts method choices modes => commitCast book s p r ts payment (.byAction method) choices (modes := modes)
  | .activate r index ts choices mode modes => do
    let (cost, paying) ← activation? ⟨s, s.board, p⟩ book r index ts choices mode modes
    let funded ← payMana book paying p cost.mana payment
    cost.finish? book funded p r s.nextAbilityId
  | .pass => some (passPriority book s p)
  | .special a => (performSpecial? book s p a payment).map fun t => {t with window := .priority p, passed := false}
  | .tapForMana r m => some (produceMana next p r m book)
  | .attack rs => commitCombat? book s p (.attackers (rs.map fun r => ⟨r, .player p.opponent⟩)) payment
  | .attackDefenders attacks => commitCombat? book s p (.attackers attacks) payment
  | .block pairs => commitCombat? book s p (.blockers pairs) payment
  | .damage hits => some (dealCombat next hits book)
  | .discard rs => some (finishCleanup (rs.foldl State.discardCard next) book)

def paymentFits (a : Action) (payment : Payment) : Bool :=
  match a with | .cast .. | .activate .. | .special .. | .attack .. | .attackDefenders .. | .block .. => true | _ => payment == {}

/-- Small-step semantics. A player step needs a derivation of the proposal's
legality as well as a valid realization of its choices. SBAs are a game action. -/
inductive Transitions (book : Rulebook α) (s : State α) : Move → State α → Prop where
  | finishUntap : finishUntap? book s = some t → Transitions book s .finishUntap (s.observeTransition t)
  | answerManaPayment (p pay) : answerManaPayment? book s p pay = some t → Transitions book s (.answerManaPayment p pay) (s.observeTransition t)
  | answerCost (p pay symbols) : answerCost? book s p pay symbols = some t → Transitions book s (.answerCost p pay symbols) (s.observeTransition t)
  | chooseLandPlay (p accept) : chooseLandPlay? book s p accept = some t → Transitions book s (.chooseLandPlay p accept) (s.observeTransition t)
  | castFromExile (p ts pay choices modes) : castFromExile? book s p ts pay choices modes = some t → Transitions book s (.castFromExile p ts pay choices modes) (s.observeTransition t)
  | castCardCopy (p ts pay choices modes) : castCardCopy? book s p ts pay choices modes = some t → Transitions book s (.castCardCopy p ts pay choices modes) (s.observeTransition t)
  | changeTargets (p ts) : chooseTargetChange? book s p ts = some t → Transitions book s (.changeTargets p ts) (s.observeTransition t)
  | chooseCopyTargets (p ts) : chooseCopyTargets? book s p ts = some t →
      Transitions book s (.chooseCopyTargets p ts) (s.observeTransition t)
  | chooseLifeTotals (p totals) : chooseLifeTotals? book s p totals = some t → Transitions book s (.chooseLifeTotals p totals) (s.observeTransition t)
  | chooseDrawReveal (p reveal) : chooseDrawReveal? book s p reveal = some t → Transitions book s (.chooseDrawReveal p reveal) (s.observeTransition t)
  | chooseDrawReplacement (p effect) : chooseDrawReplacement? book s p effect = some t → Transitions book s (.chooseDrawReplacement p effect) (s.observeTransition t)
  | chooseTokenReplacement (p effect) : chooseTokenReplacement? book s p effect = some t → Transitions book s (.chooseTokenReplacement p effect) (s.observeTransition t)
  | chooseDamageSource (p src) : chooseDamageSource? book s p src = some t → Transitions book s (.chooseDamageSource p src) (s.observeTransition t)
  | chooseSticker (p id) : chooseSticker? book s p id = some t → Transitions book s (.chooseSticker p id) (s.observeTransition t)
  | chooseSubtype (p spelling) : chooseSubtype? book s p spelling = some t → Transitions book s (.chooseSubtype p spelling) (s.observeTransition t)
  | chooseAttachment (p host) : chooseAttachment? book s p host = some t → Transitions book s (.chooseAttachment p host) (s.observeTransition t)
  | orderEntryAttachments (p order) : orderEntryAttachments? book s p order = some t → Transitions book s (.orderEntryAttachments p order) (s.observeTransition t)
  | reselectDefenders (p answers) : chooseAttackDefenders? book s p answers = some u → Transitions book s (.reselectDefenders p answers) (s.observeTransition u)
  | chooseDivision (p ds) : chooseDivision? book s p ds = some u → Transitions book s (.chooseDivision p ds) (s.observeTransition u)
  | selectObject (p r) : selectObject? book s p r = some u → Transitions book s (.selectObject p r) (s.observeTransition u)
  | chooseEntryAttacker (p r) : chooseEntryAttacker? book s p r = some u → Transitions book s (.chooseEntryAttacker p r) (s.observeTransition u)
  | chooseEntryDefender (p t) : chooseEntryDefender? book s p t = some u → Transitions book s (.chooseEntryDefender p t) (s.observeTransition u)
  | chooseEntryForm (p i) : chooseEntryForm? book s p i = some t → Transitions book s (.chooseEntryForm p i) (s.observeTransition t)
  | chooseCardName (p spelling) : chooseCardName? book s p spelling = some t → Transitions book s (.chooseCardName p spelling) (s.observeTransition t)
  | chooseNamePosition (p after) : chooseNamePosition? book s p after = some t → Transitions book s (.chooseNamePosition p after) (s.observeTransition t)
  | chooseMana (p units) : chooseMana? book s p units = some t → Transitions book s (.chooseMana p units) (s.observeTransition t)
  | acceptSearch (p yes) : acceptSearch? book s p yes = some t → Transitions book s (.acceptSearch p yes) (s.observeTransition t)
  | findCards (p rs) : findCards? book s p rs = some t → Transitions book s (.findCards p rs) (s.observeTransition t)
  | chooseScry (p choice) : chooseScry? book s p choice = some t → Transitions book s (.chooseScry p choice) (s.observeTransition t)
  | findCardGroups (p groups) : findCardGroups? book s p groups = some t → Transitions book s (.findCardGroups p groups) (s.observeTransition t)
  | shuffleOutcome (order) : shuffleOutcome? book s order = some t → Transitions book s (.shuffleOutcome order) (s.observeTransition t)
  | orderLibrary (p order) : orderLibrary? book s p order = some t → Transitions book s (.orderLibrary p order) (s.observeTransition t)
  | orderGraveyard (p order) : orderGraveyard? book s p order = some t → Transitions book s (.orderGraveyard p order) (s.observeTransition t)
  | concede (p) : s.outcome = none →
      Transitions book s (.concede p) { s with outcome := some (.winner p.opponent) }
  | stateBased (order keep) : stateBasedRound s order keep book = some t → Transitions book s (.stateBased order keep) (s.observeTransition t)
  | stackTriggers (p choices) : stackTriggers? s p choices book = some t →
      Transitions book s (.stackTriggers p choices) (s.observeTransition t)
  | act : s.window.inBasicPlay = true → Legal book s p a → paymentFits a payment = true →
      applyChoice book s p a payment = some t → Transitions book s (.act p a payment) (s.observeTransition t)

variable {book : Rulebook α} {s t u : State α} {p : Player} {a : Action}

theorem Transitions.action_legal (h : Transitions book s (.act p a payment) t) :
    Legal book s p a := by
  cases h with | act _ legal _ _ => exact legal

/-- CR 116.1/3 and 117.3c. Every successful special action starts and ends
at its actor's priority window and interrupts consecutive passes. -/
theorem Transitions.special_priority (h : Transitions book s (.act p (.special a') payment) t) :
    s.window = .priority p ∧ t.window = .priority p ∧ t.passed = false := by
  cases h with
  | act _ legal _ applied =>
    refine ⟨legal.2.2.2.1, ?_⟩
    simp only [applyChoice, Option.map_eq_some_iff] at applied
    obtain ⟨_, _, rfl⟩ := applied
    exact ⟨rfl,rfl⟩

private def performMove? (book : Rulebook α) (s : State α) : Move → Option (State α)
  | .finishUntap => finishUntap? book s
  | .answerManaPayment p pay => answerManaPayment? book s p pay
  | .answerCost p pay symbols => answerCost? book s p pay symbols
  | .chooseLandPlay p accept => chooseLandPlay? book s p accept
  | .castFromExile p ts pay choices modes => castFromExile? book s p ts pay choices modes
  | .castCardCopy p ts pay choices modes => castCardCopy? book s p ts pay choices modes
  | .changeTargets p ts => chooseTargetChange? book s p ts
  | .chooseCopyTargets p ts => chooseCopyTargets? book s p ts
  | .chooseLifeTotals p totals => chooseLifeTotals? book s p totals
  | .chooseDrawReveal p reveal => chooseDrawReveal? book s p reveal
  | .chooseDrawReplacement p effect => chooseDrawReplacement? book s p effect
  | .chooseTokenReplacement p effect => chooseTokenReplacement? book s p effect
  | .chooseDamageSource p src => chooseDamageSource? book s p src
  | .chooseSticker p id => chooseSticker? book s p id
  | .chooseSubtype p spelling => chooseSubtype? book s p spelling
  | .chooseAttachment p h => chooseAttachment? book s p h
  | .orderEntryAttachments p order => orderEntryAttachments? book s p order
  | .reselectDefenders p answers => chooseAttackDefenders? book s p answers
  | .chooseDivision p ds => chooseDivision? book s p ds
  | .selectObject p r => selectObject? book s p r
  | .chooseEntryAttacker p r => chooseEntryAttacker? book s p r
  | .chooseEntryDefender p t => chooseEntryDefender? book s p t
  | .chooseEntryForm p i => chooseEntryForm? book s p i
  | .chooseCardName p spelling => chooseCardName? book s p spelling
  | .chooseNamePosition p after => chooseNamePosition? book s p after
  | .chooseMana p ms => chooseMana? book s p ms
  | .acceptSearch p yes => acceptSearch? book s p yes
  | .findCards p rs => findCards? book s p rs
  | .chooseScry p choice => chooseScry? book s p choice
  | .findCardGroups p groups => findCardGroups? book s p groups
  | .shuffleOutcome order => shuffleOutcome? book s order
  | .orderLibrary p rs => orderLibrary? book s p rs
  | .orderGraveyard p rs => orderGraveyard? book s p rs
  | .concede p => if s.outcome = none then some { s with outcome := some (.winner p.opponent) } else none
  | .stateBased order keep => stateBasedRound s order keep book
  | .stackTriggers p choices => stackTriggers? s p choices book
  | .act p a payment =>
    if s.window.inBasicPlay = true ∧ Legal book s p a ∧ paymentFits a payment = true then
      applyChoice book s p a payment
    else none

/-- Observe continuous world tenure at every decision boundary as well as
within resolving instructions. Concession changes only the outcome. -/
private def Move.finish (m : Move) (s t : State α) : State α :=
  match m with | .concede _ => t | _ => s.observeTransition t

def play? (book : Rulebook α) (s : State α) (m : Move) : Option (State α) :=
  (performMove? book s m).map (m.finish s)

@[simp] theorem play_concede (book : Rulebook α) (s : State α) (p : Player) :
    play? book s (.concede p) = if s.outcome = none then some {s with outcome := some (.winner p.opponent)} else none := by
  by_cases h : s.outcome = none <;> simp [play?, performMove?, Move.finish, h]

theorem play_iff : play? book s m = some t ↔ Transitions book s m t := by
  constructor
  · intro step
    obtain ⟨u, raw, rfl⟩ := Option.map_eq_some_iff.mp step
    cases m with
    | finishUntap => exact Transitions.finishUntap raw
    | answerManaPayment p pay => exact Transitions.answerManaPayment p pay raw
    | answerCost p pay symbols => exact Transitions.answerCost p pay symbols raw
    | chooseLandPlay p accept => exact Transitions.chooseLandPlay p accept raw
    | castFromExile p ts pay choices modes => exact Transitions.castFromExile p ts pay choices modes raw
    | castCardCopy p ts pay choices modes => exact Transitions.castCardCopy p ts pay choices modes raw
    | changeTargets p ts => exact Transitions.changeTargets p ts raw
    | chooseCopyTargets p ts => exact Transitions.chooseCopyTargets p ts raw
    | chooseLifeTotals p totals => exact Transitions.chooseLifeTotals p totals raw
    | chooseDrawReveal p reveal => exact Transitions.chooseDrawReveal p reveal raw
    | chooseDrawReplacement p effect => exact Transitions.chooseDrawReplacement p effect raw
    | chooseTokenReplacement p effect => exact Transitions.chooseTokenReplacement p effect raw
    | chooseDamageSource p src => exact Transitions.chooseDamageSource p src raw
    | chooseSticker p id => exact Transitions.chooseSticker p id raw
    | chooseSubtype p spelling => exact Transitions.chooseSubtype p spelling raw
    | chooseAttachment p h => exact Transitions.chooseAttachment p h raw
    | orderEntryAttachments p order => exact Transitions.orderEntryAttachments p order raw
    | reselectDefenders p answers => exact Transitions.reselectDefenders p answers raw
    | chooseDivision p ds => exact Transitions.chooseDivision p ds raw
    | selectObject p r => exact Transitions.selectObject p r raw
    | chooseEntryAttacker p r => exact Transitions.chooseEntryAttacker p r raw
    | chooseEntryDefender p target => exact Transitions.chooseEntryDefender p target raw
    | chooseEntryForm p i => exact Transitions.chooseEntryForm p i raw
    | chooseCardName p spelling => exact Transitions.chooseCardName p spelling raw
    | chooseNamePosition p after => exact Transitions.chooseNamePosition p after raw
    | chooseMana p ms => exact Transitions.chooseMana p ms raw
    | acceptSearch p yes => exact Transitions.acceptSearch p yes raw
    | findCards p rs => exact Transitions.findCards p rs raw
    | chooseScry p choice => exact Transitions.chooseScry p choice raw
    | findCardGroups p groups => exact Transitions.findCardGroups p groups raw
    | shuffleOutcome order => exact Transitions.shuffleOutcome order raw
    | orderLibrary p rs => exact Transitions.orderLibrary p rs raw
    | orderGraveyard p rs => exact Transitions.orderGraveyard p rs raw
    | stateBased order keep => exact Transitions.stateBased order keep raw
    | stackTriggers p choices => exact Transitions.stackTriggers p choices raw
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
        exact Transitions.act premises.1 premises.2.1 premises.2.2 raw
      · contradiction
  · intro h
    cases h <;> simp_all [play?, performMove?, Move.finish]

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
