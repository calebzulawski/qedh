import Qedh.Rules.CR605Classification
import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 605.4a. Recover the tapping player and the mana type from the event that
created this occurrence, including if the source subsequently changes zones. -/
def AbilityOrigin.manaTap? : AbilityOrigin α → Option (Player × Mana)
  | .trigger _ (.tappedForMana p _ unit) _ => some (p, unit)
  | _ => none

def StackObject.manaTap? : StackObject α → Option (Player × Mana)
  | .ability entry => entry.ability.origin.manaTap?
  | .spell _ => none

/-- Deterministic parts of a mana trigger paying the player who tapped the
permanent. The ordinary ability body remains available for inspection. -/
inductive TapManaOutput
  | fixed (units : List Mana)
  | producedType
  deriving DecidableEq, Repr

def TapManaOutput.units (produced : Mana) : TapManaOutput → List Mana
  | .fixed xs => xs
  | .producedType => [produced]

private def Instruction.tapManaOutputs? (ownTap : Bool) : Instruction slots → Option (List TapManaOutput)
  | .nothing => some []
  | .addTappedManaType => some [.producedType]
  | .addMana (.one .triggeringPlayer) units => some (if units.isEmpty then [] else [.fixed units])
  | .addMana .controller units | .addMana (.one .controller) units => do
    guard ownTap
    return if units.isEmpty then [] else [.fixed units]
  | .sequence first second => do return (← first.tapManaOutputs? ownTap) ++ (← second.tapManaOutputs? ownTap)
  | _ => none

private def Trigger.tapAudience? : Trigger → Option RelativePlayers
  | .tappedForMana audience _ | .tappedForManaOf audience _ _ => some audience
  | .otherObject t | .duringStep _ t => t.tapAudience?
  | _ => none

/-- CR 605.1b, 605.2 and 605.5a. Classify the declared trigger independently
of the current board. A targeted ability, another trigger cause, or an
instruction with no mana output cannot use this immediate procedure. -/
def AbilityBody.immediateTapOutputs? (body : AbilityBody) (trigger : Trigger) : Option (List TapManaOutput) := do
  let audience ← trigger.tapAudience?
  let outputs := (← body.instructions.mapM (Instruction.tapManaOutputs? (audience == .controller))).flatten
  guard (AbilityCategory.triggered.isManaAbility false {
    requiresTarget := !body.targetSlots.isEmpty, couldAddMana := !outputs.isEmpty, cause := .resolvesActivatedManaAbility})
  return outputs

theorem AbilityBody.targeted_not_immediate (body : AbilityBody) (trigger : Trigger)
    (targeted : body.targetSlots ≠ []) : body.immediateTapOutputs? trigger = none := by
  unfold immediateTapOutputs?
  cases trigger.tapAudience? with
  | none => rfl
  | some audience =>
    cases body.instructions.mapM (Instruction.tapManaOutputs? (audience == .controller)) <;>
      simp [AbilityCategory.isManaAbility, targeted, guard, failure]


private def AbilityInstance.immediateTap? (a : AbilityInstance α) : Option (List Mana) := do
  let .trigger condition (.tappedForMana _ _ m) none := a.origin | none
  let .fixed body := a.program | none
  let outputs ← body.immediateTapOutputs? condition
  return (outputs.map (TapManaOutput.units m)).reverse.flatten

/-- The payment witness records the mana actually added, including triggered
abilities that resolve before the player may spend it. -/
structure TapManaResult (α : Type) where
  units : List Mana
  state : State α
  deriving DecidableEq, Repr

/-- CR 106.12a, 605.3b, 605.4a. First pay the tap cost, then observe the
mana production. Ordinary triggers wait for priority. Resolve each immediate
mana trigger after the activating ability. -/
def resolveManaTap [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (r : Ref) (m : Mana) : TapManaResult α := Id.run do
  let tapped := recordTaps book s (s.edit r fun c => {c with tapped := true}) [r]
  let paid := {tapped.recordActivation r with mana := s.mana.set p (m :: s.mana p)}
  let board := tapped.board
  let observed := recordEventOn book board paid (.tappedForMana p r m)
  let fresh := observed.waiting.drop tapped.waiting.length
  let bonuses := fresh.filterMap fun a => a.immediateTap?.map (a, ·)
  let remaining := if bonuses.isEmpty then observed else
    {observed with waiting := tapped.waiting ++ fresh.filter (·.immediateTap?.isNone)}
  let resolved := recordEventOn book board remaining (.resolved ⟨.tapForMana r m,p,[]⟩)
  let (earned, next) := bonuses.foldl (init := ([m], resolved)) fun (earned, st) (a, units) =>
    let all := units ++ earned
    let paid := {st with mana := s.mana.set p (all ++ s.mana p)}
    (all, recordEventOn book paid.board paid (.resolved ⟨.triggeredMana a.id a.source a.index, a.controller, []⟩))
  return ⟨earned, {next with mana := s.mana.set p (earned ++ s.mana p)}⟩

private def AbilityText.hasTapManaTrigger : AbilityText → Bool
  | .scoped _ t => t.hasTapManaTrigger
  | .triggered trigger body none => (body.immediateTapOutputs? trigger).isSome
  | _ => false

private def Ability.canSupplyTapMana [DecidableEq α] (book : Rulebook α) : Ability α → Bool
  | .bearerGrants _ granted => granted.canSupplyTapMana book
  | entry => (entry.text? book).any AbilityText.hasTapManaTrigger

/-- Detect candidate programs before searching payment orders. Include the
underlying faces and effect components so a change of characteristics cannot
hide a candidate from the planner. Actual triggers still require active text. -/
def State.hasTapManaTrigger [DecidableEq α] (s : State α) (book : Rulebook α) : Bool :=
  let has := Ability.canSupplyTapMana book
  s.cards.any (fun c => c.printed.abilities.any has || c.splitRight.any (fun f => f.abilities.any has) ||
    c.backFaceUp.any (fun f => f.abilities.any has) ||
    c.stickers.any (fun sticker => match sticker.printed.text with
      | .ability first rest => has first || rest.any has
      | _ => false)) ||
  s.effects.any (·.supplies has) ||
  s.delayedAbilities.any (fun d => d.interveningIf.isNone && (d.body.immediateTapOutputs? d.condition).isSome)

end Qedh
