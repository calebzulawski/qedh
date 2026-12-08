import Qedh.Rules.CR402Hand
import Qedh.StateBased
import Qedh.Rules.CR510Damage
import Qedh.Rules.CR121Draw

namespace Qedh

/-- Turn boundary, before the untap step's automatic actions. -/
def enterUntap (s : State α) (p : Player) (number : Nat) : State α :=
  {s with
    active := p, turn := number, step := .untap, window := .turnAction
    cards := s.cards.map fun c => {c with combatEffects := c.combatEffects.filter (!·.expiresOnTurn p)}
    drawsThisTurn := .both 0, creatureDeathsThisTurn := 0, mana := .both [], landsPlayed := .both 0, passed := false, toCombatState := {}}

theorem enterUntap_clears_deaths (s : State α) (p : Player) (turn : Nat) :
    (enterUntap s p turn).creatureDeathsThisTurn = 0 := rfl

/-- CR 500.6, 502.3–4. Beginning-of-turn triggers see the pre-untap
objects. All untap triggers see the same untapped battlefield. Both
groups wait until upkeep. -/
private def untapPermanents [DecidableEq α] (book : Rulebook α) (s : State α) : State α :=
  let p := s.active
  let began := recordEvent book s (.stepBegan p .untap)
  let before := began.board
  let untapped := (before.filter fun o => o.zone == .battlefield && o.values.controller == some p && o.card.tapped).map Object.ref
  let next := untapObjects book began untapped
  let cards := next.mapObjects fun o =>
    if o.zone == .battlefield && o.values.controller == some p then {o.card with controlledSinceTurnBegan := some p}
    else o.card
  {next with cards}

def beginUpkeep [DecidableEq α] (book : Rulebook α) (s : State α) : State α :=
  recordEvent book {s with step := .upkeep, window := .priority s.active} (.stepBegan s.active .upkeep)

def finishUntap? [DecidableEq α] (book : Rulebook α) (s : State α) : Option (State α) := do
  guard (s.outcome.isNone && s.window == .turnAction && s.step == .untap)
  return beginUpkeep book (untapPermanents book s)

/-- Open a game at its first priority checkpoint, including triggers from untap. -/
def beginTurn [DecidableEq α] (s : State α) (p : Player) (number : Nat) (book : Rulebook α := .empty) : State α :=
  beginUpkeep book (untapPermanents book (enterUntap s p number))

/-- CR 514.2–3. Remove marked damage and expire effects simultaneously.
A cleanup needing SBAs opens priority and will be followed by another cleanup. -/
def finishCleanup [DecidableEq α] (s : State α) (book : Rulebook α := .empty) : State α :=
  let cleaned := { s with
    cards := s.cards.map fun c => { c with damage := 0, combatEffects := c.combatEffects.filter (!·.expiresAtCleanup) }
    delayedAbilities := s.delayedAbilities.filter (·.lifetime != .thisTurn)
    damageRules := s.damageRules.filter (·.duration != .untilEndOfTurn)
    effects := s.effects.filter (·.duration != .untilEndOfTurn)
    window := .priority s.active }
  let cleaned := s.observeTransition cleaned
  if (pending cleaned book).isEmpty && cleaned.waiting.isEmpty then enterUntap {cleaned with deathtouchDamage := []} s.active.opponent (s.turn + 1)
  else cleaned

/-- Removing an end-of-turn effect can also break a conditional duration. -/
theorem finishCleanup_effects [DecidableEq α] (s : State α) (book : Rulebook α := .empty) :
    (finishCleanup s book).effects ⊆ s.effects.filter (·.duration != .untilEndOfTurn) := by
  unfold finishCleanup
  dsimp only
  split <;> exact State.expireDurations_subset _

/-- CR 500–514. Called after consecutive passes on an empty stack. Untap,
draw and cleanup actions are included in the transition into their steps. -/
def advanceStep [DecidableEq α] (s : State α) (book : Rulebook α := .empty) : State α := Id.run do
  if s.step == .untap then return beginUpkeep book (untapPermanents book s)
  let strikers := if s.step == .blockers then firstStrikeGroup s else s.firstStrikers
  let step := match s.step with
    | .untap => .upkeep
    | .upkeep => if s.turn == 1 then .precombatMain else .draw
    | .draw => .precombatMain
    | .precombatMain => .beginCombat
    | .beginCombat => .attackers
    | .attackers => if s.hadAttackers then .blockers else .endCombat
    | .blockers => if strikers.isEmpty then .damage else .firstDamage
    | .firstDamage => .damage
    | .damage => .endCombat
    | .endCombat => .postcombatMain
    | .postcombatMain => .endStep
    | .endStep | .cleanup => .cleanup
  let next := { s with step, firstStrikers := strikers,
                       skippedBlockers := s.skippedBlockers || (s.step == .attackers && step == .endCombat), passed := false, mana := .both [], window := .priority s.active }
  let next := if step == .postcombatMain then { next with toCombatState := {} } else next
  let next := recordEvent book next (.stepBegan s.active step)
  match step with
  | .attackers | .blockers | .firstDamage | .damage => return { next with window := .turnAction }
  | .draw =>
    let drew := next.draw s.active book
    return if drew.drawChoice.isSome then {drew with window := .turnAction} else drew
  | .cleanup =>
    if next.board.excessHandCards book s.active (next.baseMaximumHandSize s.active) > 0 then return { next with window := .turnAction }
    return finishCleanup next book
  | _ => return next

end Qedh
