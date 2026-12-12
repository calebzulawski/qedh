import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ReflexiveTriggers
open Cards

private def r (slot : Nat) (generation : Nat := 0) : Ref := ⟨slot, generation⟩
private def card (face : Face Text) (place : Place) : Card Text :=
  {printed := face, owner := .one, place}
private def passes := [Move.act .one .pass, .act .two .pass]

private def sacrificeCost : ResolutionCost [] :=
  .zonePayments [.choose .sacrifice (.hasType .creature)]

private def sacrificeAction : Instruction [] :=
  .ifPaysCost .controller .optional sacrificeCost .nothing .nothing

private def sacrificeEvent : Trigger := .sacrifices .controller (.matching (.hasType .creature))

private def watchSacrifice (whenOccurs : Bool) : Instruction [] :=
  .reflexive sacrificeAction sacrificeEvent whenOccurs [.anyDamageTarget]
    (.dealDamage ⟨.source, .target ⟨0,rfl⟩, .powerOf .eventSubject⟩)

private def enterAndResolve (body : Instruction []) : Option (State Text) := do
  let source : Face Text := {
    name := "Source", types := [.enchantment],
    abilities := [.text (.triggered .selfEnters {instructions := [body]})]}
  let initial : State Text := {cards := [
    card source (.battlefield .one), card grizzlyBears (.battlefield .one), card grizzlyBears (.battlefield .one)]}
  let entered := recordEvent book initial (.enteredBattlefield (r 0))
  replay book entered (.stackTriggers .one [.plain 0] :: passes)

#guard (do
    let asked ← enterAndResolve (watchSacrifice true)
    let saved ← (XMage.roundTripState asked).toOption
    return saved == asked) == some true

/-- CR 603.12, printed sacrifice example. Choose the sacrifice during
resolution. The resulting ability has its own target and can act after its
source leaves. Damage reads the sacrificed creature's last known power. -/
theorem sacrifice_then_choose_target : (do
    let asked ← enterAndResolve (watchSacrifice true)
    guard (asked.waiting.isEmpty && asked.stack.map StackObject.id == [.ability 0])
    guard ((play? book asked (.answerCost .one (some {}) (zonePayments := [(0, r 0)]))).isNone)
    let paid ← play? book asked (.answerCost .one (some {}) (zonePayments := [(0, r 1)]))
    let [trigger] := paid.waiting | none
    guard (paid.stack.isEmpty && paid.delayedAbilities.isEmpty && paid.reflexiveScopes.isEmpty &&
      paid.life.two == 20 && trigger.origin.subject? == some (r 1) &&
      trigger.delayed == some ⟨.ability 0, []⟩ && trigger.controller == .one)
    guard ((play? book paid (.stackTriggers .one [.plain trigger.id])).isNone)
    let stacked ← play? book paid (.stackTriggers .one [.plain trigger.id [.player .two]])
    let final ← replay book (exileTogether book stacked [r 0]) passes
    return final.life.two == 18 && (final.board.lookup (r 1 1)).any (·.zone == .graveyard .one)) =
      some true := by decide +kernel

/-- A sacrifice before or after the watched choice is independent of that
choice. Rejecting the cost generates only the omission occurrence. -/
theorem omission_and_action_boundaries : (do
    let gained : Instruction [] := .adjustLife .controller .gain (.constant 1)
    let watch := fun whenOccurs => Instruction.reflexive sacrificeAction sacrificeEvent whenOccurs [] gained
    let outside : Instruction [] := .sacrifice (.one (.specific (r 1)))
    let noMatch ← enterAndResolve (.sequence outside (.sequence (watch true) (.sacrifice (.one (.specific (r 2))))))
    let declined ← play? book noMatch (.answerCost .one none)
    guard (declined.waiting.isEmpty && declined.reflexiveScopes.isEmpty &&
      (declined.board.lookup (r 2 1)).any (·.zone == .graveyard .one))
    let askOmission ← enterAndResolve (.sequence outside (watch false))
    let omitted ← play? book askOmission (.answerCost .one none)
    let [trigger] := omitted.waiting | none
    let completed ← play? book askOmission (.answerCost .one (some {}) (zonePayments := [(0, r 2)]))
    let final ← replay book omitted (.stackTriggers .one [.plain trigger.id] :: passes)
    return trigger.origin == .trigger (.reflexiveOmission sacrificeEvent) .reflexiveActionOmitted &&
      completed.waiting.isEmpty && final.life.one == 21) = some true := by decide +kernel

/-- CR 603.12a and 603.2d. Each matching event creates its own occurrence.
An increase to battlefield abilities does not multiply these occurrences. -/
theorem repeated_occurrences : (do
    let gain : Instruction [] := .adjustLife .controller .gain (.constant 1)
    let body : AbilityBody := {instructions := [
      .reflexive (.sequence gain gain) (.gainsLife .controller) true []
        (.givePlayerCounters .controller .ticket 1)]}
    let spell : Face Text := {name := "Life spell", types := [.sorcery], abilities := [.text (.spell body)]}
    let increase : Face Text := {
      name := "Observer", types := [.artifact],
      abilities := [.text (.staticRules {additionalTriggers := [{}]})]}
    let s : State Text := {cards := [card spell (.stack .one), card increase (.battlefield .one)]}
    let queued ← replay book s passes
    let [a,b] := queued.waiting | none
    let final ← replay book queued (.stackTriggers .one [.plain a.id, .plain b.id] :: passes ++ passes)
    return a.id != b.id && a.delayed == b.delayed && final.life.one == 22 &&
      final.playerCounters.one == [.ticket, .ticket]) = some true := by decide +kernel

/-- CR 603.12a. Paying the elected cost twice queues one trigger. Choosing
zero repetitions and declining the offered payment leave no payment trigger. -/
theorem repeated_payment_triggers_once : (do
    let once := ResolutionCost.resources {life := 1}
    let instruction : Instruction [] := .chooseNumber .controller (.constant 0) (some (.constant 2))
      (.whenPaysCost .controller .optional (.repeated once (.bound .boundNumber)) true []
        (.givePlayerCounters .controller .ticket 1))
    let choose ← enterAndResolve instruction
    let twice ← play? book choose (.chooseNumber .one 2)
    let zero ← play? book choose (.chooseNumber .one 0)
    let accepted ← play? book twice (.answerCost .one (some {}))
    let nonePaid ← play? book zero (.answerCost .one (some {}))
    let declined ← play? book twice (.answerCost .one none)
    let [a] := accepted.waiting | none
    let done ← replay book accepted (.stackTriggers .one [.plain a.id] :: passes)
    return a.origin == .trigger (.reflexivePayment true) (.resolvingCost (some .one) true) &&
      accepted.life.one == 18 && done.playerCounters.one == [.ticket] &&
      declined.waiting.isEmpty && nonePaid.waiting.isEmpty &&
      declined.life.one == 20 && nonePaid.life.one == 20) = some true := by decide +kernel

end Qedh.Tests.ReflexiveTriggers
