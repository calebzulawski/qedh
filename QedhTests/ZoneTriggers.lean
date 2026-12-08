import Qedh.Game
import QedhTests.XMage.Catalog

namespace Qedh.Tests.ZoneTriggers
open Cards

private def base (ability : Keyword) (counters : List CounterKind := []) : State Text :=
  {cards := [{printed := {grizzlyBears with abilities := [.keyword ability]},
              owner := .one, place := .battlefield .two, counters}]}

private def old : Ref := ⟨0,0⟩
private def passes : List Move := [.act .one .pass,.act .two .pass]

private def returnAfterDeath (s : State Text) : Option (State Text) := do
  let died := destroyPermanent book s old
  let waiting ← died.waiting.head?
  replay book died (.stackTriggers waiting.controller [.plain waiting.id []] :: passes)

theorem persist_and_undying_return_to_owner :
    let check := fun (k : Keyword) (counter : CounterKind) => (returnAfterDeath (base k)).any fun done =>
      (done.board.lookup old.next.next).any fun o => o.values.controller == some .one &&
        o.card.counters == [counter] && (destroyPermanent book done o.ref).waiting.isEmpty
    check .persist .minusOne = true ∧ check .undying .plusOne = true := by decide +kernel

/-- The trigger checks the old permanent. Replacement by exile also prevents
the graveyard event, even when the relevant counter is absent. -/
theorem conditions_at_departure :
    (destroyPermanent book (base .persist [.minusOne]) old).waiting = [] ∧
    (destroyPermanent book (base .undying [.plusOne]) old).waiting = [] ∧
    (destroyPermanent book (base .undying [.finality]) old).waiting = [] ∧
    (destroyPermanent book (base .persist [.plusOne]) old).waiting.length = 1 := by decide +kernel

/-- The card changes zones twice in response. It is back in the original
graveyard when the ability resolves, but that card stays there. -/
theorem first_graveyard_visit_only : (do
    let died := destroyPermanent book (base .persist) old
    let stacked ← play? book died (.stackTriggers .two [.plain 0 []])
    let gone := (stacked.moveToTop old.next .exile).moveToTop old.next.next .graveyard
    let done ← replay book gone passes
    return (done.board.inZone (.graveyard .one)).map Object.ref) = some [old.next.next.next] := by decide +kernel

theorem hidden_arrival (old : Ref) (p : Player) (counters : List CounterKind) :
    (GameEvent.leftBattlefield old (.hand p) counters).publicArrival? = none ∧
    (GameEvent.leftBattlefield old (.library p) counters).publicArrival? = none := ⟨rfl,rfl⟩

private def counterWatcher : Card Text := {printed := {name := "Watcher",types := [.artifact],abilities := [
  .text (.staticRules {counterRules := [⟨.objects (.hasType .creature) .everyone, some .plusOne, false, .multiplyPlacement 2⟩]}),
  .text (.triggered (.enters (.hasCounter .plusOne)) {})]},owner := .one,place := .battlefield .one}

theorem counters_present_at_entry : (do
    let s := base .undying
    let done ← returnAfterDeath {s with cards := s.cards ++ [counterWatcher]}
    return ((← done.board.lookup old.next.next).card.counters, done.waiting.map (·.origin.subject?))) =
      some ([.plusOne,.plusOne],[some old.next.next]) := by decide +kernel

/-- A printed entry replacement and the returning ability place counters of
the same kind together. Their controller observes one placement of two. -/
theorem one_entry_placement : (do
    let s := (base .undying).edit old fun c => {c with printed := {c.printed with abilities :=
      c.printed.abilities ++ [.text (.staticRules {entersWith := [⟨.plusOne,1,.controller⟩]}),
        .text (.triggered (.counters .thisObject (some .plusOne) .placed) {})]}}
    let done ← returnAfterDeath s
    return done.waiting.filterMap fun a => match a.origin with
      | .trigger _ (.countersChanged receipt) _ => some receipt | _ => none) =
      some [⟨.object old.next.next,.plusOne,0,2,some .one⟩] := by decide +kernel

/-- Simultaneous state-based counter cancellation and lethal damage both
inspect the original board, including the counter that would be cancelled. -/
theorem simultaneous_cancellation :
    let s := base .persist [.plusOne,.minusOne]
    let dying := s.edit old fun c => {c with damage := 2}
    (stateBasedRound dying [] (book := book)).any (fun done =>
      done.waiting.isEmpty && (done.board.lookup old.next).any (·.zone == .graveyard .one)) = true := by decide +kernel

/-- An as-entry choice suspends the return while the card is still in the
graveyard. Its chosen form and its entry counter both reach the final board. -/
theorem counters_survive_entry_choice : (do
    let s := (base .undying).edit old fun c => {c with printed := {c.printed with abilities :=
      c.printed.abilities ++ [.chooseEntryForm {stats := ⟨3,3⟩} {stats := ⟨1,1⟩,keywords := [.flying]}]}}
    let waiting ← returnAfterDeath s
    guard ((waiting.board.lookup old.next).any (·.zone == .graveyard .one))
    let done ← play? book waiting (.chooseEntryForm .one 1)
    let o ← done.board.lookup old.next.next
    return (o.card.counters,o.powerToughness,o.values.face.keywords.contains .flying)) =
      some ([.plusOne],some ⟨2,2⟩,true) := by decide +kernel

/-- Wurmcoil Engine creates two different tokens in one event. The first
entrant is seen alongside the lifelink token when the observer checks it. -/
theorem distinct_tokens_enter_together : (do
    let engine ← XMage.catalog.find? (·.name == "Wurmcoil Engine")
    let trigger := Trigger.enters (.both (.hasKeyword .deathtouch)
      (.existsOnBoard (.both (.inZone .battlefield) (.hasKeyword .lifelink))))
    let s : State Text := {cards := [{printed := engine,owner := .one,place := .battlefield .one},
      {printed := {name := "Observer",types := [.artifact],abilities := [.text (.triggered trigger {})]},
       owner := .one,place := .battlefield .one}]}
    let done ← returnAfterDeath s
    return (done.waiting.map (·.origin.subject?), (done.board.inZone .battlefield).filterMap fun o =>
      if o.card.isToken then some o.values.face.keywords else none)) =
      some ([some ⟨2,0⟩],[[.deathtouch],[.lifelink]]) := by decide +kernel

end Qedh.Tests.ZoneTriggers
