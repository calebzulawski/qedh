import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.Destruction
open Cards

private def creature : Ref := ⟨0,0⟩
private def aura : Ref := ⟨1,0⟩
private def first : ResolutionSubject := .activated 8 aura 0 0
private def second : ResolutionSubject := .activated 9 aura 0 0
private def bear : Card Text := {printed := grizzlyBears, owner := .one, place := .battlefield .one}

/-- Either lethal SBA can be replaced, and a simultaneous pair consumes a
single shield. The two activations of the same source remain distinct. -/
theorem simultaneous_destruction : (do
    let watchesTap := {grizzlyBears with abilities := [.text (.triggered .taps {})]}
    let s : State Text := {
      cards := [{bear with printed := watchesTap, damage := 3, regeneration := [(.protect,first),(.protect,second)]}]
      deathtouchDamage := [creature], attackers := [creature]}
    let offers := pending s book
    guard (offers == [.regenerate creature .one [first,second]])
    guard ((stateBasedRound s [] (book := book)).isNone)
    let t ← play? book s (.stateBased [] [] [(creature,second)])
    let c ← t.cards[0]?
    let [entry] := t.waiting | none
    return c.generation == 0 && c.tapped && c.damage == 0 && c.regeneration == [(.protect,first)] &&
      t.deathtouchDamage.isEmpty && !t.attackingCreatures.contains creature && (pending t book).isEmpty &&
      entry.origin.subject? == some creature && entry.origin == .trigger .taps (.tapped creature)) =
      some true := by decide +kernel

/-- CR 614.8. A nonlethal hit from a deathtouch source has already dealt
damage when regeneration replaces the resulting destruction. -/
theorem damage_trigger_survives_regeneration : (do
    let observer : Ability Text := .text (.triggered (.damage {recipient := .permanent .thisObject} .byRecipient) {})
    let target := {bear with printed := {grizzlyBears with abilities := [observer]}, regeneration := [(.protect,first)]}
    let dealer := {bear with printed := {grizzlyBears with abilities := [.keyword .deathtouch]}}
    let s : State Text := {cards := [target,dealer]}
    let hit := dealDamage book s [⟨aura,s.board.lookup aura,.object creature,1,false⟩]
    guard (hit.waiting.length == 1 && hit.deathtouchDamage == [creature])
    let saved ← stateBasedRound hit [] (book := book)
    return saved.waiting == hit.waiting && (saved.cards[0]?).any
      (fun c => c.place == .battlefield .one && c.damage == 0 && c.tapped && c.regeneration.isEmpty)) =
      some true := by decide +kernel

/-- CR 701.8a. Destruction with no applicable replacement uses the normal
zone change and its departure triggers for every live destructible object. -/
theorem unreplaced_destruction [DecidableEq α] (rules : Rulebook α) (s : State α) (r : Ref) (o : Object α)
    (found : s.board.lookup r = some o) (allowed : o.canBeDestroyed = true)
    (noReplacement : o.card.destructionChoices = []) :
    destroyPermanent? rules s r = some (recordDeparture rules s.board (s.moveToTop r .graveyard) r) := by
  simp [destroyPermanent?, found, allowed, noReplacement]
  rfl

/-- CR 701.8, 704.5f. Neither sacrifice nor zero toughness is destruction.
An indestructible permanent keeps unused shields when destruction is attempted. -/
theorem only_destruction :
    let guarded := {bear with regeneration := [(.protect,first)]}
    let zero : State Text := {cards := [{guarded with printed := {grizzlyBears with stats := some ⟨2,0⟩}}]}
    let ind : State Text := {cards := [{guarded with printed := {grizzlyBears with abilities := [.keyword .indestructible]}}]}
    let live : State Text := {cards := [guarded]}
    (stateBasedRound zero [] (book := book)).bind (fun s => s.cards[0]?.map (·.place)) = some .graveyard ∧
      ((sacrificePermanents book live .one [creature]).cards[0]?).map (·.place) = some .graveyard ∧
      destroyPermanent book ind creature = ind := by decide +kernel

theorem indestructible_and_lethal_damage :
    let abilities : List (Ability Text) := [.keyword .indestructible, .keyword .indestructible]
    let durable := {bear with printed.abilities := abilities, damage := 2}
    let s : State Text := {cards := [durable]}
    destroyPermanent book s creature = s ∧ pending s = [] := by decide

/-- CR 616.1. When an effect would destroy a permanent with two distinct
kinds of protection, the controller chooses at resolution. -/
theorem destruction_choice : (do
    let spell : Card Text := {printed := {name := "Destroy", types := [.instant]}, owner := .two, place := .stack .two []}
    let watchesTap := {grizzlyBears with abilities := [.text (.triggered .taps {})]}
    let s : State Text := {
      cards := [{bear with printed := watchesTap, regeneration := [(.protect,first)], counters := [.shield], damage := 1},spell]
      window := .resolving}
    let origin := StackObject.spell (← s.board.lookup aura)
    let offered := destroyDuringResolution book s origin creature
    guard (Play.decision offered book ==
      .chooseDestructionReplacement .one creature [.shieldCounter,.regenerate first])
    guard ((play? book offered (.chooseDestructionReplacement .two .shieldCounter)).isNone)
    guard ((play? book offered (.chooseDestructionReplacement .one (.regenerate second))).isNone)
    let counter ← play? book offered (.chooseDestructionReplacement .one .shieldCounter)
    let regen ← play? book offered (.chooseDestructionReplacement .one (.regenerate first))
    let a ← counter.cards[0]?
    let b ← regen.cards[0]?
    return (counter.cards[1]?).any (·.place == .graveyard) && regen.resolutionPrompt.isNone &&
      counter.waiting.isEmpty && regen.waiting.map AbilityInstance.origin == [.trigger .taps (.tapped creature)] &&
      a.counters.isEmpty && !a.tapped && a.damage == 1 && a.regeneration == [(.protect,first)] &&
      b.counters == [.shield] && b.tapped && b.damage == 0 && b.regeneration.isEmpty) = some true := by decide +kernel

/-- An event-local prohibition allows a shield counter. A prohibition for
the turn allows a regeneration ability to resolve and create a protection,
but that protection cannot replace destruction. Cleanup expires both. -/
theorem prohibition_and_cleanup :
    let s : State Text := {cards := [{bear with counters := [.shield], regeneration := [(.protect,first)]}]}
    let forbidden := s.addRegeneration creature .prohibit second
    let more := forbidden.addRegeneration creature .protect second
    ((destroyPermanent? book s creature none false).bind (fun t => t.cards[0]?)).any
      (fun c => c.counters.isEmpty && c.regeneration == [(.protect,first)] && !c.tapped) = true ∧
      (more.cards[0]?).any (fun c => c.regenerationChoices.isEmpty && c.regeneration.length == 3) = true ∧
      ((finishCleanup more book).cards[0]?).any (fun c => c.regeneration.isEmpty && c.counters == [.shield]) = true := by decide +kernel

end Qedh.Tests.Destruction
