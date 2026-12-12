import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ManaAbilities
open Cards

private def islandCard : Card Text := {printed := {forest with name := "Island", subtypes := [.island]}, owner := .one, place := .battlefield .one}
private def field (face : Face Text) (p : Player) : Card Text :=
  {printed := face, owner := p, place := .battlefield p}
private def r (n : Nat) : Ref := ⟨n,0⟩

/-- CR 605.4a, 601.2g–h. One Island can pay UU while casting. Both the
legality judgment and the payment witness see the additional blue unit. -/
theorem fund_cast_from_one_land : (do
    let flare ← XMage.catalog.find? (·.name == "Mana Flare")
    let wizard ← XMage.catalog.find? (·.name == "Vedalken Mastermind")
    let s : State Text := {cards := [islandCard,field flare .two,{printed := wizard, owner := .one, place := .hand}]}
    let cast ← Play.prepareCast? book s .one (r 2)
    let .act _ _ pay := cast | none
    let done ← play? book s cast
    return pay.taps == [(r 0, .colored .blue)] && pay.spent == [.colored .blue,.colored .blue] &&
      done.stack.length == 1 && done.waiting.isEmpty && done.mana.one.isEmpty &&
      (done.board.lookup (r 0)).any (·.card.tapped)) = some true := by decide

/-- CR 605.5a. The nonmana trigger waits for priority. An observer of the
immediate mana trigger sees its resolution without a targetable stack identity. -/
theorem only_mana_resolves_immediately : (do
    let flare ← XMage.catalog.find? (·.name == "Mana Flare")
    let barbs ← XMage.catalog.find? (·.name == "Manabarbs")
    let see := Trigger.resolves .triggered
    let observer := {grizzlyBears with abilities := [.text (.triggered see {})]}
    let s : State Text := {cards := [islandCard,field flare .two,field barbs .two,field observer .one]}
    let t ← play? book s (.act .one (.tapForMana (r 0) (.colored .blue)))
    return t.mana.one == [.colored .blue,.colored .blue] && t.mana.two.isEmpty && t.stack.isEmpty &&
      t.waiting.length == 2 && t.life.one == 20 &&
      t.waiting.any (fun a => match a.origin with
        | .trigger _ (.resolved e) _ => e.subject.stackId?.isNone && e.subject.source == r 1 && e.controller == .two
        | _ => false)) = some true := by decide

/-- CR 605.2. The same untargeted instruction produces zero with an empty
battlefield and one with one creature. Its ability classification uses the
possible output, independent of which position it resolves in. -/
theorem zero_current_output : (do
    let green := Mana.colored .green
    let op : Instruction [] := .addManaAmount .controller green (.countControlled .controller (.hasType .creature))
    let body : AbilityBody := {instructions := [op]}
    let ability := AbilityText.activated {tapSource := true} body
    let st : State Text := {cards := [islandCard]}
    let occupied := {st with cards := [islandCard,field grizzlyBears .one]}
    let source ← st.board.lookup (r 0)
    let activation : AbilityInstance Text := {
      id := 1, source := source.ref, index := 0, key := none, controller := .one,
      origin := .activation {tapSource := true}, program := .fixed body}
    let origin := StackObject.ability ⟨activation, [], 0, []⟩
    let output := fun s => (op.apply book s origin ⟨[],rfl⟩ none).mana.one
    let possible := !(output occupied).isEmpty
    return output st == [] && output occupied == [green] &&
      ability.isManaAbility {requiresTarget := !body.targetSlots.isEmpty, couldAddMana := possible}) =
    some true := by decide

/-- CR 605.5b. A mana-producing spell can be responded to. Its controller
gets no mana until both players pass and it resolves. -/
theorem mana_spell_uses_stack : (do
    let black := Mana.colored .black
    let spell : Face Text := {
      name := "Dark Ritual", types := [.instant], cost := some {exact := [black]}, abilities := [.text (.spell {instructions := [.addMana .controller [black,black,black]]})]}
    let s : State Text := {cards := [{printed := spell, owner := .one, place := .hand}], mana := ⟨[black],[]⟩}
    let cast ← Play.prepareCast? book s .one (r 0)
    let waiting ← play? book s cast
    let done ← replay book waiting [.act .one .pass,.act .two .pass]
    return waiting.stack.length == 1 && waiting.mana.one.isEmpty && done.stack.isEmpty &&
      done.mana.one == [black,black,black]) = some true := by decide

end Qedh.Tests.ManaAbilities
