import QedhTests.XMage

namespace Qedh.Tests.Amass
open Cards

set_option maxRecDepth 6500

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def orc := Subtype.classified .creature "Orc"
private def zombie := Subtype.classified .creature "Zombie"
private def army := Subtype.classified .creature "Army"

private def card (face : Face Text) (owner : Player) (place : Place) : Card Text :=
  {printed := face, owner, place}

private def spell (action : Instruction []) : Card Text :=
  card {name := "Amass spell", types := [.instant], abilities := [.text (.spell {instructions := [action]})]}
    .one (.stack .one)

private def enchantment (abilities : List (Ability Text)) : Card Text :=
  card {name := "Observer", types := [.enchantment], abilities} .one (.battlefield .one)

private def watcher := enchantment [.text (.triggered (.amasses .everyone) {})]

private def amasses (s : State Text) : List AmassEvent := s.waiting.filterMap fun a =>
  match a.origin with | .trigger _ (.amassed fact) _ => some fact | _ => none

private def passes : List Move := [.act .one .pass, .act .two .pass]

private def resolve (s : State Text) : Option (State Text) := replay book s passes

/-- CR 701.47a. Entry triggers read the token at 0/0 before counters are placed. -/
theorem army_enters_before_counters : (do
    let entry := enchantment [.text (.triggered (.enters (.statAtMost .power .current 0)) {})]
    let done ← resolve {cards := [spell (.amass .controller orc (.constant 2)),entry,watcher]}
    let token ← done.board.lookup (r 3)
    return token.card.isToken && token.values.face.name == "Orc Army Token" &&
      token.values.face.colors == [.black] && token.values.face.subtypes == [orc,army] &&
      token.card.printed.stats == some ⟨0,0⟩ && token.powerToughness == some ⟨2,2⟩ &&
      amasses done == [⟨⟨.one,orc,2⟩,some (r 3)⟩] &&
      done.waiting.any (fun a => match a.origin with
        | .trigger _ (.enteredBattlefield object) _ => object == r 3
        | _ => false)) = some true := by decide +kernel

private def armyBear : Face Text := {grizzlyBears with subtypes := [.classified .creature "Bear",army]}

private def protectedStart : State Text :=
  let action : Instruction [] := .withAmassed .controller zombie (.constant 3)
    (.putCounters (.one (.result .boundObject)) .shield 1)
  let protectedArmy := {armyBear with abilities := [.text (.staticRules {
    counterRules := [⟨.thisObject,some .plusOne,false,.forbidPlacement⟩]})]}
  {cards := [spell action,card armyBear .one (.battlefield .one),
    card protectedArmy .two (.battlefield .one),card armyBear .one (.battlefield .two),watcher]}

/-- CR 701.47a,c. Choose among current Armies by controller, bind the
selected object when counters are prevented, and retain its other subtypes. -/
theorem chosen_army_with_prevented_counters : (do
    let start := protectedStart
    let offer ← resolve start
    guard (offer.resolutionOffer? book == some ⟨some .one,.selectObject [r 1,r 2]⟩ &&
      offer.cards == start.cards && (amasses offer).isEmpty &&
      (play? book offer (.selectObject .one (r 3))).isNone &&
      (play? book offer (.selectObject .two (r 2))).isNone)
    let done ← play? book offer (.selectObject .one (r 2))
    let chosen ← done.board.lookup (r 2)
    let untouched ← done.board.lookup (r 1)
    let returned := (done.moveToTop (r 2) .exile).moveToTop (r 2).next (.battlefield .two)
    return amasses done == [⟨⟨.one,zombie,3⟩,some (r 2)⟩] &&
      chosen.card.counters == [.shield] &&
      chosen.values.face.subtypes == [.classified .creature "Bear",army,zombie] &&
      untouched.card.counters.isEmpty && !untouched.values.face.subtypes.contains zombie &&
      (returned.board.lookup (r 2).next.next).any (fun o => !o.values.face.subtypes.contains zombie)) =
    some true := by decide +kernel

private def tokenRule (change : TokenCreationChange) : Card Text :=
  enchantment [.text (.staticRules {tokenReplacements := [{change}]})]

private def doubledStart : State Text :=
  let action : Instruction [] := .withAmassed (.specified .two) orc (.constant 2)
    (.putCounters (.one (.result .boundObject)) .shield 1)
  let double := enchantment [.text (.staticRules {tokenReplacements := [{affects := .everyone,change := .copies 2}]})]
  {cards := [spell action,double,double,watcher]}

theorem creation_replacements_then_choice : (do
    let opened ← resolve doubledStart
    let pick : ReplacementRuleId := ⟨r 1,0,0⟩
    guard (opened.resolutionOffer? book == some ⟨some .two,.chooseTokenReplacement [pick,⟨r 2,0,0⟩]⟩ &&
      (opened.board.armies .two).isEmpty)
    let tokens ← play? book opened (.chooseTokenReplacement .two pick)
    guard (tokens.resolutionOffer? book == some ⟨some .two,.selectObject [r 4,r 5,r 6,r 7]⟩ &&
      (tokens.board.lookup (r 7)).any (·.powerToughness == some ⟨0,0⟩) && (amasses tokens).isEmpty)
    let done ← play? book tokens (.selectObject .two (r 5))
    return amasses done == [⟨⟨.two,orc,2⟩,some (r 5)⟩] &&
      (done.board.lookup (r 5)).any (·.card.counters == [.shield,.plusOne,.plusOne]) &&
      (done.board.lookup (r 7)).any (·.card.counters.isEmpty)) = some true := by decide +kernel

#guard (do
  let pending ← resolve doubledStart
  let restored ← (XMage.roundTripState pending).toOption
  let tokens ← play? book restored (.chooseTokenReplacement .two ⟨r 1,0,0⟩)
  let restoredTokens ← (XMage.roundTripState tokens).toOption
  let done ← play? book restoredTokens (.selectObject .two (r 5))
  return restored == pending && restoredTokens == tokens &&
    (done.board.lookup (r 5)).any (·.card.counters.contains .shield)) == some true

theorem amass_with_no_army_after_replacement : (do
    let replacement := tokenRule (.substitute [{subtypes := [.classified .creature "Soldier"],stats := some ⟨1,1⟩}])
    let action : Instruction [] := .withAmassed .controller orc (.constant 3)
      (.sequence (.putCounters (.one (.result .boundObject)) .shield 1) (.changeLife .controller 1))
    let done ← resolve {cards := [spell action,replacement,watcher]}
    return (done.board.armies .one).isEmpty && amasses done == [⟨⟨.one,orc,3⟩,none⟩] && done.life.one == 21 &&
      (done.board.lookup (r 3)).any (fun o => o.values.face.name == "Soldier Token" && o.card.counters.isEmpty)) =
    some true := by decide +kernel

theorem zero_amasses : (do
    let done ← resolve {cards := [spell (.amass .controller orc (.constant 0)),watcher]}
    let reused ← resolve {cards := [spell (.amass .controller orc (.constant 0)),watcher,
      card armyBear .one (.battlefield .one)]}
    return amasses done == [⟨⟨.one,orc,0⟩,some (r 2)⟩] &&
      (done.board.lookup (r 2)).any (·.powerToughness == some ⟨0,0⟩) &&
      (reused.board.lookup (r 2)).any (fun o => o.values.face.subtypes.contains orc && o.card.counters.isEmpty)) =
    some true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem changeling_is_an_army : (do
    let changeling := {grizzlyBears with abilities := [.keyword .changeling]}
    let action := spell (.amass .controller orc (.constant 1))
    let done ← resolve {cards := [action,watcher,card changeling .one (.battlefield .one)]}
    return done.cards.length == 3 && amasses done == [⟨⟨.one,orc,1⟩,some (r 2)⟩] &&
      (done.board.lookup (r 2)).any (fun o => o.values.face.subtypes.contains orc && o.card.counters == [.plusOne])) =
    some true := by decide +kernel

/-- CR 701.47c and 603.12. The reflexive ability names the selected Army
and reads its last known power if it departs before the follow-up resolves. -/
theorem reflexive_reads_amassed_army : (do
    let action : Instruction [] := .reflexive (.amass .controller orc (.constant 2)) (.amasses .controller) true
      [.controlledObject .opponents (.both (.inZone .battlefield) (.hasType .creature))]
      (.dealDamage ⟨.source,.target ⟨0,rfl⟩,.powerOf .eventSubject⟩)
    let done ← resolve {cards := [spell action,card grizzlyBears .two (.battlefield .two)]}
    let [trigger] := done.waiting | none
    guard (trigger.delayed.isSome && trigger.origin.subject? == some (r 2))
    let ready ← play? book done (.stackTriggers .one [.plain trigger.id [.object (r 1)]])
    let damaged ← replay book (exileTogether book ready [r 2]) (.stateBased [] :: passes)
    return (damaged.board.lookup (r 1)).any (·.card.damage == 2)) = some true := by decide +kernel

theorem bound_army_reads_after_departure : (do
    let action : Instruction [] := .withAmassed .controller orc (.constant 2)
      (.sequence (.destroyObject (.result .boundObject))
        (.adjustLife .controller .gain (.powerOf (.result .boundObject))))
    let done ← resolve {cards := [spell action,watcher]}
    return done.life.one == 22 && amasses done == [⟨⟨.one,orc,2⟩,some (r 2)⟩] &&
      (done.board.lookup (r 2).next).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem other_creature_excludes_source : (do
    let initial : State Text := {cards := [card XMage.azog .one (.battlefield .one),
      card grizzlyBears .two (.battlefield .two)]}
    let waiting := recordEvent book initial (.enteredBattlefield (r 0))
    guard ((play? book waiting (.stackTriggers .one [.plain 0 [.object (r 0)]])).isNone)
    let chosen ← play? book waiting (.stackTriggers .one [.plain 0 [.object (r 1)]])
    let done ← resolve chosen
    return (done.board.lookup (r 1).next).any (·.zone == .graveyard .two) &&
      done.board.armies .two == [r 2]) = some true := by decide +kernel

end Qedh.Tests.Amass
