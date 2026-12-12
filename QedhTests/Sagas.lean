import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Sagas
open Cards

set_option maxRecDepth 6000

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def saga (abilities : List (Ability Text)) : Face Text :=
  {name := "Saga", types := [.enchantment], subtypes := [.classified .enchantment "Saga"], abilities}
private def card (printed : Face Text) (place : Place) (owner := Player.one)
    (counters : List CounterKind := []) : Card Text := {printed,place,owner,counters}
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def lore (s : State Text) (ref : Ref) : Option Nat :=
  (s.countersAt? (.object ref)).map (·.count .lore)
private def chapters (s : State Text) : List (Ref × Nat) :=
  s.waiting.filterMap fun a => match a.origin with
    | .trigger (.chapter n) (.loreAdvanced _) _ => some (a.source,n)
    | _ => none
private def changeLore (s : State Text) (ref : Ref) (delta : Int) : State Text :=
  changeCounterBatch book s.board s [⟨.object ref,.lore,delta,some .one,true⟩]

/-- CR 107.15a–b and 715.2b–c. Independent chapter abilities see one
placement's complete change. Taking lore off can let a chapter fire again. -/
theorem crosses_chapters_once : (do
    let face := saga (Ability.chapters [1,2,2,3] {})
    let start : State Text := {cards := [card face (.battlefield .one)]}
    let advanced := changeCounterBatch book start.board start
      [⟨.object (r 0),.lore,1,some .one,true⟩,⟨.object (r 0),.lore,2,some .two,true⟩]
    let lower := changeLore {advanced with waiting := []} (r 0) (-2)
    let again := changeLore lower (r 0) 1
    let fired := chapters advanced
    return lore advanced (r 0) == some 3 && fired.length == 4 &&
      fired.count (r 0,1) == 1 && fired.count (r 0,2) == 2 && fired.count (r 0,3) == 1 &&
      chapters lower == [] && chapters again == [(r 0,2),(r 0,2)]) = some true := by decide +kernel

/-- CR 505.4, 703.4f and 715.3c. The precombat action sees one board and
places lore only on the active player's Sagas that currently have chapters. -/
theorem main_phase_advances_sagas : (
    let face := saga (Ability.chapters [1,2,3] {})
    let start : State Text := {turn := 3, step := .draw, cards :=
      [card face (.battlefield .one), card face (.battlefield .one),
       card face (.battlefield .two) .two, card (saga []) (.battlefield .one) .one [.lore]]}
    let precombat := advanceFromStep start book
    let postcombat := advanceFromStep {precombat with step := .endCombat, waiting := []} book
    precombat.step == .precombatMain && postcombat.step == .postcombatMain &&
      [r 0,r 1,r 2,r 3].map (lore precombat) == [some 1,some 1,some 0,some 1] &&
      [r 0,r 1,r 2,r 3].map (lore postcombat) == [some 1,some 1,some 0,some 1] &&
      (chapters precombat).length == 2 && (chapters precombat).contains (r 0,1) &&
      (chapters precombat).contains (r 1,1) && chapters postcombat == [] &&
      (postcombat.stateBasedBatch? book).isNone) = true := by decide +kernel

/-- CR 715.2d–e and 715.3a. A Saga's ordinary entry puts lore on its
new incarnation. Its final chapter reflects its current abilities. -/
theorem ordinary_entry_and_final_number : (do
    let final := AbilityText.modalTriggered (.chapter 5) {first := {body := {}},second := {body := {}}}
    let face := saga (Ability.chapters [1,2] {} ++ [.text final])
    let missing := saga []
    let start : State Text := {turn := 4, cards := [card face .hand, card missing .hand]}
    let entered ← enterBattlefield? book start (r 0) .one
    let entered ← enterBattlefield? book entered (r 1) .one
    let ordinary ← entered.board.lookup (r 0 1)
    let chapterless ← entered.board.lookup (r 1 1)
    return ordinary.finalChapter book == 5 && ordinary.finalChapterAbilities book == [final] &&
      chapterless.finalChapter book == 0 && chapterless.finalChapterAbilities book == [] &&
      ordinary.card.enteredBattlefieldOn == some 4 && lore entered (r 0 1) == some 1 &&
      lore entered (r 1 1) == some 1 && chapters entered == [(r 0 1,1)] &&
      (entered.stateBasedBatch? book).isNone) = some true := by decide +kernel

/-- CR 704.5s and 715.4. The earlier chapter still protects the Saga
after the final chapter was countered. A copy does not protect it. -/
theorem sacrifice_waits_for_original_chapters : (do
    let face := saga (Ability.chapters [1,2] {})
    let observer : Face Text := {grizzlyBears with abilities :=
      [.text (.triggered (.sacrifices .controller) {})]}
    let start : State Text := {cards := [card face (.battlefield .one), card observer (.battlefield .one)]}
    let queued := changeLore start (r 0) 2
    guard (queued.priorityCheckpoint? book == some (.stackTriggers .one))
    let first ← queued.waiting.find? (fun a => match a.origin with | .trigger (.chapter 1) .. => true | _ => false)
    let last ← queued.waiting.find? (fun a => match a.origin with | .trigger (.chapter 2) .. => true | _ => false)
    let stacked ← play? book queued (.stackTriggers .one [.plain first.id,.plain last.id])
    let copied := stacked.putAbilityCopy last .one []
    let earlyGone := counterStackObject book copied (.ability last.id)
    guard ((earlyGone.stateBasedBatch? book).isNone)
    let ready := counterStackObject book earlyGone (.ability first.id)
    guard (ready.stateBasedBatch? book == some [.die (r 0) .sagaComplete])
    let sacrificed ← play? book ready (.stateBased [])
    return (sacrificed.board.lookup (r 0 1)).any (·.zone == .graveyard .one) &&
      sacrificed.stackAbilities.any (·.ability.copied) &&
      sacrificed.waiting.any (fun a => match a.origin with
        | .trigger (.sacrifices ..) (.sacrificed .one old (.graveyard .one) _) _ => old == r 0
        | _ => false)) = some true := by decide +kernel

/-- CR 702.155a–c. The typed answer is taken before entry. A replacement
can change which chapter fires, and only an exact crossing fires this turn. -/
theorem read_ahead_uses_actual_entry_total : (do
    let double := Ability.text (.staticRules {counterRules := [⟨.thisObject,some .lore,false,.multiplyPlacement 2⟩]})
    let face := saga ([.keyword .readAhead,.keyword .readAhead,double] ++ Ability.chapters [1,2,3,4,5,6] {})
    let start : State Text := {turn := 4, cards := [card face (.stack .one)]}
    let choosing ← replay book start passes
    guard ((choosing.board.lookup (r 0)).any (·.zone == .stack) &&
      (play? book choosing (.chooseNumber .two 1)).isNone &&
      (play? book choosing (.chooseNumber .one 0)).isNone &&
      (play? book choosing (.chooseNumber .one 7)).isNone)
    let entered ← play? book choosing (.chooseNumber .one 2)
    let sameTurn := changeLore {entered with waiting := []} (r 0 1) 1
    let nextTurn := changeLore {entered with waiting := [], turn := 5} (r 0 1) 1
    return lore entered (r 0 1) == some 4 && chapters entered == [(r 0 1,4)] &&
      lore sameTurn (r 0 1) == some 6 && chapters sameTurn == [(r 0 1,6)] &&
      (chapters nextTurn).length == 2 && (chapters nextTurn).contains (r 0 1,5) &&
      (chapters nextTurn).contains (r 0 1,6)) = some true := by decide +kernel

/-- CR 702.155b and 715.3b. Each simultaneous entrant makes its own
choice. Neither token gets a battlefield generation before both answers. -/
theorem read_ahead_token_choices_share_entry : (do
    let face := saga ([.keyword .readAhead] ++ Ability.chapters [1,2,3] {})
    let spell : Face Text := {name := "Copy saga", types := [.sorcery], abilities :=
      [.text (.spell {instructions := [.createNamedTokens .controller (.oracleCard "Saga") 2]})]}
    let rules := {book with oracleCards := face :: book.oracleCards}
    let start : State Text := {cards := [card spell (.stack .one)]}
    let first ← replay rules start passes
    let second ← play? rules first (.chooseNumber .one 2)
    guard ((first.board.inZone .battlefield).isEmpty && (second.board.inZone .battlefield).isEmpty)
    let entered ← play? rules second (.chooseNumber .one 1)
    return lore entered (r 1) == some 2 && lore entered (r 2) == some 1 &&
      (chapters entered).length == 2 && (chapters entered).contains (r 1,2) &&
      (chapters entered).contains (r 2,1)) = some true := by decide +kernel

/-- A resolving sacrifice of another creature distinguishes objects
with identical characteristics by their generation-specific identity. -/
theorem sacrifice_another_creature : (do
    let cost := [.chooseOther .sacrifice (.hasType .creature)]
    let start : State Text := {cards := [card grizzlyBears (.battlefield .one)]}
    let both := {start with cards := start.cards ++ start.cards}
    guard (!canPayResolvingZoneCosts book start .one (r 0) cost &&
      canPayResolvingZoneCosts book both .one (r 0) cost &&
      (payResolvingZoneCosts? book both .one (r 0) cost [(0,r 0)]).isNone)
    let paid ← payResolvingZoneCosts? book both .one (r 0) cost [(0,r 1)]
    return (paid.board.lookup (r 0)).any (·.zone == .battlefield) &&
      (paid.board.lookup (r 1 1)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

end Qedh.Tests.Sagas
