import Qedh.Play
import Qedh.Cards
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.CardNames
open Cards

private def face (name : String) (types := [CardType.creature]) : Face Text := {name,types}
private def card (f : Face Text) (place := Place.battlefield .one) (p := Player.one) : Card Text :=
  {printed := f, owner := p, place}
private def ref (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩

private def namingRules : Rulebook Text :=
  {book with oracleCards := [forest, grizzlyBears, giantGrowth], oracleCardFaces := []}

theorem printed_fields :
    let fields : List PrintedField := [⟨.name,"Alt title",.upperLeft⟩,⟨.name,"Título traducido",.secondaryTitle⟩,
      ⟨.illustration,"first image",.other⟩,⟨.illustration,"second image",.other⟩]
    let id : PrintingId := ⟨"ABC","123a"⟩
    let p : CardPrinting Text := ⟨face "Oracle title",fields,some id,none,{}⟩
    p.textAt .illustration .other = ["first image","second image"] ∧ p.textAt .name .upperLeft = ["Alt title"] ∧
      p.printedTitle? = some "Título traducido" ∧ p.rulesNames = ["Oracle title"] ∧
      p.interchangeableIndicator? = some (.lowerLeft,id) ∧
      (CardPart.typeLine.characteristics = [.supertype,.cardType,.subtype]) ∧
      (CardPart.textBox.characteristics = [.rulesText,.abilities]) ∧ (CardPart.legalText.characteristics = []) := by decide

theorem characteristic_parts :
    let f := {face "Vanguard" [.vanguard] with handModifier := some (-1), lifeModifier := some 3, colorIndicator := [.green]}
    let p : CardPrinting Text := ⟨f,[⟨.illustration,"picture",.other⟩,⟨.collectorNumber,"2",.lowerLeft⟩],none,none,{}⟩
    let base := (card f .command).baseObject 0
    base.cardParts p = [.illustration,.collectorNumber] ∧
      [ObjectKind.token,.cardCopy,.spellCopy].all (fun k =>
        ({base with card.kind := k}.cardParts p) == [.name,.colorIndicator,.typeLine,.handModifier,.lifeModifier]) ∧
      f.baseColors = [.green] := by decide

theorem comparison_groups :
    let a := face "A"
    let b := face "B"
    let ab := {a with additionalNames := ["B"]}
    let bc := {b with additionalNames := ["C"]}
    let ac := {a with additionalNames := ["C"]}
    let blank := face ""
    Face.haveCommonName [a,ab,ac] ∧ !Face.haveCommonName [ab,bc,ac] ∧ ab.sharesName bc ∧
      !blank.sharesName blank ∧ Face.haveDifferentNames [a,b] ∧ !Face.haveDifferentNames [a,blank] ∧
      a.differsFromEach [b,blank] ∧ !a.differsFromEach [b,ab] ∧ !blank.differsFromEach [a] := by decide

private def alternate := {grizzlyBears with name := "Other English printing", interchangeableName := some "Grizzly Bears"}

theorem interchangeable_prints :
    let catalog := {namingRules with oracleCards := [alternate]}
    let original := (card grizzlyBears).baseObject 0
    let later := (card alternate).baseObject 1
    let query := catalog.objectNamed? alternate.name
    query.any (fun q => q.matches [] original && q.matches [] later) ∧
      catalog.resolveName? .any alternate.name = some "Grizzly Bears" ∧
      catalog.resolveName? .any "Grizzly Bears" = some "Grizzly Bears" ∧
      copiesAllowed [alternate,alternate,grizzlyBears,grizzlyBears] ∧
      !copiesAllowed [alternate,alternate,grizzlyBears,grizzlyBears,grizzlyBears] := by decide

/-- The artifact-name choice from the Dispossess example under CR 201.4a.
No format filter or derived in-game type participates in this choice. -/
theorem dispossess_choices :
    let island := Oracle.Builtin.cardIsland
    let artifact := face "Example artifact" [.artifact]
    let book := {namingRules with oracleCards := [island,artifact]}
    let spell := face "Choose spell" [.sorcery]
    let ops : List (Instruction []) := [.chooseCardName .controller (.hasType .artifact) .source,
      .putCounters (.namedBySource (.inZone .battlefield)) (.named "charge") 1]
    let s : State Text := {
      cards := [card island,card artifact,card {spell with abilities := [.text (.spell {instructions := ops})]} (.stack .one)],
      effects := [{layer := .typeLine, timestamp := 1, selector := .ref (ref 0), change := .setTypes [.artifact]}]}
    (do
      let q ← replay book s [.act .one .pass,.act .two .pass]
      guard (Play.decision q == .chooseCardName .one [⟨"Example artifact","Example artifact"⟩])
      guard ((play? book q (.chooseCardName .one "Island")).isNone && (play? book q (.chooseCardName .two artifact.name)).isNone)
      let result ← play? book q (.chooseCardName .one artifact.name)
      return result.cards[0]?.any (·.counters.isEmpty) && result.cards[1]?.any (·.counters == [.named "charge"]) &&
        result.cards[2]?.any (fun c => c.place == .graveyard && c.chosenCardNames.isEmpty)) = some true := by decide

theorem alternative_characteristics :
    let front := face "First" [.land]
    let back := {face "Second" [.sorcery] with cost := some {exact := [.colored .red]}}
    let legal := fun layout =>
      let rulebook := {book with oracleCards := [], oracleCardFaces := [⟨layout,front,back⟩]}
      rulebook.resolveName? (.hasType .land) "First" == some "First" &&
        rulebook.resolveName? (.hasType .land) "Second" == none &&
        rulebook.resolveName? (.both (.hasType .sorcery) (.hasColor .red)) "Second" == some "Second" &&
        rulebook.resolveName? .any "First // Second" == none && rulebook.resolveName? .any "Soldier Token" == none
    [OracleLayout.split,.flip,.doubleFaced,.meld,.adventure,.omen,.preparation].all legal = true := by decide

private def mage : Face Text :=
  {grizzlyBears with name := "Naming permanent", abilities := [
    .text (.staticRules {chooseNameAsEnters := some (.neg (.hasType .land))}),
    .text (.staticRules {prohibitions := [.cast .namedBySource]})]}

private def beforeName : State Text := {
  cards := [card mage (.stack .one), card grizzlyBears .hand],
  mana := ⟨[.colored .green,.colorless],[]⟩}

theorem entry_choice_and_restriction :
    let catalog := {namingRules with oracleCards := [forest,alternate]}
    (do
      let q ← replay catalog beforeName [.act .one .pass,.act .two .pass]
      guard (q.stack.length == 1 && (q.board.inZone .battlefield).isEmpty &&
        (play? catalog q (.act .one .pass)).isNone && (play? catalog q (.chooseCardName .one "Forest")).isNone)
      let next ← play? catalog q (.chooseCardName .one alternate.name)
      let o ← next.board.lookup (ref 0 1)
      guard (o.card.chosenCardNames == ["Grizzly Bears"] && !(isLegal catalog next .one (.cast (ref 1) [])))
      let gone := next.moveToTop o.ref .graveyard
      return gone.cards[0]?.any (·.chosenCardNames.isEmpty) && isLegal catalog gone .one (.cast (ref 1) [])) = some true := by decide

-- A saved choice includes its constraint, legal spellings and the uncommitted entry.
#guard (do
  let q ← replay namingRules beforeName [.act .one .pass,.act .two .pass]
  let restored ← (XMage.roundTripState q).toOption
  let entered ← play? namingRules restored (.chooseCardName .one "Grizzly Bears")
  return q == restored && entered.cards[0]?.any (·.chosenCardNames == ["Grizzly Bears"])) == some true

theorem simultaneous_copy_choices :
    let origin := {card mage with chosenCardNames := ["Forest"]}
    let body := AbilityBody.withTarget creatureSlot fun t => [.createTokenCopy .controller t 2]
    let spell := {face "Copy twice" [.sorcery] with abilities := [.text (.spell body)]}
    let s : State Text := {cards := [origin,card spell (.stack .one [.object (ref 0)])]}
    (do
      let first ← replay namingRules s [.act .one .pass,.act .two .pass]
      let second ← play? namingRules first (.chooseCardName .one "Grizzly Bears")
      guard (first.cards.length == 2 && second.cards.length == 2 && second.stack.length == 1)
      let entered ← play? namingRules second (.chooseCardName .one "Giant Growth")
      return entered.cards[0]?.any (·.chosenCardNames == ["Forest"]) && entered.stack.isEmpty &&
        entered.cards[2]?.any (fun c => c.isToken && c.chosenCardNames == ["Grizzly Bears"]) &&
        entered.cards[3]?.any (fun c => c.isToken && c.chosenCardNames == ["Giant Growth"])) = some true := by decide

theorem land_and_opening_choices :
    let catalog := {namingRules with oracleCards := [forest,alternate]}
    let land := {forest with abilities := [.opening .beginOnBattlefield,.text (.staticRules {chooseNameAsEnters := some .any})]}
    let s : State Text := {cards := [card land .hand]}
    let pregame : Pregame Text := ⟨s,[.one],[],.both []⟩
    let declared := play? catalog s (.act .one (.playLand (ref 0) [alternate.name]))
    let opening := pregame.step? catalog (.useCard .one (ref 0) .beginOnBattlefield [alternate.name])
    let body := AbilityBody.withTarget (.object (.inZone .exile)) fun t => [.playLand .controller t true, .changeLife .controller 2]
    let spell := {face "Play a land" [.sorcery] with abilities := [.text (.spell body)]}
    let stacked : State Text := {cards := [card spell (.stack .one [.object (ref 1)]),card land .exile]}
    declared.any (fun t => t.landsPlayed.one == 1 && t.cards[0]?.any (·.chosenCardNames == ["Grizzly Bears"])) ∧
      (play? catalog s (.act .one (.playLand (ref 0) ["Unknown"]))).isNone ∧
      opening.any (fun g => g.state.landsPlayed.one == 0 && g.state.cards[0]?.any (·.chosenCardNames == ["Grizzly Bears"])) ∧
      (replay catalog stacked [.act .one .pass,.act .two .pass,.chooseLandPlay .one true,.chooseCardName .one "Forest"]).any
        (fun t => t.life.one == 22 && t.landsPlayed.one == 1 && t.cards[1]?.any (·.chosenCardNames == ["Forest"])) := by decide

theorem legend_names :
    let first := {face "A" with supertypes := [.legendary], stats := some ⟨2,2⟩}
    let second := {first with name := "B"}
    let state : State Text := {cards := [card first,card first,card second], effects := [
      {layer := .text, timestamp := 1, selector := .ref (ref 1), change := .addNames ["B"]}]}
    let clear := {state with effects := state.effects ++ [
      {layer := .text, timestamp := 2, selector := .ref (ref 1), change := .setName "C"}]}
    pending state = [.legend .one "A" [ref 0,ref 1],.legend .one "B" [ref 1,ref 2]] ∧
      (play? book state (.stateBased [] [ref 1,ref 1])).any (fun t => (t.board.inZone .battlefield).map Object.ref == [ref 1]) ∧
      (play? book state (.stateBased [] [ref 0,ref 2])).any (fun t => (t.board.inZone .battlefield).map Object.ref == [ref 0,ref 2]) ∧
      (play? book state (.stateBased [] [ref 0,ref 99])).isNone ∧ pending clear = [] := by decide

/-- Even when a creature with the same name is present, full and shortened
self-references in gained text designate the object using the ability. -/
theorem gained_self_reference :
    let grant (form : PrintedSelfName) := Ability.text (α := Text) (.activated {} {instructions := [
      .removeCounters form.operand (.kind (.named "charge"))]})
    let donor := {card grizzlyBears with counters := [.named "charge"]}
    let recipient := {donor with printed.name := "Different name"}
    let s : State Text := {cards := [donor,recipient], effects := [
      {layer := .ability, timestamp := 1, selector := .ref (ref 1), change := .grantAbilities [grant .shortened]}]}
    (replay book s [.act .one (.activate (ref 1) 0 []),.act .one .pass,.act .two .pass]).any (fun t =>
      t.cards[0]?.any (·.counters == [.named "charge"]) && t.cards[1]?.any (·.counters.isEmpty)) ∧
      grant .full = grant .shortened ∧ grant .alternateTitle = grant .full := by decide

theorem copied_source_reference :
    let binding : DamageDealer [] := .specific (ref 1)
    let ability := Ability.text (α := Text) (.activated {} {instructions := [.removeCounters binding (.kind (.named "charge"))]})
    let maker := {card grizzlyBears with counters := [.named "charge"]}
    let token := {card grizzlyBears with kind := .token, printed.abilities := [ability]}
    let s : State Text := {cards := [maker,maker,token]}
    let copied := createTokenCopies book s [.one] (ref 2) 1
    (replay book copied [.act .one (.activate (ref 3) 0 []),.act .one .pass,.act .two .pass]).any (fun t =>
      t.cards[0]?.any (·.counters == [.named "charge"]) && t.cards[1]?.any (·.counters.isEmpty)) := by decide

end Qedh.Tests.CardNames
