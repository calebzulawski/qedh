import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Printing
open Cards

private def face (name : String) : Face Text := {name, types := [.artifact]}
private def card (f : Face Text) (place := Place.battlefield .one) : Card Text := {printed := f, owner := .one, place}
private def r (i : Nat) (g := 0) : Ref := ⟨i,g⟩

theorem printed_symbols :
    let ink := fun (rarity : PrintRarity) (c : SymbolConvention) => (SetPrinting.mk "SET" rarity c).symbol?.map Prod.snd
    let p : CardPrinting Text := {oracle := forest, fields := [], expansion := some ⟨"TSP",.special,.modern⟩}
    [.common,.basicLand,.uncommon,.rare,.mythicRare,.special].map (fun k => ink k .modern) =
      [some .black,some .black,some .silver,some .gold,some .redOrange,some .purple] ∧
    ink .basicLand (.modern true) = some .white ∧ ink .rare .beforeExodus = some .black ∧
    ink .rare .coreBeforeSixth = none ∧ ink .rare (.coreBeforeSixth true) = some .black ∧
    p.expansionSymbol? = some ("TSP",.purple) ∧ p.parts = [.expansionSymbol] ∧
    p.symbolLocation? = some .belowRightOfIllustration := by decide

set_option maxRecDepth 2000 in
theorem pinned_vocabularies :
    [OriginalExpansion.arabianNights,.antiquities,.homelands].map (·.names.length) = [77,85,115] ∧
    PrintingVocabulary.abilityWords.length = 66 ∧
    PrintingVocabulary.homelands.contains "Reveka, Wizard Savant" ∧
    PrintingVocabulary.antiquities.contains "Urza's Mine" ∧
    PrintingVocabulary.arabianNights.contains "Dandân" := by decide

set_option maxHeartbeats 800000 in
theorem original_names_in_play :
    let change : Effect Text := {
      layer := .text, timestamp := 1, selector := .ref (r 1),
      change := .setName "Aladdin", duration := .untilEndOfTurn}
    let s : State Text := {cards := [
      card {face "New title" with interchangeableName := some "Abu Ja’far"},
      card Oracle.Builtin.cardMountain,card {face "Second name" with additionalNames := ["Urza’s Mine"]},
      card Oracle.Builtin.cardRevekaWizardSavant], effects := [change]}
    let named := fun set => (s.board.filter ((ObjectFilter.originallyPrintedIn set).matches s.board)).map Object.ref
    named .arabianNights = [r 0,r 1] ∧ named .antiquities = [r 2] ∧ named .homelands = [r 3] := by decide

theorem reprint_registration :
    let format : ConstructedCardPool := {allowedSets := [⟨"M10",["Forest"]⟩], additional := ["Grizzly Bears"]}
    let reprint : CardPrinting Text := {oracle := forest, fields := [], expansion := some ⟨"OLD",.basicLand,.beforeExodus⟩}
    let deck : RegisteredDeck Text := ⟨List.replicate 60 (reprint.card .one .hand).printed,[grizzlyBears]⟩
    deck.Valid ((MatchFormat.constructedIn format).forPlayer .one) ∧
      ¬ deck.Valid (.constructedIn {format with banned := ["Forest"]}) ∧
      ¬ (RegisteredDeck.mk deck.main [crypticSpires]).Valid (.constructedIn format) := by decide

theorem text_box :
    let printed : CardPrinting Text := {oracle := forest, fields := [⟨.textBox,"localized",.lowerHalf⟩]}
    let a : Ability Text := .tapForMana (.colored .red)
    let parts : List (TextBoxPart Text) := [.annotation (.flavorWord "An author's phrase"),.rules a,
      .annotation (.reminder "This can produce {R}."),.annotation (.flavorText "A red sunrise."),.annotation (.backgroundIcon "guild")]
    let f := (face "Artifact").withTextBox parts
    printed.printedTextBoxes = ["localized"] ∧ f.abilities = [a] ∧ f.printedColorIdentity = [] ∧
    TextAnnotation.abilityWord? "landfall" = some (.abilityWord "landfall") ∧
    TextAnnotation.abilityWord? "council’s dilemma" = some (.abilityWord "council's dilemma") ∧
    TextAnnotation.abilityWord? "trample" = none ∧
    (TextAnnotation.reminder "Add mana").text? = some "(Add mana)" ∧
    (TextAnnotation.reminder "" true).position = .separateLine ∧ (TextAnnotation.flavorText "").position = .belowRules ∧
    (TextAnnotation.abilityWord "").italic ∧ !(TextAnnotation.backgroundIcon "").italic := by decide

theorem chaos_icon :
    let f : Face Text := {name := "Plane",types := [.plane]}
    let body : AbilityBody := {instructions := [.changeLife .controller 1]}
    let iconOnly := f.withTextBox [.annotation .chaosIcon]
    let withAbility := f.withTextBox (TextBoxPart.chaosAbility body)
    let s : State Text := {cards := [card iconOnly .command,card withAbility .command,card withAbility .command]}
    let t := recordEvent book s (.chaosEnsued [r 0,r 1] .two)
    t.waiting.map (fun a => (a.source,a.controller)) = [(r 1,Player.two)] ∧
    TextAnnotation.chaosIcon.position = .beforeAbility ∧ iconOnly.abilities = [] := by decide

private def marked (a b : Color) := (crypticSpires.circleColors? [a,b]).getD crypticSpires

theorem circle_two :
    let spires := marked .red .blue
    spires.circledColors = [.blue,.red] ∧ spires.printedColorIdentity = [.blue,.red] ∧
    spires.baseColors = [] ∧ spires.tapMana = [.colored .blue,.colored .red] ∧
    (crypticSpires.circleColors? [.green,.green]).isNone ∧ (crypticSpires.circleColors? [.red]).isNone ∧
    (crypticSpires.circleColors? [.red,.green,.blue]).isNone ∧ (forest.circleColors? [.red,.green]).isNone ∧
    spires.circleColors? [.red,.blue] = some spires ∧ (spires.circleColors? [.red,.green]).isNone := by decide

theorem per_copy_registration :
    let a := marked .green .white
    let b := marked .blue .red
    let lands := List.replicate 38 forest
    let pool := crypticSpires :: crypticSpires :: lands
    let deck : RegisteredDeck Text := ⟨a :: b :: lands,[]⟩
    deck.Valid (.limited pool) ∧
      ¬ (RegisteredDeck.mk (a :: crypticSpires :: lands) []).Valid (.limited pool) ∧
      ¬ (RegisteredDeck.mk (a :: a :: lands) []).Valid (.limited (a :: b :: lands)) ∧
      ¬ poolSupplies [a,a,crypticSpires] [a,b,b] ∧
      CanSideboard (.limited (forest :: pool)) ⟨a :: forest :: lands,[crypticSpires]⟩ ⟨deck.main,[forest]⟩ := by decide

theorem copiable_choices :
    let f := marked .green .white
    let copied := (Modification.copyFace f).apply {face := forest, controller := some .one}
    let granted := (Modification.grantAbilities [.tapForCircledColors]).apply {face := forest, controller := some .one}
    let replaced := (Modification.setAbilities [.tapForCircledColors]).apply copied
    copied.face.tapMana = [.colored .white,.colored .green] ∧
      copied.face.printedRulesMana = [.single (.unit (.colored .white)),.single (.unit (.colored .green))] ∧
      granted.face.tapMana = forest.tapMana ∧ replaced.face.tapMana = [] := by decide

theorem marked_land_play : (do
    let f := marked .green .white
    let s : State Text := {cards := [card f .hand]}
    let entered ← play? book s (.act .one (.playLand (r 0)))
    let ref := r 0 1
    guard ((entered.board.lookup ref).any (·.card.tapped))
    guard ((play? book entered (.act .one (.tapForMana ref (.colored .white)))).isNone)
    let ready := untapObjects book entered [ref]
    guard ((play? book ready (.act .one (.tapForMana ref (.colored .red)))).isNone)
    let paid ← play? book ready (.act .one (.tapForMana ref (.colored .white)))
    return paid.mana.one == [.colored .white] && (paid.board.lookup ref).any (·.card.tapped)) = some true := by decide

#guard ((Lean.fromJson? (α := Face Text) (Lean.toJson (marked .blue .red))).toOption == some (marked .blue .red))

private def footer : PrintingFooter where
  collector := some {number := "280",total := some "269"}
  rarity := some ⟨'R',by decide⟩
  promotion := some "Release"
  codes := some {setCode := "SET",language := "EN"}
  credit := some (.abbreviation,"Illustrator")
  legal := some (.bottomRight,"™","©")

theorem collector_and_rarity :
    let print : CardPrinting Text := {oracle := forest, fields := [], footer}
    (print.printedFields.take 2).map (fun f => (f.part,f.text)) =
      [(.collectorNumber,"280/269"),(.rarityMark,"R")] ∧
    ({number := "012a"} : CollectorInscription).text = "012a" ∧
    (PrintingFooter.mk none none none none none none).inscriptions = [] := by decide

theorem printing_identifiers :
    let id : PrintingId := ⟨"OLD","007a"⟩
    let print : CardPrinting Text := {oracle := forest, fields := [], footer, interchangeableWith := some id}
    print.interchangeableIndicator? = some (.lowerLeft,id) ∧
    print.textAt .printingVersion .lowerLeft = ["OLD 007a"] ∧
    print.textAt .promotion .belowTextBox = ["Release"] ∧
    print.textAt .setAndLanguage .belowTextBox = ["SET • EN"] ∧
    (PrintingCodes.mk "SET" "FR" true (by decide) (by decide)).text = "SET ★ FR" := by decide

theorem credit_and_rights :
    let print : CardPrinting Text := {oracle := forest, fields := [], footer}
    print.textAt .illustrationCredit .belowTextBox = ["Illus. Illustrator"] ∧
    (FooterInscription.artist .paintbrush "Illustrator").field.text = "🖌 Illustrator" ∧
    print.textAt .legalText .bottomRight = ["™ ©"] ∧
    (FooterInscription.legal .bottom "™" "©").field.location = .bottom := by decide

end Qedh.Tests.Printing
