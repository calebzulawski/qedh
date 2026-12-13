import Qedh.Play
import Qedh.Cards
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Stickers
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def id (index : Nat) (sheet := 0) (p := Player.one) : StickerId := ⟨p,sheet,index⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, owner, place}
private def word (s : String) : Sticker Text := ⟨.name s,0⟩
private def sheet : StickerSheet Text := ⟨19,[
  word "Dark",word "Dark",⟨.ability (.keyword .flying) [.keyword .vigilance],2⟩,
  ⟨.powerToughness ⟨4,1⟩,1⟩,⟨.art "balloon",0⟩,word "Delusionary"]⟩
private def bearer (name : String) := {grizzlyBears with name}
private def game (cards : List (Card Text)) : State Text := {cards, stickerSheets := .both [sheet]}
private def task (slot : Nat) (fromObject : Option Ref := none) : StickerTask :=
  {player := .one, destination := r slot, fromObject}
private def nameAt (s : State Text) (ref : Ref) := (s.board.lookup ref).map (·.values.face.rulesName)
private def marks (s : State Text) (i : Nat) := ((s.cards[i]?).map (·.stickers.map PlacedSticker.id)).getD []

theorem registered_materials :
    let catalog := (List.range 12).map fun n => ({sheet with number := n})
    let reveal := fun (materials selection : List Nat) => (StickerSetup.mk materials selection).reveal? .constructed catalog
    let result := reveal (List.range 12) (List.range 12).reverse
    result.map StickerReveal.revealed = some (List.range 12) ∧
      (result.map fun x => x.chosen.map StickerSheet.number) = some [11,10,9] ∧
      (reveal (List.range 9) (List.range 9)).isNone ∧
      (reveal (2 :: List.range 10) (List.range 11)).isNone ∧
      (reveal (List.range 12) [4,1,2]).isNone ∧ (reveal [] []).isSome := by decide

theorem opened_product :
    let choose := fun indices => (StickerSetup.mk [19,19,19,19] indices).reveal? (.limited []) [sheet]
    (choose [3,0]).map StickerReveal.revealed = some [19,19] ∧ (choose []).isSome ∧
      (choose [1,1]).isNone ∧ (choose [0,1,2,3]).isNone ∧ (choose [4]).isNone ∧
      ((StickerSetup.mk [18] [0]).reveal? (.limited []) [sheet]).isNone := by decide

set_option maxRecDepth 12000 in
theorem opening_with_sheets :
    let decks : PerPlayer (RegisteredDeck Text) := .both ⟨List.replicate 40 forest,[]⟩
    let start := prepareRegisteredGame .one (.limited (.both decks.one.cards)) decks
      (.both [⟨List.range 40,[]⟩]) (stickers := ⟨⟨[19,19],[1]⟩,{}⟩) (book := {book with stickerSheets := [sheet]})
    start.any (fun g => g.revealedSheets == ⟨[19],[]⟩ && g.state.stickerSheets == ⟨[sheet],[]⟩ &&
      g.state.cards.length == 80) = true := by decide

theorem discrete_access :
    let s := {game [card grizzlyBears (.battlefield .one)] with stickerSheets := ⟨[sheet,sheet],[]⟩}
    let first := (task 0).place? book s (id 0) (some 1)
    first.any (fun t => t.sticker? (id 0) == t.sticker? (id 1) &&
      !(task 0).eligible book t (id 0) && (task 0).eligible book t (id 1) &&
      (task 0).eligible book t (id 0 1) && !(task 0).eligible book t (id 0 2) &&
      !(task 0).eligible book t (id 0 0 .two)) = true := by decide

theorem words_and_vowels :
    nameWords "Wolf in ________ Clothing" = ["Wolf","in","Clothing"] ∧
      nameWords "  Sol'Kanar  the Well-Loved  " = ["Sol'Kanar","the","Well-Loved"] ∧
      insertNameSticker "" "Very Dark" 0 = "Very Dark" ∧
      (StickerText.name (α := Text) "yYae!").letterCount ['Y','y','A'] = 3 ∧
      (StickerText.name (α := Text) "Delusionary").uniqueVowels = 6 := by decide

/-- The three placements and announcement in the rulebook's Bear Cub example, CR 123.6b. -/
theorem bear_cub :
    let s := game [card Oracle.Builtin.cardBearCub (.battlefield .two)]
    let place := fun n => ((task 0).place? book s (id 0) (some n)).bind (nameAt · (r 0))
    [place 0,place 1,place 2,place 3] = [some "Dark Bear Cub",some "Bear Dark Cub",some "Bear Cub Dark",none] := by decide

private def effect (layer : Layer) (timestamp : Nat) (change : Modification Text) : Effect Text :=
  {layer,timestamp,change,selector := .ref (r 0)}

/-- CR 123.6c's It That Betrays and Witness Protection examples. -/
theorem copy_and_rename :
    let s := {game [card Oracle.Builtin.cardItThatBetrays (.battlefield .one)] with
      stickerSheets := .both [⟨1,[word "Eldrazi"]⟩]}
    (do
      let placed ← (task 0).place? book s (id 0) (some 3)
      guard (nameAt placed (r 0) == some "It That Betrays Eldrazi")
      let copied := {placed with effects := [effect .copy 2 (.copyFace Oracle.Builtin.cardSeekerOfTheWay)]}
      guard (nameAt copied (r 0) == some "Seeker of the Eldrazi Way" &&
        ((copied.copiableFace? (r 0)).map Face.rulesName) == some "Seeker of the Way")
      let later := {copied with effects := copied.effects ++ [effect .text 3 (.setName "Legitimate Businessperson")]}
      return nameAt later (r 0)) = some (some "Legitimate Businessperson") := by decide

/-- CR 123.6c's Fae of Wishes example uses a copied face for the shorter
stack name. The zone change and remembered word position use the live model. -/
theorem zone_change_and_position :
    let s := {game [card Oracle.Builtin.cardFaeOfWishes .exile] with stickerSheets := .both [⟨7,[word "Mana"]⟩]}
    (do
      let placed ← (task 0).place? book s (id 0) (some 2)
      let stacked := placed.moveToTop (r 0) (.stack .one)
      let spell := {stacked with effects := [{
        layer := .copy, timestamp := 4, selector := .ref (r 0 1),
        change := .copyFace Oracle.Builtin.cardGranted}]}
      guard (nameAt spell (r 0 1) == some "Granted Mana")
      let exiled := spell.moveToTop (r 0 1) .exile
      guard (nameAt exiled (r 0 2) == some "Fae of Mana Wishes" && marks exiled 0 == [id 0])
      let hand := exiled.moveToTop (r 0 2) .hand
      return marks hand 0 == [] && hand.stickerHolder? (id 0) == none && nameAt hand (r 0 3) == some "Fae of Wishes") = some true := by decide

theorem ticket_and_transfer :
    let s := game [card grizzlyBears (.battlefield .two),card grizzlyBears (.battlefield .one),card grizzlyBears (.battlefield .one) .two]
    (do
      guard (((task 0).place? book s (id 2) none).isNone)
      let funded := {s with playerCounters := ⟨[.ticket,.ticket,.poison],[]⟩}
      guard (((task 2).place? book funded (id 2) none).isNone)
      let marked ← (task 0).place? book funded (id 2) none
      guard (marked.playerCounters.one == [.poison] && ((marked.board.lookup (r 0)).map (·.values.face.keywords)) == some [.flying,.vigilance])
      guard (((task 0 (some (r 0))).place? book marked (id 2) none).isNone)
      guard (((task 1 (some (r 0 1))).place? book marked (id 2) none).isNone)
      let moved ← (task 1 (some (r 0))).place? book marked (id 2) none
      return moved.playerCounters.one == [.poison] && marks moved 0 == [] && marks moved 1 == [id 2]) = some true := by decide

theorem printed_and_derived :
    let s := {game [card grizzlyBears (.battlefield .one)] with playerCounters := ⟨[.ticket,.ticket,.ticket],[]⟩}
    (do
      let marked ← (task 0).place? book s (id 2) none
      let sized ← (task 0).place? book marked (id 3) none
      let silenced := {sized with effects := [effect .ability 20 (.setAbilities []),effect .ptSet 21 (.setStats ⟨8,8⟩)]}
      let o ← silenced.board.lookup (r 0)
      return o.values.face.abilities == [] && o.creatureStats == some ⟨8,8⟩ &&
        (o.card.stickers.map (·.printed.text.abilities)) == [[.keyword .flying,.keyword .vigilance],[]] &&
        (o.card.stickers.map (·.printed.text.stats?)) == [none,some ⟨4,1⟩]) = some true := by decide

theorem copies_omit_stickers :
    let s := {game [card Oracle.Builtin.cardBearCub (.battlefield .one)] with playerCounters := ⟨List.replicate 3 .ticket,[]⟩}
    (do
      let one ← (task 0).place? book s (id 0) (some 2)
      let two ← (task 0).place? book one (id 2) none
      let three ← (task 0).place? book two (id 3) none
      let allFour ← (task 0).place? book three (id 4) none
      let copied := createTokenCopies book allFour [.two] (r 0) 1
      let original ← copied.board.lookup (r 0)
      let token ← copied.board.lookup (r 1)
      return original.card.stickers.length == 4 && token.card.isToken && token.card.stickers.isEmpty &&
        token.values.face == Oracle.Builtin.cardBearCub && copied.stickerHolder? (id 0) == some (r 0)) = some true := by decide

theorem latest_pt :
    let cards := [card grizzlyBears (.battlefield .one)]
    let s : State Text := {cards, stickerSheets := .both [⟨11,[⟨.powerToughness ⟨1,8⟩,0⟩,⟨.powerToughness ⟨7,2⟩,0⟩]⟩]}
    (do
      let a ← (task 0).place? book s (id 0) none
      let b ← (task 0).place? book a (id 1) none
      let boosted := changeCounterBatch book b.board b [⟨.object (r 0),.plusOne,1,some .one,true⟩]
      return ((boosted.board.lookup (r 0)).bind Object.creatureStats) == some ⟨8,3⟩ &&
        ((boosted.cards[0]?).map (·.stickers.map (·.printed.text.stats?))) == some [some ⟨1,8⟩,some ⟨7,2⟩]) = some true := by decide

theorem vehicle_and_art :
    let vehicle : Face Text := {name := "Vehicle", types := [.artifact], subtypes := [.named "Vehicle"], stats := some ⟨1,2⟩}
    let s := {game [card vehicle (.battlefield .one)] with playerCounters := ⟨[.ticket],[]⟩}
    (do
      let pretty ← (task 0).place? book s (id 4) none
      let obj ← pretty.board.lookup (r 0)
      guard (obj.values.face == vehicle && (ObjectFilter.stickered (some .art)).matches pretty.board obj)
      let marked ← (task 0).place? book pretty (id 3) none
      guard (((marked.board.lookup (r 0)).bind (·.values.face.stats)) == some ⟨1,2⟩)
      let creature := {marked with effects := [effect .typeLine 4 (.setTypes [.artifact,.creature])]}
      guard (((creature.board.lookup (r 0)).bind Object.creatureStats) == some ⟨4,1⟩)
      let grave := marked.moveToTop (r 0) .graveyard
      return ((grave.board.lookup (r 0 1)).bind (·.values.face.stats)) == some ⟨4,1⟩) = some true := by decide

private def namedSpell : Face Text :=
  {name := "Sticker spell",types := [.instant],abilities := [.text (.spell (AbilityBody.withTarget creatureSlot fun t =>
    [.putSticker .controller (.object t) (some .name) true (.addManaAmount .controller (.colored .red) (.stickerValue .chosen .uniqueVowels))]))]}

theorem checked_choices :
    let observer := card {grizzlyBears with abilities := [.text (.triggered (.putsSticker .everyone .any) {})]} (.battlefield .one)
    let s := game [card Oracle.Builtin.cardBearCub (.battlefield .two),card namedSpell (.stack .one [.object (r 0)]),observer]
    (do
      let selecting ← replay book s [.act .one .pass,.act .two .pass]
      guard ((play? book selecting (.chooseSticker .two (some (id 5)))).isNone &&
        (play? book selecting (.chooseSticker .one (some (id 4)))).isNone)
      let skipped ← play? book selecting (.chooseSticker .one none)
      guard (skipped.mana.one.isEmpty && skipped.resolutionPrompt.isNone && marks skipped 0 == [])
      let naming ← play? book selecting (.chooseSticker .one (some (id 5)))
      guard (Play.decision naming == .chooseNamePosition .two (r 0) 2 &&
        (play? book naming (.chooseNamePosition .one 0)).isNone &&
        (play? book naming (.chooseNamePosition .two 3)).isNone)
      let named ← play? book naming (.chooseNamePosition .two 1)
      let event := GameEvent.stickerPlaced (id 5) (r 0) .name (some (.two,"Bear Delusionary Cub"))
      return named.mana.one == List.replicate 6 (.colored .red) && named.stack.isEmpty &&
        named.waiting.any (fun a => a.origin == .trigger (.putsSticker .everyone .any) event)) = some true := by decide

-- Exercise the JSON boundary at a controller decision. The continuation still
-- refers to the selected physical sticker after restoring the whole position.
#guard (do
  let s := game [card grizzlyBears (.battlefield .two),card namedSpell (.stack .one [.object (r 0)])]
  let qa ← replay book s [.act .one .pass,.act .two .pass,.chooseSticker .one (some (id 5))]
  let qb ← (XMage.roundTripState qa).toOption
  let done ← play? book qb (.chooseNamePosition .two 0)
  return qa == qb && done.mana.one.length == 6) == some true

theorem component_stickers :
    let mark := fun i t => (⟨id i,word "Dark",t,i⟩ : PlacedSticker Text)
    let first := {card grizzlyBears .exile with stickers := [mark 0 3,mark 1 1]}
    let second := {card grizzlyBears .exile with stickers := [mark 2 2]}
    let merged := stickersOnMerge first second 5
    let meld := stickersOnMeld [first,second] 5
    let permanent := {first with place := .battlefield .two, stickers := meld}
    let split := stickersOnSplit? permanent .one .exile [r 0 1,r 1 1] (r 1 1) 10
    (merged.map PlacedSticker.id) = [id 0,id 1,id 2] ∧ (meld.map PlacedSticker.id) = [id 1,id 2,id 0] ∧
      (meld.map PlacedSticker.timestamp) = [5,6,7] ∧
      (split.map fun rs => rs.map (fun (ref,ms) => (ref,ms.map PlacedSticker.id))) =
        some [(r 0 1,[]),(r 1 1,[id 1,id 2,id 0])] ∧
      (stickersOnSplit? permanent .two .exile [r 0 1] (r 0 1) 10).isNone ∧
      (stickersOnSplit? permanent .one .exile [r 0 1] (r 1 1) 10).isNone := by decide

end Qedh.Tests.Stickers
