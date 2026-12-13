import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.SplitCards

open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def leftFace : Face Text :=
  {name := "Strike", types := [.instant], cost := some {generic := 1, exact := [.colored .red]},
    abilities := [.text (.spell (AbilityBody.withTarget .anyDamageTarget fun t =>
      [.setLife .controller 15, .damageTarget t 1]))]}
private def rightFace : Face Text :=
  {name := "Rally", types := [.sorcery], cost := some {generic := 1, exact := [.colored .blue]},
    abilities := [.text (.spell (AbilityBody.withTarget .anyDamageTarget fun t =>
      [.changeLife .controller 3, .damageTarget t 2]))]}
private def printing : OracleCardFaces Text := ⟨.split, leftFace, rightFace⟩
private def splitBook := {book with oracleCards := [], oracleCardFaces := [printing]}
private def split (place : Place := .hand) (owner : Player := .one) : Card Text :=
  splitBook.withSplitHalf {printed := leftFace, owner, place}
private def fusedCard : Card Text :=
  {split with printed.abilities := leftFace.abilities ++ [.keyword .fuse]}
private def stock : List Mana := [.colorless, .colored .red, .colored .blue, .colorless]
private def funded : State Text := {cards := [fusedCard], mana := ⟨stock, []⟩}
private def leftTarget : Target := .player .two
private def rightTarget : Target := .player .one

/-- CR 709.1–2, 709.4a–c. One physical slot supplies two names and both card
types, with a combined mana value and two distinct generic glyphs. -/
theorem combined_characteristics : (do
    let physical ← printing.splitCard? .one .library
    guard (physical == split .library)
    let start : State Text := {cards := [physical]}
    let check := fun s ref => (State.baseBoard s |>.lookup ref).any fun o =>
      let f := o.values.face
      f.rulesNames == ["Strike", "Rally"] && f.types == [.instant, .sorcery] &&
        f.abilities == leftFace.abilities ++ rightFace.abilities && o.manaValue == 4 &&
        f.colors.length == 2 && f.colors.contains .red && f.colors.contains .blue &&
        f.manaCostGlyphs.count (.single (.generic 1)) == 2 && f.manaCostGlyphs.count (.single (.generic 2)) == 0
    return start.cards.length == 1 && check start (r 0) &&
      ({leftFace with cost := some {}}).manaCostGlyphs == [.single (.generic 0)] &&
      [Place.hand, .graveyard, .exile].all (fun place => check (start.moveToTop (r 0) place) (r 0).next) &&
      splitBook.resolveName? (.hasType .instant) "Strike" == some "Strike" &&
      splitBook.resolveName? (.hasType .sorcery) "Rally" == some "Rally" &&
      (splitBook.resolveName? (.hasType .sorcery) "Strike").isNone &&
      (splitBook.resolveName? .any "Strike // Rally").isNone) = some true := by decide +kernel

/-- The usual opening deal instantiates both halves of a registered split card. -/
theorem dealt_from_catalog : (do
    let deck := leftFace :: List.replicate 59 forest
    let opening : OpeningRound := {order := List.range deck.length}
    let started ← prepareRegisteredGame .one .constructed (.both {main := deck}) (.both [opening]) (book := splitBook)
    let card ← started.state.board.lookup (r 0)
    return (card.zone, card.values.face.rulesNames)) = some (.hand .one, ["Strike", "Rally"]) := by decide +kernel

set_option maxRecDepth 6000 in
/-- CR 709.3a–b. The declared half controls timing, prohibitions, targets and
payment. The spell copy retains that half and the physical card regains both. -/
theorem selected_half : (do
    let offMain := {funded with step := .upkeep}
    let ban : Card Text := {
      printed := {forest with abilities := [
        .text (.staticRules {prohibitions := [.cast (.proposedSpell (.hasType .sorcery))]})]}
      owner := .two
      place := .battlefield .two }
    let left := Action.cast (r 0) [leftTarget] (face := .split .left)
    let right := Action.cast (r 0) [rightTarget] (face := .split .right)
    let bounded := {funded with cards := [fusedCard, ban]}
    let nonmodal := {splitBook with oracleCardFaces := [{printing with layout := .transformingDoubleFaced}]}
    let ordinary := {funded with cards := [{printed := leftFace, owner := .one, place := .hand}]}
    guard (isLegal splitBook offMain .one left && !isLegal splitBook offMain .one right &&
      isLegal splitBook funded .one right && isLegal splitBook bounded .one left &&
      !isLegal splitBook bounded .one right &&
      !isLegal nonmodal ordinary .one (.cast (r 0) [rightTarget] (face := .transformed)) &&
      !canProposeCast splitBook funded .one (r 0) [leftTarget] &&
      !canProposeCast splitBook funded .one (r 0) [leftTarget, rightTarget] (face := .split .left))
    let cast ← Play.prepareCast? splitBook funded .one (r 0) [rightTarget] (face := .split .right) >>= play? splitBook funded
    let spell ← cast.board.lookup (r 0).next
    guard (spell.values.face == {rightFace with colors := [.blue]} && spell.manaValue == 2 &&
      spell.card.splitCast == some .right && cast.mana.one == [.colored .red, .colorless])
    let copies ← copyStackSpell? splitBook cast spell.ref .two
    let copy ← copies.board.lookup (r 1)
    guard (copy.values.face == spell.values.face && copy.card.splitCast == some .right && copy.card.splitRight.isNone)
    let after ← replay splitBook cast passes
    let returned ← after.board.lookup spell.ref.next
    return (after.life.one, returned.values.face.rulesNames, returned.card.splitCast)) =
      some (21, ["Strike", "Rally"], none) := by decide +kernel

set_option maxRecDepth 6000 in
/-- CR 702.102a–d. Fusing locks both prices and starts two typed target scopes.
The left half sets the life total before the right half increases it. -/
theorem fuse_both_halves : (do
    let choose := fun s ts => Play.prepareCast? splitBook s .one (r 0) ts (face := .split .fused)
    let ts := [leftTarget, rightTarget]
    guard ((choose funded [leftTarget]).isNone && (choose {funded with cards := [split]} ts).isNone &&
      (choose {funded with mana := ⟨[.colored .red, .colored .blue], []⟩} ts).isNone)
    let cast ← choose funded ts >>= play? splitBook funded
    let spell ← cast.board.lookup (r 0).next
    guard (cast.stack.length == 1 && cast.mana.one.isEmpty && spell.manaValue == 4 &&
      spell.values.face.rulesNames == ["Strike", "Rally"] && spell.card.splitCast == some .fused &&
      cast.stack.map StackObject.targets == [ts])
    let copyState ← copyStackSpell? splitBook cast spell.ref .one
    let copy ← copyState.board.lookup (r 1)
    guard (copy.values.face == spell.values.face && copy.card.splitCast == some .fused && copy.card.splitRight.isNone)
    let finished ← replay splitBook cast passes
    let copyFinished ← replay splitBook copyState passes
    return (finished.life, copyFinished.life)) = some (⟨16, 19⟩, ⟨16, 19⟩) := by decide +kernel

private def aftermathCard (place : Place) (p : Player := .one) : Card Text :=
  {split place p with splitRight := some {rightFace with abilities := .graveyardCast .aftermath :: rightFace.abilities}}
private def aftermathMethod : CastMethod := .fromGraveyard 1 .aftermath
private def offer (face := CastFace.front) : Instruction [] :=
  .offerCardPlay .controller (.specific (r 1)) (.cast face) .withoutManaCost
private def during (body : AbilityBody) (target : Card Text) (ts : List Target := []) : State Text :=
  {cards := [{printed := {leftFace with abilities := [.text (.spell body)]}, owner := .one, place := .stack .one ts},
    target], step := .upkeep}

set_option maxRecDepth 6000 in
/-- CR 702.127a. Only the aftermath half has the card's graveyard permission.
The replacement follows every departure even when another effect supplied the cast. -/
theorem aftermath_origin_and_departures : (do
    let s := {funded with cards := [aftermathCard .graveyard]}
    let choose := fun s => Play.prepareCast? splitBook s .one (r 0) [rightTarget] aftermathMethod (face := .split .right)
    let wrong := Action.cast (r 0) [leftTarget] aftermathMethod (face := .split .left)
    guard (!isLegal splitBook s .one wrong &&
      (choose {s with cards := [aftermathCard .graveyard .two]}).isNone &&
      !isLegal splitBook {s with cards := [aftermathCard .hand]} .one
        (.cast (r 0) [rightTarget] (face := .split .right)))
    let cast ← choose s >>= play? splitBook s
    let id := (r 0).next
    let countered ← counterSpell? cast id splitBook .ownersHand
    let resolved ← replay splitBook cast passes
    let fromEffect ← replay splitBook (during {instructions := [offer (.split .right)]}
      (aftermathCard .graveyard .two)) passes
    let instructed ← play? splitBook fromEffect (.castOfferedCard .one (some [rightTarget]))
    let bounced := instructed.moveToTop (r 1).next .hand
    let barred ← replay splitBook (during {instructions := [offer (.split .right)]}
      (aftermathCard .exile)) passes
    return cast.mana.one == [.colored .red, .colorless] && resolved.life.one == 21 &&
      [cast.moveToTop id .hand, countered, resolved].all (fun st =>
        (st.board.lookup id.next).any (·.zone == .exile)) &&
      (bounced.board.lookup (r 1).next.next).any (·.zone == .exile) &&
      barred.resolutionPrompt.isNone && barred.stack.isEmpty) = some true := by decide +kernel

private def offered : Option (State Text) :=
  replay splitBook (during {instructions := [offer]} {fusedCard with place := .exile}) passes

set_option maxRecDepth 6000 in
/-- CR 709.3, 709.3c. A resolving effect offers the eligible halves of either
the original card or a physical card copy. The accepted choice reaches the stack. -/
theorem offered_halves : (do
    let s ← offered
    guard (Play.decision s == .castOfferedCard .one (r 1) .exile (.split .left) .withoutManaCost .none [.split .right] &&
      (play? splitBook s (.castOfferedCard .one (some [rightTarget]))).isNone &&
      (play? splitBook s (.castOfferedCard .one (some [leftTarget, rightTarget]) (face := some (.split .fused)))).isNone)
    let cast ← play? splitBook s (.castOfferedCard .one (some [rightTarget]) (face := some (.split .right)))
    let copyBody := AbilityBody.withTarget (.object (.inZone .exile)) fun t =>
      [.offerCastCardCopy .controller t .withoutManaCost]
    let copied ← replay splitBook (during copyBody (split .exile .two) [.object (r 1)]) passes
    guard (Play.decision copied == .castCardCopy .one (r 2) .withoutManaCost [.split .left, .split .right])
    let physical ← copied.board.lookup (r 2)
    guard (physical.card.kind == .cardCopy && physical.card.printed == leftFace && physical.card.splitRight == some rightFace)
    let copyCast ← play? splitBook copied (.castCardCopy .one (some [leftTarget]) (face := some (.split .left)))
    let direct ← cast.board.lookup (r 1).next
    let duplicate ← copyCast.board.lookup (r 2).next
    return (direct.values.face.rulesNames, duplicate.values.face.rulesNames)) = some (["Rally"], ["Strike"]) := by decide +kernel

#guard offered.any fun s => (XMage.roundTripState s).toOption == some s

end Qedh.Tests.SplitCards
