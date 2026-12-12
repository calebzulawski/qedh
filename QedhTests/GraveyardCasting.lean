import QedhTests.XMage.Snapshot

namespace Qedh.Tests.GraveyardCasting
open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def card (face : Face Text) (place : Place := .graveyard) (owner := Player.one) : Card Text :=
  {printed := face, owner, place}
private def spell (abilities : List (Ability Text)) (type := CardType.instant) (cost : PrintedManaCost := {}) : Face Text :=
  {name := "Spell", types := [type], cost := some cost,
    abilities := abilities ++ [.text (.spell {instructions := [.changeLife .controller 1]})]}
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def method (permission : GraveyardCast) (index := 0) : CastMethod := .fromGraveyard index permission

/-- Flashback's own X binds the spell's printed X too. Phyrexian symbols in
the alternative price take their own choices. A cast observer sees the origin. -/
theorem flashback_price_and_origin : (do
    let price : ResourcePrice := {mana.symbols := [.variable, .phyrexian .green]}
    let fb := GraveyardCast.flashback price
    let face := spell [.graveyardCast fb] .instant {generic := 4, symbols := [.variable]}
    let watch := {forest with abilities := [.text (.triggered (.casts .everyone (.castFrom .graveyard)) {})]}
    let s : State Text := {
      cards := [card face, card watch (.battlefield .one)]
      mana := ⟨[.colorless], []⟩}
    let choices : AnnouncementChoices := {x := 1, symbolPayments := [.life]}
    let action := Action.cast (r 0) [] (method fb) choices
    guard (!isLegal book s .one (.cast (r 0) []) &&
      !isLegal book s .two action &&
      !isLegal book s .one (.cast (r 0) [] (method (.flashback {})) choices) &&
      !isLegal book {s with cards := [card face .hand]} .one action &&
      !isLegal book {s with cards := [card face .graveyard .two]} .one action &&
      !isLegal book s .one (.cast (r 0) [] (method fb) {choices with alternative := some 0}))
    let move ← Play.prepareCast? book s .one (r 0) (method := method fb) (choices := choices)
    let stack ← play? book s move
    let o ← stack.board.lookup (r 0).next
    let d ← o.card.declaredCost
    let [trigger] := stack.waiting | none
    return d.total == {mana.generic := 1, life := 2} && o.manaValue == 5 &&
      o.card.castRecord.any (·.origin == some (.graveyard .one)) &&
      trigger.origin == .trigger (.casts .everyone (.castFrom .graveyard)) (.spellCast .one (r 0).next) &&
      stack.life.one == 18) = some true := by decide +kernel

/-- A hand or library move, a counter, and successful resolution with
buyback all go through the stack-exit replacement. -/
theorem flashback_replaces_all_departures : (do
    let fb := GraveyardCast.flashback {}
    let face := spell [.graveyardCast fb, .text (.castAddition (.buyback 0 {}))]
    let s : State Text := {cards := [card face]}
    let choices : AnnouncementChoices := {spellAdditions := [⟨.buyback 0, []⟩]}
    let move ← Play.prepareCast? book s .one (r 0) (method := method fb) (choices := choices)
    let cast ← play? book s move
    let ref := (r 0).next
    let returned := cast.moveToTop ref .hand
    let (tucked, arrivals) := moveIntoLibraries book cast [ref]
    let countered ← counterSpell? cast ref book .ownersHand
    let resolved ← replay book cast passes
    return arrivals.isEmpty && resolved.life.one == 21 &&
      [returned, tucked, countered, resolved].all (fun st =>
        (st.cards[0]?).any (fun c => c.place == .exile && c.generation == ref.generation + 1))) =
    some true := by decide +kernel

/-- Sacrifice can be the entire flashback price even when the ordinary
mana cost is unpayable. The alternative retains both payment receipts. -/
theorem sacrifice_for_flashback : (do
    let sacrifice : ZoneCost := .choose .sacrifice (.hasType .creature)
    let fb := GraveyardCast.flashback {} [sacrifice,sacrifice]
    let face := {spell [.graveyardCast fb] .sorcery with cost := none}
    let s : State Text := {cards := [card face, card grizzlyBears (.battlefield .one), card grizzlyBears (.battlefield .one)]}
    let prepare := fun second => Play.prepareCast? book s .one (r 0) (method := method fb)
      (choices := {zonePayments := [(0,r 1),(1,second)]})
    guard ((prepare (r 1)).isNone)
    let cast ← prepare (r 2) >>= play? book s
    let paid ← cast.cards[0]?.bind Card.declaredCost
    let finished ← replay book cast passes
    return paid.total == {} && paid.zoneChanges.map PaidZoneChange.object == [r 1,r 2] &&
      (finished.cards[0]?).any (·.place == .exile)) = some true := by decide +kernel

/-- The permission is read on the card, but flashback and jump-start require
an instant or sorcery on the proposed stack. Ordinary sorcery timing applies. -/
theorem flashback_proposal_and_timing : (do
    let fb := GraveyardCast.flashback {}
    let face := spell [.graveyardCast fb] .sorcery
    let s : State Text := {cards := [card face]}
    let v : Situation Text := ⟨s, s.board, .one⟩
    let orig ← v.board.lookup (r 0)
    let instance' := v.announce orig.ref [] (.byAction (method fb))
    let proposed ← instance'.proposedSpell? orig.ref
    let changed := {proposed with spell.values.face := grizzlyBears}
    return decide ((method fb).Permitted v book orig proposed) &&
      !decide ((method fb).Permitted v book orig changed) &&
      !isLegal book {s with step := .endStep} .one (.cast (r 0) [] (method fb)) &&
      !isLegal book {s with active := .two} .one (.cast (r 0) [] (method fb))) = some true := by decide

/-- CR 400.7g. A grant confined to the graveyard supplies just the elected
casting ability on the new spell. It still has the original grant timestamp. -/
theorem acquired_flashback_follows_the_cast : (do
    let permission := GraveyardCast.flashbackManaCost
    let face := spell [] .instant {symbols := [.phyrexian .blue]}
    let grant : Effect Text := {
      layer := .ability, timestamp := 7
      selector := .both (.ref (r 0)) (.inZone (.graveyard .one))
      change := .grantAbilities [.graveyardCast permission, .keyword .lifelink]}
    let s : State Text := {cards := [card face], effects := [grant]}
    let planned ← Play.prepareCast? book s .one (r 0) (method := method permission 1)
    let cast ← play? book s planned
    let live ← cast.board.lookup (r 0).next
    guard (cast.life.one == 18 && live.card.stackCastGrant == some (.graveyard permission 7) &&
      live.values.face.abilities.contains (.graveyardCast permission (some 7)) &&
      !live.values.face.keywords.contains .lifelink)
    let copied ← copyStackSpell? book cast live.ref .two
    let copy ← copied.board.lookup (r 1)
    let remove : Effect Text := {
      layer := .ability, timestamp := 8, selector := .ref live.ref, change := .setAbilities []}
    let without := {cast with effects := cast.effects ++ [remove]}
    let resolved ← replay book cast passes
    return copy.card.castingChoice == live.card.castingChoice && copy.card.castRecord.isNone &&
      (copy.values.face.abilities.all (·.graveyardCast?.isNone)) &&
      (resolved.cards[0]?).any (fun c => c.place == .exile && c.stackCastGrant.isNone) &&
      ((without.moveToTop live.ref .graveyard).cards[0]?).any (·.place == .graveyard)) =
    some true := by decide +kernel

/-- The same card offers both methods. Retrace demands a land and allows
another cast after resolving. Jump-start accepts a nonland and exiles the spell. -/
theorem retrace_and_jump_start : (do
    let face := spell [.graveyardCast .retrace, .graveyardCast .jumpStart]
    let s : State Text := {cards := [card face, card forest .hand, card grizzlyBears .hand]}
    let choose := fun st ref method payment =>
      Play.prepareCast? book st .one ref (method := method) (choices := {zonePayments := [(0,payment)]})
    let retrace := method .retrace
    let jump := method .jumpStart 1
    guard ((choose s (r 0) retrace (r 2)).isNone &&
      (choose s (r 0) jump (r 0)).isNone && (choose s (r 0) (method .jumpStart) (r 2)).isNone)
    let replayed ← choose s (r 0) retrace (r 1) >>= play? book s
    let d ← replayed.cards[0]?.bind Card.declaredCost
    guard (d.zoneChanges == [⟨0,.discard,r 1,.hand .one,.graveyard .one,none⟩])
    let returned ← replay book replayed passes
    let recast := (r 0).next.next
    let jumped ← choose returned recast jump (r 2) >>= play? book returned
    let d ← jumped.cards[0]?.bind Card.declaredCost
    let done ← replay book jumped passes
    return d.zoneChanges == [⟨0,.discard,r 2,.hand .one,.graveyard .one,none⟩] &&
      done.life.one == 22 && (done.cards[0]?).any (fun c => c.place == .exile && c.generation == 4)) =
    some true := by decide +kernel

/-- Escape pays through the ordinary mana, life and zone-cost machinery.
The new permanent reads whether its predecessor spell escaped before entry. -/
theorem escape_payment_and_entry : (do
    let pay : ZoneCost := .choose (.exileFrom .graveyard) .any
    let escape := GraveyardCast.escape {mana.generic := 1} [pay,pay]
    let face := {grizzlyBears with cost := some {}, abilities := [
      .graveyardCast escape, .text (.staticRules {entersWith := [⟨.plusOne, .ifEscaped 2, .controller⟩]})]}
    let s : State Text := {
      cards := [card face, card forest, card forest, card forest .graveyard .two]
      mana := ⟨[.colorless], []⟩}
    let prepare := fun second => Play.prepareCast? book s .one (r 0) (method := method escape)
      (choices := {zonePayments := [(1,second),(0,r 1)]})
    guard ((prepare (r 1)).isNone && (prepare (r 3)).isNone)
    let cast ← prepare (r 2) >>= play? book s
    let spell ← cast.board.lookup (r 0).next
    let d ← spell.card.declaredCost
    guard (spell.card.escaped && d.zoneChanges.map PaidZoneChange.object == [r 2,r 1] &&
      (cast.moveToTop spell.ref .hand).cards[0]?.any (·.place == .hand))
    let resolved ← replay book cast passes
    let entrant ← resolved.board.lookup (r 0).next.next
    let again := resolved.moveToTop entrant.ref .graveyard
    return entrant.card.escaped && entrant.card.counters == [.plusOne,.plusOne] &&
      (again.cards[0]?).any (fun c => c.place == .graveyard && !c.escaped)) = some true := by decide +kernel

#guard (
    let permission := GraveyardCast.escape {mana.symbols := [.hybrid (.generic 2) (.unit (.colored .red))]}
      [.choose (.exileFrom .graveyard) .any]
    let action := Action.cast (r 0) [] (method permission) {
      zonePayments := [(0,r 1)], symbolPayments := [.mana (.generic 2)]}
    (Lean.fromJson? (Lean.toJson action)).toOption == some action)

end Qedh.Tests.GraveyardCasting
