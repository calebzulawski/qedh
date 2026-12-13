import QedhTests.XMage

namespace Qedh.Tests.Casting
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot, generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, place, owner}
private def red := Mana.colored .red
private def tested (x : Nat) : Action := .cast (r 1) [.player .two] .ordinary {x}
private def duel : State Text := {
  cards := [card voidWinnower (.battlefield .two) .two, card blaze .hand],
  mana := ⟨List.replicate 5 red, []⟩}

/-- The replay verifier checks all symbol choices when it certifies a refused
cast. A missing interpretation of a cost cannot certify a refusal. -/
private def rejectionCheck (symbol : ManaSymbol) (pool : List Mana) : Except String (State Text) :=
  let face : Face Text := {name := "Payment probe", types := [.artifact], cost := some {symbols := [symbol]}}
  let s : State Text := {cards := [card face .hand], mana := ⟨pool, []⟩}
  XMage.replayFrom book s [.expectLegal (.cast .one face.name none) false]

#guard (rejectionCheck (.hybrid (.unit (.colored .blue)) (.unit red)) [red]).isOk == false
#guard (rejectionCheck (.hybrid (.unit (.colored .blue)) (.unit red)) []).isOk
#guard (rejectionCheck .snow [.colorless]).isOk == false

/-- CR 601.3 and 601.2e. For any actor, initial state, cost payment and
announced choices, a prohibition on that proposal excludes every successor. -/
theorem veto_excludes_every_successor [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (r : Ref) (targets : List Target) (method : CastMethod) (choices : CostChoices) (modes : ModeChoices)
    (veto : vetoed ⟨s,s.board,p⟩ book (.cast r targets method choices modes) = true) (payment : Payment) :
    play? book s (.act p (.cast r targets method choices modes) payment) = none := by
  cases result : play? book s (.act p (.cast r targets method choices modes) payment) with
  | none => rfl
  | some t => exact (veto_overrides veto ((play_iff.mp result).action_legal)).elim

/-- CR 601.3a, printed example. The rule tests Rolling Thunder's
announced {X}{R}{R} mana value for every X. Its damage allocation is a
separate CR 601.2d obligation. -/
theorem rolling_thunder_cost (x : Nat) (o : Object α) (board : Board α)
    (stacked : o.zone = .stack) (value : o.card.announcedX = x)
    (cost : o.values.face.cost = some {exact := [red,red], symbols := [.variable]})
    (basis : o.values.manaValueBasis = none) :
    ObjectFilter.evenManaValue.matches board o = ((x + 2) % 2 == 0) := by
  simp [ObjectFilter.matches, Object.manaValue, Face.manaValue, PrintedManaCost.value, ManaSymbol.value,
    stacked, value, cost, basis, Nat.add_comm]

theorem both_directions_of_X : (do
    guard (!canProposeCast book duel .one (r 1) [.player .two] .ordinary {x := 3} &&
      !isLegal book duel .one (tested 3) &&
      (play? book duel (.act .one (tested 3) {spent := List.replicate 4 red})).isNone)
    let stacked ← play? book duel (.act .one (tested 4) {spent := List.replicate 5 red})
    let spell ← stacked.board.lookup (r 1 1)
    guard (spell.zone == .stack && spell.manaValue == 5 && spell.controllerOrOwner == .one)
    let done ← replay book stacked [.act .one .pass, .act .two .pass]
    return (done.life.two,done.cards[1]?.map Card.place)) = some (16,some .graveyard) := by decide

/-- CR 601.3b. The grant reads the origin for its zone, the initial state for
priority and the proposed spell for its qualities. Its mana cost is checked separately. -/
theorem permission_looks_ahead : (do
    let grant : CastPermission := {
      condition := .both (.inZone .spell (.ofActor .graveyard))
        (.proposedSpell .evenManaValue), timing := .withPriority}
    let source := {forest with abilities := [.text (.staticRules {castPermissions := [grant]})]}
    let s := {duel with cards := [card source (.battlefield .one), card blaze .graveyard], step := .endStep}
    guard ((s.board.lookup (r 1)).any (fun o => o.manaValue == 1) && isLegal book s .one (tested 3) &&
      !isLegal book s .one (tested 4) && !isLegal book {s with window := .priority .two} .one (tested 3))
    let route := CastMethod.granted (r 0) 0 0 .printed .asProduced
    let move ← Play.prepareCast? book s .one (r 1) [.player .two] route {x := 3}
    let t ← play? book s move
    return t.stack.map StackObject.id) = some [.spell (r 1 1)] := by decide

/-- CR 601.6. A prohibition can first appear while the proposal is being
formed. Tapping for mana happens after legality has been checked. -/
theorem proposal_before_payment : (do
    let restriction : Ability Text := .text (.staticRules {prohibitions := [.cast (.proposedSpell .any)]})
    let base : State Text := {cards := [card forest (.battlefield .one), card {blaze with
      cost := some {generic := 1}} .hand]}
    let prohibitWhen := fun cond => ({base with effects := [{
      layer := .ability, timestamp := 1,
      selector := .both (.ref (r 0)) (.existsOnBoard cond), change := .grantAbilities [restriction]}]} : State Text)
    guard (!canProposeCast book (prohibitWhen (.inZone .stack)) .one (r 1) [.player .two])
    let t ← play? book (prohibitWhen .tapped) (.act .one (tested 0)
      {taps := [(r 0,.colored .green)], spent := [.colored .green]})
    return (t.stack.map StackObject.id,t.cards[0]?.map Card.tapped)) = some ([.spell (r 1 1)], some true) := by decide

/-- CR 601.3d, 601.6a. Flash present in the original hand of a single-faced
cast suffices for ordinary timing even when the spell loses the ability. -/
theorem flash_at_start [DecidableEq α] (v : Situation α) (book : Rulebook α) (card : Object α)
    (proposed : ProposedSpell α) (unsplit : card.card.splitRight = none) (plain : card.card.inset = none)
    (inHand : card.zone = .hand v.actor)
    (priority : HasPriority v) (flash : Keyword.flash ∈ card.values.face.keywords) :
    CastMethod.ordinary.Permitted v book card proposed := by
  have timing : card.forCastTiming proposed.spell = card := by simp [Object.forCastTiming, unsplit, plain]
  unfold CastMethod.Permitted
  rw [timing]
  exact Or.inl ⟨inHand,priority,Or.inr (Or.inl flash)⟩

/-- CR 702.8. The ordinary timing check for a flash object is the same as
for an instant, regardless of which separate permission provides its origin. -/
theorem flash_timing (v : Situation α) (object : Object α)
    (flash : Keyword.flash ∈ object.values.face.keywords) :
    NormalCastTiming v object ↔ HasPriority v := by
  simp [NormalCastTiming, flash]

theorem flash_redundant (v : Situation α) (object : Object α)
    (flash : Keyword.flash ∈ object.values.face.keywords) :
    let addCopy := {object with values.face.abilities := .keyword .flash :: object.values.face.abilities}
    NormalCastTiming v addCopy ↔ NormalCastTiming v object := by
  dsimp only
  rw [flash_timing v object flash]
  apply flash_timing
  simp [Face.keywords, Ability.keyword?]

/-- A cost modifier enters while a spell and an activated ability are waiting.
Subsequent proposals see the new cost while both existing declarations stay locked. -/
theorem existing_prices_stay_locked : (do
    let free : Face Text := {name := "Instant",types := [.instant],cost := some {}}
    let surcharge : Ability Text := .text (.scoped (.only [.stack,.battlefield]) (.staticRules {costRules := [
      {subject := .spell,objects := .neg (.hasName "Tax"),change := .increase {generic := 1}},
      {subject := .activatedAbility,change := .increase {generic := 1}}]}))
    let tax := {forest with
      name := "Tax",types := [.artifact],cost := some {},
      abilities := [.keyword .flash,surcharge]}
    let s : State Text := {cards := [card free .hand,
      card {free with types := [.artifact],abilities := [.text (.activated {} {})]} (.battlefield .one),
      card tax .hand,card free .hand]}
    let first ← play? book s (.act .one (.cast (r 0) []))
    let second ← play? book first (.act .one (.activate (r 1) 0 []))
    let .ability old ← second.stack.head? | none
    let third ← play? book second (.act .one (.cast (r 2) []))
    guard (!isLegal book third .one (.cast (r 3) []) && !isLegal book third .one (.activate (r 1) 0 []))
    let taxed ← replay book third [.act .one .pass,.act .two .pass]
    let .ability current ← taxed.stack.head? | none
    guard (!isLegal book taxed .one (.cast (r 3) []) && !isLegal book taxed .one (.activate (r 1) 0 []))
    let initialCost ← first.cards[0]?.bind Card.declaredCost
    return ((taxed.cards[0]?.bind Card.declaredCost) == some initialCost &&
      old.ability.declaredCost.isSome && current.ability.declaredCost == old.ability.declaredCost)) = some true := by decide +kernel

theorem winnower_blocking : (do
    let blockers : State Text := {
      cards := [card voidWinnower (.battlefield .one),
      card grizzlyBears (.battlefield .two) .two, card {grizzlyBears with cost := some {generic := 3}} (.battlefield .two) .two],
      enteredAttackers := [r 0], step := .blockers, window := .turnAction}
    guard (!isLegal book blockers .two (.block [⟨r 1,r 0⟩]))
    let next ← play? book blockers (.act .two (.block [⟨r 2,r 0⟩]))
    return next.blockStatus? (r 0)) = some (some .blocked) := by decide

/-- CR 702.62c. Suspending tests a possible cast, with its own X and no cast payment. -/
theorem suspend_witness : (do
    let suspended := {blaze with
      cost := some {exact := [red,red],symbols := [.variable]},
      abilities := [.text (.specialAction (.suspend 2 {}))]}
    let s := {duel with cards := [card voidWinnower (.battlefield .two) .two, card suspended .hand], mana := .both []}
    guard ((Play.prepareSpecialMove? book s .one (.fromAbility (r 1) 0)).isNone)
    let m ← Play.prepareSpecialMove? book s .one (.fromAbility (r 1) 0 1)
    let t ← play? book s m
    let o ← t.board.lookup (r 1 1)
    return (o.zone,o.card.announcedX,o.card.counters.count .time)) = some (.exile,0,2) := by decide

/-- CR 107.3d and 118.13c. X=1 permits the hypothetical cast. X=2 is paid
for the special action. Its remaining symbol can be paid with mana or life. -/
theorem separate_special_price : (do
    let cost : PrintedManaCost := {symbols := [.variable, .phyrexian .red]}
    let source := {blaze with
      cost := some {exact := [red,red], symbols := [.variable]}
      abilities := [.text (.specialAction (.suspend 2 cost))]}
    let s := {duel with
      cards := [card voidWinnower (.battlefield .two) .two, card source .hand]
      mana := ⟨[.colorless, .colorless], []⟩ }
    let use := fun prospect x symbols => SpecialAction.fromAbility (r 1) 0 prospect ⟨x, symbols⟩
    guard (!(isLegal book s .one (.special (use 0 2 [.life]))) &&
      !(isLegal book s .one (.special (use 1 2 []))) &&
      (Play.prepareSpecialMove? book s .one (use 1 3 [.life])).isNone &&
      (Play.prepareSpecialMove? book s .one (use 1 2 [.mana (.unit red)])).isNone)
    let prepared ← Play.prepareSpecialMove? book s .one (use 1 2 [])
    guard (prepared == .act .one (.special (use 1 2 [.life])) {spent := [.colorless, .colorless]})
    let t ← play? book s prepared
    let exiled ← t.board.lookup (r 1 1)
    let rich := {s with mana := ⟨[red, .colorless, .colorless], []⟩}
    let paid ← Play.prepareSpecialMove? book rich .one (use 1 2 [.mana (.unit red)])
    let u ← play? book rich paid
    return (exiled.zone, t.mana.one, t.life.one, u.mana.one, u.life.one)) =
      some (.exile, [], 18, [], 20) := by decide

end Qedh.Tests.Casting
