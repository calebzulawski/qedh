import QedhTests.XMage.Catalog
import Qedh.Play
import Qedh.Rules.CR106PaymentProofs
import Qedh.Rules.CR202VariableCosts

namespace Qedh.Tests.ManaCost
open Cards

private def unit (c : Color) := ManaComponent.unit (.colored c)
private def wu := ManaSymbol.hybrid (unit .white) (unit .blue)
private def twoBlack := ManaSymbol.hybrid (.generic 2) (unit .black)
private def face (c : PrintedManaCost) : Face Text :=
  {name := "Spell", types := [.instant], cost := some c}

/-- The examples following CR 202.3, 202.3f, and 202.3g in the pinned edition. -/
theorem printed_values :
    (face {generic := 3, exact := [.colored .blue,.colored .blue]}).manaValue = 5 ∧
    (face {generic := 1, symbols := [wu,wu]}).manaValue = 3 ∧
    (face {symbols := [twoBlack,twoBlack,twoBlack]}).manaValue = 6 ∧
    (face {generic := 1, symbols := [.phyrexian .white,.phyrexian .white]}).manaValue = 3 := by decide

theorem indicator_contributes (f : Face α) (c : Color) (h : c ∈ f.colorIndicator) :
    c ∈ f.baseColors := by simp [Face.baseColors, Color.mem_normalize, h]

theorem printed_colors :
    (face {generic := 2, exact := [.colorless]}).baseColors = [] ∧
    (face {symbols := [wu,.phyrexian .green,.hybridPhyrexian .red .blue,wu]}).baseColors =
      [.white,.blue,.red,.green] ∧
    (face {symbols := [twoBlack]}).baseColors = [.black] ∧
    ((Modification.setColors [] : Modification Text).apply {face := face {symbols := [wu]}, controller := none}).face.colors = [] ∧
    ((Modification.copyFace (face {symbols := [wu]})).apply {face := face {}, controller := none}).face.colors = [.white,.blue] := by decide

theorem x_off_stack (o : Object α) (h : o.zone ≠ .stack) :
    o.manaValue = o.values.manaValueBasis.elim (o.values.face.manaValue 0) (·.value 0) := by simp [Object.manaValue, h]

theorem x_on_stack (o : Object α) (h : o.zone = .stack) :
    o.manaValue = o.values.manaValueBasis.elim (o.values.face.manaValue o.card.announcedX) (·.value o.card.announcedX) := by simp [Object.manaValue, h]

theorem printed_locations :
    let p : CardPrinting Text := ⟨face {symbols := [wu]}, [
      ⟨.manaCost,"{W/U}",.leftOfIllustration⟩,⟨.illustration,"",.upperHalf⟩], none, none, {}⟩
    p.manaCostFields.map PrintedField.location = [.leftOfIllustration] ∧
    p.oracle.printedIndicator? = none ∧
    (({p.oracle with colorIndicator := [.blue,.white]} : Face Text).printedIndicator?).map
      (fun i => (i.location,i.colors)) = some (.leftOfTypeLineBelowArt,[.white,.blue]) := by decide

private def card (f : Face Text) (place : Place) : Card Text := {printed := f,owner := .one,place}

theorem announced_payments :
    let c : PrintedManaCost := {symbols := [twoBlack,.hybridPhyrexian .green .blue,.variable]}
    c.payment? 2 [.mana (.generic 2),.life] = some {mana.generic := 4, life := 2} ∧
    c.payment? 2 [.mana (unit .black),.mana (unit .green)] =
      some {mana := {exact := [.colored .black,.colored .green], generic := 2}} ∧
    c.payment? 2 [.life,.life] = none ∧ c.payment? 2 [.mana (.generic 2)] = none ∧
    CastPrice.withoutManaCost.announcedBase? (some c) {x := 2} = none ∧
    CastPrice.withoutManaCost.announcedBase? (some c) {} = some (some {}) ∧
    (face {symbols := [.snow]}).manaValue = 1 := by decide

theorem life_instead_of_mana : (do
    let f := face {symbols := [.phyrexian .blue]}
    let s : State Text := {cards := [card f .hand]}
    let m ← Play.prepareCast? book s .one ⟨0,0⟩
    let stacked ← play? book s m
    let o ← stacked.board.lookup ⟨0,1⟩
    let d ← o.card.declaredCost
    return o.manaValue == 1 && o.values.face.colors == [.blue] && stacked.life .one == 18 &&
      d.choices.symbolPayments == [.life] && d.total == {life := 2} &&
      (Play.prepareCast? book {s with life := ⟨1,20⟩} .one ⟨0,0⟩).isNone) = some true := by decide

/-- CR 118.13a and 107.3k regression. Activate the same source twice before
passing. Each stack entry keeps its own X and its own payment choices. -/
theorem independent_activation_prices : (do
    let price : ActivationCost := {mana.symbols := [.variable, wu, .phyrexian .red], life := 1}
    let source : Face Text := {
      name := "Source", types := [.artifact], abilities := [.text (.activated price {})] }
    let r := Ref.mk 0 0
    let start : State Text := {
      cards := [card source (.battlefield .one)]
      mana := ⟨[.colored .blue, .colorless, .colored .white, .colored .red], []⟩ }
    let exact := fun x ps => Action.activate r 0 [] {x, symbolPayments := ps}
    guard (!isLegal book start .one (exact 1 []) &&
      !isLegal book start .one (exact 1 [.life, .mana (unit .red)]))
    let first : CostChoices := {x := 1, symbolPayments := [.mana (unit .blue), .life]}
    let move ← Play.prepareActivation? book start .one r 0 [] first
    let middle ← play? book start move
    guard ((Play.prepareActivation? book middle .one r 0 [] first).isNone)
    let next ← Play.prepareActivation? book middle .one r 0
    let done ← play? book middle next
    let [.ability newer, .ability older] := done.stack | none
    let later ← newer.ability.declaredCost
    let earlier ← older.ability.declaredCost
    return (done.stack.map StackObject.announcedX == [0, 1] && done.mana.one.isEmpty &&
      done.life.one == 16 && earlier.choices == first &&
      earlier.total == {mana := {generic := 1, exact := [.colored .blue]}, life := 3} &&
      later.choices.symbolPayments == [.mana (unit .white), .mana (unit .red)] &&
      later.total == {mana.exact := [.colored .white, .colored .red], life := 1})) = some true := by decide

/-- CR 601.2g and 602.2b. A land can produce mana before either proposal.
Choosing life for its only symbol leaves no mana to pay during the proposal. -/
theorem life_only_payment_window : (do
    let cost : PrintedManaCost := {symbols := [.phyrexian .red]}
    let source : Face Text := {name := "Source", types := [.artifact], abilities := [.text (.activated {mana := cost} {})]}
    let start : State Text := {
      cards := [card source (.battlefield .one), card (face cost) .hand, card forest (.battlefield .one)] }
    let life : CostChoices := {symbolPayments := [.life]}
    let extra : Payment := {taps := [(⟨2,0⟩, .colored .green)]}
    let cast := Action.cast ⟨1,0⟩ [] .ordinary life
    let activate := Action.activate ⟨0,0⟩ 0 [] life
    guard (isLegal book start .one (.tapForMana ⟨2,0⟩ (.colored .green)))
    return [cast, activate].all fun action =>
      (play? book start (.act .one action extra)).isNone &&
      (play? book start (.act .one action)).any fun next => next.life.one == 18) = some true := by decide

set_option maxHeartbeats 4000000 in
/-- The same announced X contributes twice, including on a spell copy. The
mana value changes on resolution. The permanent still remembers its entry X. -/
theorem chalice_stack_and_entry : (do
    let chalice ← XMage.catalog.find? (·.name == "Chalice of the Void")
    let s : State Text := {cards := [card chalice .hand], mana := ⟨[.colorless,.colorless],[]⟩}
    let m ← Play.prepareCast? book s .one ⟨0,0⟩ (choices := {x := 1})
    let cast ← play? book s m
    let spell ← cast.board.lookup ⟨0,1⟩
    let copied ← copyStackSpell? book cast ⟨0,1⟩ .two
    let copy ← copied.board.lookup ⟨1,0⟩
    let next ← replay book cast [.act .one .pass,.act .two .pass]
    let entered ← next.board.lookup ⟨0,2⟩
    return spell.manaValue == 2 && copy.manaValue == 2 && entered.manaValue == 0 &&
      entered.card.counters.count (.named "charge") == 1 && (cast.mana .one).isEmpty) = some true := by decide

set_option maxHeartbeats 4000000 in
/-- The positive counterpart to the two negative XMage examples. A matching
spell creates a nontargeting trigger. It counters the exact spell on resolution. -/
theorem chalice_counters_match : (do
    let chalice ← XMage.catalog.find? (·.name == "Chalice of the Void")
    let s : State Text := {cards := [{card chalice (.battlefield .one) with counters := [.named "charge"]},
      card (face {generic := 1}) .hand], mana := ⟨[.colorless],[]⟩}
    let move ← Play.prepareCast? book s .one ⟨1,0⟩
    let cast ← play? book s move
    let [trigger] := cast.waiting | none
    let countered ← replay book cast [.stackTriggers .one [.plain trigger.id []],.act .one .pass,.act .two .pass]
    let result ← countered.board.lookup ⟨1,2⟩
    return result.zone == .graveyard .one && countered.stack.isEmpty) = some true := by decide

end Qedh.Tests.ManaCost
