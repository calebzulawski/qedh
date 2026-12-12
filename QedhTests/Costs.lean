import QedhTests.XMage

namespace Qedh.Tests.Costs
open Cards

private def r (slot : Nat) (gen := 0) : Ref := ⟨slot,gen⟩
private def card (f : Face Text) (place : Place) (p := Player.one) : Card Text := {printed := f,place,owner := p}
private def passes (p : Player) : List Move := [.act p .pass,.act p.opponent .pass]
private def red := Mana.colored .red
private def green := Mana.colored .green
private def blue := Mana.colored .blue
private def bears := card grizzlyBears
private def free : Face Text := {name := "Spell",types := [.instant],cost := some {}}

theorem specific_reductions :
    let c : Cost := {exact := [green, .colorless, red],generic := 4}
    let symbols : List ManaSymbol := [.single (.unit green),.single (.unit green),.single (.unit blue),
      .single (.unit .colorless),.single (.unit .colorless)]
    c.reduceSymbols? symbols [] = some {exact := [red],generic := 1} ∧
    c.reduceSymbols? [.single (.generic 20)] [] = some {exact := [green,.colorless,red]} := by decide

theorem symbol_reductions :
    let base : Cost := {exact := [green,red],generic := 3}
    let hybrid := ManaSymbol.hybrid (.generic 2) (.unit red)
    base.reduceSymbols? [hybrid,.phyrexian .green,.snow] [.generic 2] = some {exact := [red]} ∧
    base.reduceSymbols? [hybrid,.phyrexian .green,.snow] [.unit red] = some {generic := 2} ∧
    base.reduceSymbols? [hybrid] [] = none ∧ base.reduceSymbols? [hybrid] [.unit blue] = none ∧
    base.reduceSymbols? [.snow] [.generic 1] = none ∧
    base.reduceSymbols? [.hybridPhyrexian .red .blue] [.unit red] = some {exact := [green],generic := 3} := by decide

private def staticCost (change : CostAdjustment) (subject : CostSubject := .spell) (onlySelf := false) : Ability Text :=
  .text (.staticRules {costRules := [{change,subject,onlySelf}]})
private def artifact (abilities : List (Ability Text)) : Face Text :=
  {name := "Artifact",types := [.artifact],abilities}
private def spell : Face Text := {grizzlyBears with cost := none, abilities := [
  staticCost (.alternative {mana.exact := [green]}) .spell true,
  staticCost (.additional {life := 2} true) .spell true,
  staticCost (.additional {mana.generic := 1} false) .spell true,
  staticCost (.additional {mana.exact := [red]} true) .spell true]}
private def reducers := artifact [staticCost (.reduce (.single (.generic 1))),staticCost (.increase {generic := 1})]
private def start : State Text := {
  cards := [card spell .hand, card reducers (.battlefield .one)],
  mana := ⟨[green,red,blue],[]⟩}
private def selected : CostChoices := {alternative := some 0,additions := [0,1]}
private def declared? (s : State Text) (i : Nat) := (s.cards[i]?).bind Card.declaredCost

theorem proposal_and_unpayable :
    canProposeCast book start .one (r 0) [] ∧ ¬ Legal book start .one (.cast (r 0) []) ∧
    (play? book start (.act .one (.cast (r 0) []) {spent := [blue]})).isNone ∧
    !canProposeCast book start .one (r 0) [] .ordinary {alternative := some 7} ∧
    !canProposeCast book start .two (r 0) [] ∧
    Legal book start .one (.cast (r 0) [] .ordinary selected) := by decide

theorem additional_and_alternative_costs :
    (do
      let m ← Play.prepareCast? book start .one (r 0) [] .ordinary selected
      let stacked ← play? book start m
      let d ← declared? stacked 0
      guard (d.base.isNone && d.total == ⟨⟨[green,red],1⟩,2⟩ && d.choices == selected)
      guard (d.paidAdditional ⟨r 0 1,1,0⟩ && d.paidAdditional ⟨r 0 1,2,0⟩ &&
        d.paidAdditional ⟨r 0 1,3,0⟩ && !d.paidAdditional ⟨r 0,1,0⟩)
      guard (stacked.life .one == 18 && (stacked.mana .one).isEmpty)
      let copy ← copyStackSpell? book stacked (r 0 1) .two
      guard (declared? copy 2 == some d && copy.life .two == 20 && (copy.cards[2]?).any (·.manaSpentToCast.isEmpty))
      let permanent ← replay book stacked (passes .one)
      let o ← permanent.board.lookup (r 0 2)
      return (o.zone == .battlefield && o.card.manaSpentToCast == [green,red,blue] && o.values.face.cost.isNone && o.card.declaredCost == some d &&
        (declared? (permanent.moveToTop o.ref .exile) 0).isNone)) = some true := by decide

theorem optional_additions_are_independent :
    let try' (opts : List Nat) := Play.prepareCast? book start .one (r 0) [] .ordinary {alternative := some 0,additions := opts}
    (try' []).isSome ∧ (try' [1]).isSome ∧ (try' [0]).isSome ∧ (try' [0,1]).isSome ∧
    (try' [0,0]).isNone ∧ (try' [2]).isNone ∧
    (Play.prepareCast? book {start with life := ⟨1,20⟩} .one (r 0) [] .ordinary selected).isNone := by decide

theorem required_alternative :
    let s : State Text := {start with cards := [{card spell .exile with plottedOn := some 1}, card reducers (.battlefield .one)], turn := 2}
    (do
      let m ← Play.prepareCast? book s .one (r 0) [] .plotted
      guard ((Play.prepareCast? book s .one (r 0) [] .plotted selected).isNone)
      let t ← play? book s m
      let d ← declared? t 0
      return (d.base,d.total,(t.cards[0]?).bind Card.castingChoice)) = some (some {},{mana.generic := 1},some (.byAction .plotted)) := by decide

theorem activation_cost_is_locked :
    let cost : ActivationCost := {mana := {exact := [green]},tapSource := true}
    let source := artifact [.text (.activated cost {}),
      .text (.staticRules {costRules := [{
        subject := .activatedAbility,onlySelf := true,sourceCondition := .neg .tapped,
        change := .additional {life := 2} true}]})]
    let s : State Text := {cards := [card source (.battlefield .one)],mana := ⟨[green],[]⟩}
    let move := Move.act .one (.activate (r 0) 0 [] {additions := [0]}) {spent := [green]}
    (do
      let t ← play? book s move
      let .ability entry ← t.stack.head? | none
      let d ← entry.ability.declaredCost
      return (t.life .one,(t.cards[0]?).map Card.tapped,d.total,entry.ability.origin)) =
      some (18,some true,⟨{exact := [green]},2⟩,.activation cost) := by decide

theorem color_and_type_permissions :
    let cost : Cost := {exact := [blue,.colorless,red],generic := 1}
    ManaSpending.anyColor.units cost = {exact := [.colorless],generic := 3} ∧
    ManaSpending.anyType.units cost = {generic := 4} ∧
    ¬ Payable [green,green,green,green] (ManaSpending.anyColor.units cost) ∧
    Payable [.colorless,green,green,green] (ManaSpending.anyColor.units cost) := by decide

theorem spending_tied_to_permission :
    let price := CastPrice.alternative {mana.exact := [blue,.colorless]}
    let source := artifact [.text (.staticRules {castPermissions := [
      {condition := .inZone .spell (.ofActor .graveyard),price,spending := .anyType}]})]
    let s : State Text := {cards := [card source (.battlefield .one),card free .graveyard,
      card {free with cost := some {exact := [blue]}} .hand],mana := ⟨[red,green],[]⟩}
    let route := CastMethod.granted (r 0) 0 0 price .anyType
    (do
      guard ((Play.prepareCast? book s .one (r 1)).isNone && (Play.prepareCast? book s .one (r 2)).isNone)
      guard ((Play.prepareCast? book s .one (r 1) [] (.granted (r 0) 0 0 .withoutManaCost .anyType)).isNone)
      let chosen ← Play.prepareCast? book s .one (r 1) [] route
      let stacked ← play? book s chosen
      let d ← declared? stacked 1
      guard ((stacked.cards[1]?).any (·.manaSpentToCast == [red,green]))
      return (d.total.mana,d.manaToSpend,stacked.mana .one,(stacked.cards[1]?).bind Card.castingChoice)) =
      some (⟨[blue,.colorless],0⟩,{generic := 2},[],some (.byAction route)) := by decide

private def payable (cost : ResourceCost) (mode : CostRequirement) : State Text :=
  let op : Instruction [] := .ifPaysCost .controller mode (.resources cost)
    (.givePlayerCounters .controller .energy 1) (.givePlayerCounters .controller .ticket 1)
  {cards := [card {free with abilities := [.text (.spell {instructions := [op]})]} (.stack .one),
    card forest (.battlefield .one)]}

theorem zero_payment_is_a_choice :
    (do
      let s ← replay book (payable {} .optional) (passes .one)
      guard (s.playerCounters.one.isEmpty && s.priorityHolder?.isNone)
      let accepted ← play? book s (.answerCost .one (some {}))
      let refused ← play? book s (.answerCost .one none)
      let required ← replay book (payable {} .mandatory) (passes .one)
      return (accepted.playerCounters.one,refused.playerCounters.one,(play? book required (.answerCost .one none)).isNone)) =
      some ([.energy],[.ticket],true) := by decide

/-- CR 118.13b. The same pending position admits different payments by its
owner. Its mandatory branch considers every option, including paying life. -/
theorem choose_symbols_at_resolution : (do
    let price : ResourcePrice := {mana.symbols := [.variable, .phyrexian .red], life := 1}
    let op : Instruction [] := .ifPaysCost (.specified .two) .mandatory (.resources price .announcedX)
      (.givePlayerCounters (.one (.specified .two)) .energy 1) .nothing
    let spell := {free with abilities := [.text (.spell {instructions := [op]})]}
    let start : State Text := {
      cards := [{card spell (.stack .one) with announcedX := 1}]
      mana := ⟨[], [green, red]⟩ }
    let s ← replay book start (passes .one)
    guard (Play.decision s == .payCost .two .mandatory (.resources price 1))
    let life := some ({spent := [green]} : Payment)
    let mana := some ({spent := [green, red]} : Payment)
    guard ((play? book s (.answerCost .one life [.life])).isNone &&
      (play? book s (.answerCost .two life [])).isNone &&
      (play? book s (.answerCost .two life [.life, .life])).isNone)
    let byLife ← play? book s (.answerCost .two life [.life])
    let byMana ← play? book s (.answerCost .two mana [.mana (.unit red)])
    let oneUnit := {s with mana := ⟨[], [green]⟩}
    guard ((play? book oneUnit (.answerCost .two none)).isNone)
    let poor := {oneUnit with life := ⟨20, 2⟩}
    guard ((play? book poor (.answerCost .two none [.life])).isNone)
    let missed ← play? book poor (.answerCost .two none)
    return byLife.life.two == 17 && byLife.mana.two == [red] && byMana.life.two == 19 &&
      byMana.mana.two.isEmpty && byLife.playerCounters.two == [.energy] &&
      byMana.playerCounters.two == [.energy] && missed.playerCounters.two.isEmpty) = some true := by decide

/-- CR 107.3h. Use the referenced spell's X. A permanent can retain an
entry X on its record, but paying its mana cost off the stack uses zero. -/
theorem pay_referenced_mana_cost : (do
    let printed : PrintedManaCost := {symbols := [.variable, .variable, .phyrexian .blue]}
    let op : Instruction [] := .ifPaysCost .controller .optional (.manaCostOf (.specific (r 1)))
      .nothing (.givePlayerCounters .controller .ticket 1)
    let effect := {free with abilities := [.text (.spell {instructions := [op]})]}
    let make := fun (where_ : Place) (price : Option PrintedManaCost) => ({
      cards := [{card effect (.stack .one) with announcedX := 7},
        {card {free with types := [.artifact], cost := price} where_ with announcedX := 2, position := 1}]
      mana := ⟨List.replicate 4 green, []⟩ } : State Text)
    let stacked ← replay book (make (.stack .two) (some printed)) (passes .one)
    let field ← replay book (make (.battlefield .one) (some printed)) (passes .one)
    guard (Play.decision stacked == .payCost .one .optional (.resources {mana := printed} 2) &&
      Play.decision field == .payCost .one .optional (.resources {mana := printed} 0))
    let paid ← play? book stacked (.answerCost .one (some {spent := List.replicate 4 green}) [.life])
    let freeMana ← play? book field (.answerCost .one (some {}) [.life])
    let absent ← replay book (make (.battlefield .one) none) (passes .one)
    return paid.mana.one.isEmpty && freeMana.mana.one == List.replicate 4 green &&
      paid.life.one == 18 && freeMana.life.one == 18 && absent.resolutionPrompt.isNone &&
      absent.playerCounters.one == [.ticket]) = some true := by decide

theorem mana_abilities_are_optional :
    let state := payable {mana.generic := 1} .mandatory
    (do
      let s ← replay book state (passes .one)
      let noTap ← play? book s (.answerCost .one none)
      let yes ← play? book s (.answerCost .one (some {taps := [(r 1,green)], spent := [green]}))
      let funded ← replay book {state with mana := ⟨[green],[]⟩} (passes .one)
      guard ((play? book funded (.answerCost .one none)).isNone && (play? book funded (.answerCost .one (some {}))).isNone)
      let paid ← play? book funded (.answerCost .one (some {spent := [green]}))
      return (noTap.playerCounters.one,yes.playerCounters.one,paid.playerCounters.one,(paid.cards[1]?).map Card.tapped)) =
      some ([.ticket],[.energy],[.energy],some false) := by decide

theorem life_payments :
    (do
      let s ← replay book (payable {life := 3} .optional) (passes .one)
      let t ← play? book s (.answerCost .one (some {}))
      guard (t.life .one == 17 && t.playerCounters.one == [.energy])
      guard ((play? book s (.answerCost .one (some {taps := [(r 1,green)]}))).isNone)
      let poor := {s with life := ⟨2,20⟩}
      return (play? book poor (.answerCost .one (some {}))).isNone) = some true := by decide

theorem zero_spells_and_activations :
    let source := artifact [.text (.activated {} {instructions := [.givePlayerCounters .controller .energy 1]})]
    let s : State Text := {cards := [card source (.battlefield .one),card free .hand]}
    (do
      let quiet ← replay book s (passes .one)
      guard (quiet.stack.isEmpty && quiet.playerCounters.one.isEmpty && (quiet.cards[1]?).map Card.place == some .hand)
      let cast ← play? book s (.act .one (.cast (r 1) []))
      let activated ← play? book cast (.act .one (.activate (r 0) 0 []))
      return activated.stack.map StackObject.id) = some [.ability 0,.spell (r 1 1)] := by decide

theorem one_payment_per_action :
    let f := {free with cost := some {exact := [green]}}
    let s : State Text := {cards := [card f .hand,card f .hand],mana := ⟨[green],[]⟩}
    let pay : Payment := {spent := [green]}
    (do
      let first ← play? book s (.act .one (.cast (r 0) []) pay)
      return (first.mana.one.isEmpty && !isLegal book first .one (.cast (r 1) []) &&
        (play? book first (.act .one (.cast (r 1) []) pay)).isNone)) = some true := by decide

theorem floor_locks_before_payment :
    let source := artifact [.tapForMana green,
      .text (.staticRules {costRules := [{sourceCondition := .neg .tapped,change := .minimumMana 3}]})]
    let s : State Text := {cards := [card source (.battlefield .one),card free .hand],mana := ⟨[red,blue],[]⟩}
    (do
      guard ((play? book s (.act .one (.cast (r 1) []) {taps := [(r 0,green)],spent := [green]})).isNone)
      let next ← play? book s (.act .one (.cast (r 1) []) {taps := [(r 0,green)],spent := [red,blue,green]})
      let declared ← declared? next 1
      return ((next.cards[0]?).map Card.tapped,declared.total,next.mana.one)) = some (some true,{mana.generic := 3},[]) := by decide

/-- CR 602.4. Tapping a price modifier during activation changes the price
of the next proposal while the earlier spell and ability retain their totals. -/
theorem activation_changes_future_prices : (do
    let tax (subject : CostSubject) : CostRule := {
      subject, sourceCondition := .neg .tapped, change := .increase {generic := 1} }
    let source := artifact [.text (.staticRules {costRules := [tax .spell, tax .activatedAbility]}),
      .text (.activated {} {}), .text (.activated {tapSource := true} {})]
    let start : State Text := {
      cards := [card source (.battlefield .one), card free .hand, card free .hand]
      mana := ⟨[green, green, green], []⟩ }
    let paid : Payment := {spent := [green]}
    let moves : List Move := [.act .one (.cast (r 1) []) paid, .act .one (.activate (r 0) 1 []) paid,
      .act .one (.activate (r 0) 2 []) paid, .act .one (.cast (r 2) [])]
    let done ← replay book start moves
    let prices ← done.stack.mapM fun item => match item with
      | .spell o => o.card.declaredCost.map (·.total.mana.generic)
      | .ability a => a.ability.declaredCost.map (·.total.mana.generic)
    return prices) = some [0, 1, 1, 1] := by decide

theorem spending_across_payments :
    let global := card (artifact [.text (.staticRules {manaSpending := [(.controller,.anyType)]})]) (.battlefield .one)
    let cost : Cost := {exact := [blue,.colorless]}
    let s := payable {mana := cost} .mandatory
    let s := {s with cards := s.cards ++ [global],mana := ⟨[red,green],[]⟩}
    let plotter := artifact [.text (.specialAction (.plot cost))]
    let special : State Text := {cards := [global,card plotter .hand],mana := ⟨[red,green],[]⟩}
    (do
      let prompt ← replay book s (passes .one)
      guard ((play? book prompt (.answerCost .one none)).isNone)
      let paid ← play? book prompt (.answerCost .one (some {spent := [green,red]}))
      let move ← Play.prepareSpecialMove? book special .one (.fromAbility (r 1) 0)
      let plotted ← play? book special move
      return (paid.playerCounters.one,paid.mana.one,(plotted.cards[1]?).map Card.place,plotted.mana.one)) =
      some ([.energy],[],some .exile,[]) := by decide

theorem unless_is_optional (who : SinglePlayer slots) (cost : ResolutionCost slots) (effect : Instruction slots) :
    Instruction.unlessPays who cost effect = .ifPaysCost who .optional cost .nothing effect := rfl

theorem actual_mana_survives_source_exit :
    let observe : Ability Text := .text (.triggered .selfEnters
      {instructions := [.addManaAmount .controller .colorless (.manaSpentToCastSource (some red))]})
    let exiler := AbilityBody.withTarget (.object (.inZone .battlefield)) fun target => [.exileTarget target]
    let f := {artifact [observe] with cost := some {exact := [green]}}
    let other := artifact [.text (.staticRules {manaSpending := [(.controller,.anyType)]}),.text (.activated {} exiler)]
    let s : State Text := {cards := [card f .hand,card other (.battlefield .one)],mana := ⟨[red],[]⟩}
    (do
      let m ← Play.prepareCast? book s .one (r 0)
      let entered ← replay book s ([m] ++ passes .one)
      let stacked ← play? book entered (.stackTriggers .one [.plain 0 []])
      let gone ← replay book stacked ([.act .one (.activate (r 1) 1 [.object (r 0 2)])] ++ passes .one)
      guard ((gone.cards[0]?).any (fun c => c.place == .exile && c.manaSpentToCast.isEmpty))
      let resolved ← replay book gone (passes .one)
      return resolved.mana.one) = some [.colorless] := by decide +kernel

set_option maxHeartbeats 600000 in
/-- CR 118.12, first printed example. The responding activation exiles
Standstill after it triggers. The same stored trigger resolves both branches. -/
theorem cr118_12_standstill :
    let standstill : Face Text := {
      name := "Standstill",types := [.enchantment],cost := some {generic := 1, exact := [blue]},
      abilities := [.text (.triggered (.casts .everyone .any) {instructions := [
        .ifPaysCost .controller .mandatory .sacrificeSource (.drawCards (.opponentsOf .triggeringPlayer) 3) .nothing]})]}
    let exile := AbilityBody.withTarget (.object (.inZone .battlefield)) fun permanent => [.exileTarget permanent]
    let s : State Text := {
      cards := [card standstill (.battlefield .one), card free .hand .two,
      card (artifact [.text (.activated {} exile)]) (.battlefield .one)] ++ List.replicate 3 (bears .library),
      window := .priority .two}
    (do
      let t ← replay book s [.act .two (.cast (r 1) []),.stackTriggers .one [.plain 0 []]]
      let sacrificed ← replay book t (passes .two)
      let exiled ← replay book t ([.act .two .pass,.act .one (.activate (r 2) 0 [.object (r 0)])] ++ passes .one ++ passes .one)
      return ((sacrificed.cards[0]?).map Card.place,(sacrificed.board.handCards .one).length,
        (exiled.cards[0]?).map Card.place,(exiled.board.handCards .one).length)) =
      some (some .graveyard,3,some .exile,0) := by decide +kernel

private def savedCostChoices : Option Bool := do
  let m ← Play.prepareCast? book start .one (r 0) [] .ordinary selected
  let stacked ← play? book start m
  let loaded ← (XMage.decodeState (Lean.toJson stacked)).toOption
  let old : Lean.Json := Lean.Json.mkObj [("ifPaysMana",Lean.Json.mkObj [
    ("who",Lean.toJson (SinglePlayer.controller : SinglePlayer [])),("cost",Lean.toJson ({} : Cost)),
    ("ifPaid",Lean.toJson (Instruction.nothing : Instruction [])),("ifDeclined",Lean.toJson (Instruction.nothing : Instruction []))])]
  let nested := Lean.Json.mkObj [("sequence", Lean.Json.mkObj [("first",old),("second",old)])]
  let decoded ← (Lean.fromJson? (α := Instruction []) nested).toOption
  let op : Instruction [] := .ifPaysMana .controller {} .nothing .nothing
  return loaded == stacked && decoded == .sequence op op

#guard savedCostChoices == some true

private def paymentSnapshots : Option Bool := do
  let fixed : ResourceCost := {mana.generic := 1, life := 2}
  let oldCost := Lean.Json.mkObj [("resources", Lean.Json.mkObj [("price", Lean.toJson fixed)])]
  let raw ← (Lean.fromJson? (α := ResolutionCost []) oldCost).toOption
  let bound ← (Lean.fromJson? (α := BoundCost) oldCost).toOption
  let oldMove := Lean.Json.mkObj [("answerCost", Lean.Json.mkObj [
    ("actor", Lean.toJson Player.one), ("payment", Lean.toJson (some ({} : Payment)))])]
  let move ← (Lean.fromJson? (α := Move) oldMove).toOption
  let oldSpecial := Lean.Json.mkObj [("fromAbility", Lean.Json.mkObj [
    ("source", Lean.toJson (r 0)), ("index", Lean.toJson (0 : Nat))])]
  let special ← (Lean.fromJson? (α := SpecialAction) oldSpecial).toOption
  let price : ResourcePrice := {mana.symbols := [.variable, .phyrexian .blue]}
  let op : Instruction [] := .ifPaysCost .controller .optional (.resources price (.constant 3)) .nothing .nothing
  let spell := {free with abilities := [.text (.spell {instructions := [op]})]}
  let pending ← replay book {cards := [card spell (.stack .one)]} (passes .one)
  let loaded ← (XMage.roundTripState pending).toOption
  let answer := Move.answerCost .one (some {spent := List.replicate 3 green}) [.life]
  let loadedAnswer ← (Lean.fromJson? (α := Move) (Lean.toJson answer)).toOption
  return raw == .resources fixed && bound == .resources fixed &&
    move == .answerCost .one (some {}) && special == .fromAbility (r 0) 0 &&
    Play.decision loaded == .payCost .one .optional (.resources price 3) &&
    loaded == pending && loadedAnswer == answer

#guard paymentSnapshots == some true

end Qedh.Tests.Costs
