import Qedh

namespace Qedh.Tests.FirstChapter
open Cards

private def forests (n : Nat) := List.replicate n forest
private def bears (n : Nat) := List.replicate n grizzlyBears
private def plain (n : Nat) : RegisteredDeck Text := ⟨forests n, []⟩
private def sameName := { grizzlyBears with name := "Alternate printing", interchangeableName := some grizzlyBears.name }

theorem constructed_limits :
    ConstructedRegistration ⟨forests 56 ++ bears 4, forests 15⟩ ∧
    ¬ ConstructedRegistration ⟨forests 56 ++ bears 4, [sameName]⟩ ∧
    ¬ ConstructedRegistration ⟨forests 60, forests 16⟩ ∧
    ¬ ConstructedRegistration ⟨forests 59, forests 15⟩ := by decide

theorem deck_text_exception :
    Constructed (List.replicate 60 ({grizzlyBears with abilities := [.deckLimit .unlimited]} : Face Text)) ∧
    ¬ Constructed (forests 54 ++ List.replicate 6 {grizzlyBears with abilities := [.deckLimit (.atMost 5)]}) := by decide

theorem limited_pool :
    (RegisteredDeck.mk (bears 40) [forest]).Valid (.limited (forest :: bears 40)) ∧
    ¬ (plain 39).Valid (.limited (forests 39)) ∧
    ¬ (RegisteredDeck.mk (bears 40) [forest]).Valid (.limited (bears 40)) := by decide

theorem sideboard_exchange :
    CanSideboard .constructed ⟨forests 60, [grizzlyBears]⟩ ⟨grizzlyBears :: forests 59, [forest]⟩ ∧
    ¬ CanSideboard .constructed (plain 60) ⟨grizzlyBears :: forests 59, []⟩ := by decide

theorem limited_teams :
    (SharedRegistration.mk ⟨forests 40, bears 40⟩ [giantGrowth]).Valid (giantGrowth :: forests 40 ++ bears 40) ∧
    ¬ TeamCanSideboard [⟨forests 40, [forest]⟩, ⟨bears 40, [grizzlyBears]⟩]
        [⟨forests 40, [grizzlyBears]⟩, ⟨bears 40, [forest]⟩] (forests 41 ++ bears 41) := by decide

private def square : Seating Nat := ⟨⟨0, some 0⟩, ⟨1, some 1⟩, [⟨2, some 0⟩, ⟨3, some 1⟩], by decide⟩

theorem seats_and_choices :
    square.multiplayer ∧ square.apnap 2 = [2,3,0,1] ∧ square.apnap 99 = [] ∧
    square.teammates 2 = [0] ∧ square.yourTeam 2 = [0,2] ∧ square.opponents 2 = [1,3] ∧
    square.nextChooser? 2 [1,3] = some 3 ∧ square.nextChooser? 2 [1,3,2] = some 2 := by decide

private def registration : PerPlayer (RegisteredDeck Text) := .both ⟨forests 40, [grizzlyBears]⟩
private def format : MatchFormat Text := .limited (.both (grizzlyBears :: forests 40))
private def initial : OpeningRound := ⟨List.range 40, []⟩
private def openers := PerPlayer.both [initial]
private def series : DuelMatch Text := {format, decks := registration, firstChooser := .two, tournament := true}
private def afterGame (m : DuelMatch Text) (first : Player) (result : Outcome) := do
  let g ← m.beginGame? m.chooser first registration openers
  let g ← match result with
    | .draw => g.adjudicate? (.intentionalDraw (.both true))
    | .winner p => do
      let s ← play? book g.state (.concede p.opponent)
      pure {g with state := s}
  g.finish?

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem match_sequence : (do
    let g ← series.beginGame? .two .one registration openers
    guard (g.state.active == .one && g.state.cards.length == 80 && g.finish?.isNone)
    guard ((series.beginGame? .one .two registration openers).isNone)
    let m ← afterGame series .one (.winner .two)
    guard (m.chooser == .one)
    let m ← afterGame m .two .draw
    guard (m.chooser == .one && m.winner?.isNone)
    let m ← afterGame m .one (.winner .two)
    guard (m.winner? == some .two && (m.beginGame? .one .one registration openers).isNone)
    return true) = some true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem mulligan_sequence : (do
    let s ← Mulligans.begin? .two (.both 40) (.both initial) (.both (.brawl false))
    guard ((s.step? (.declare .one .keep)).isNone)
    let s ← s.step? (.declare .two .mulligan)
    guard ((s.step? (.redraw [(.two, initial)])).isNone)
    let s ← s.step? (.declare .one .keep)
    let s ← s.step? (.redraw [(.two, initial)])
    guard (s.nextPlayer? == some .two && (s.step? (.declare .one .mulligan)).isNone)
    let s ← s.step? (.declare .two .mulligan)
    guard ((s.step? (.redraw [(.two, initial)])).isNone)
    let s ← s.step? (.redraw [(.two, {initial with bottom := [5]})])
    let s ← s.step? (.declare .two .keep)
    let g ← s.startGame? format registration
    guard (g.life .two == 25 && (g.board.inZone (.hand .two)).length == 6 &&
      (g.board.inZone (.library .two)).getLast?.any (·.ref.slot == 45))
    return true) = some true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem match_opening_life : (do
    let rules ← OpeningRules.forDuel? (.vanguard [(.two,4),(.one,-3)])
    let m := {series with openingRules := rules}
    let next ← afterGame m .one (.winner .one)
    let g ← next.beginGame? .two .two registration openers
    return g.state.life) = some ⟨17,24⟩ := by decide

theorem opening_modifiers :
    (OpeningRules.vanguard (-3) 1).life = 17 ∧ (OpeningRules.vanguard (-3) 1).handSize = 8 ∧
    (OpeningRules.brawl true).life = 30 := by decide

private def source (ops : List (Instruction [])) : Face Text :=
  { name := "Resolution witness", types := [.sorcery], abilities := [.text (.spell {instructions := ops})] }

private def resolve (ops : List (Instruction [])) : Option (State Text) := do
  let s : State Text := {cards := [{ printed := source ops, owner := .one, place := .stack .one [] }]}
  let next ← play? book s (.act .one .pass)
  play? book next (.act .two .pass)

theorem terminal_resolution :
    (resolve [.winGame .controller, .drawCards .controller 1]).any (fun s =>
      s.outcome == some (.winner .one) && !s.failedDraw .one && (play? book s (.concede .one)).isNone) ∧
    (resolve [.loseGame .eachPlayer]).any (fun s => s.outcome == some .draw) ∧
    (resolve [.drawGame, .givePlayerCounters .eachPlayer .poison 1]).any (fun s =>
      s.outcome == some .draw && (s.playerCounters .one).isEmpty) := by decide

private def bothPoison (n : Nat) : State Text := {cards := [], playerCounters := .both (List.replicate n .poison)}

theorem poison_checkpoint :
    pending (bothPoison 9) = [] ∧ pending (bothPoison 10) = [.lose .one, .lose .two] ∧
    (stateBasedRound (bothPoison 10) []).any (fun s => s.outcome == some .draw) ∧
    (stateBasedRound {bothPoison 10 with window := .resolving} []).isNone := by decide

theorem characteristic_colors :
    Color.classify [] = .colorless ∧ Color.classify [.red,.red] = .monocolored ∧
    Color.classify [.green,.red,.green] = .multicolored ∧
    ({ name := "R", types := [], cost := some {exact := [.colored .red]} } : Face Text).baseColors = [.red] ∧
    ((Modification.addColors [.blue,.green]).apply ({face := forest, controller := none} : Values Text)).face.colors = [.blue,.green] ∧
    ((Modification.setColors []).apply {face := grizzlyBears, controller := none}).face.colors = [] := by decide

theorem produced_mana :
    (resolve [.addMana .controller [.colored .red, .colorless], .transferMana .controller .controller]).any
      (fun s => s.mana .one == [.colored .red, .colorless]) := by decide

private def damagePosition : State Text := { cards := [
  {printed := {grizzlyBears with abilities := [.keyword .lifelink, .keyword .infect, .keyword (.toxic 2),
    .keyword (.toxic 1)]}, owner := .one, place := .battlefield .one},
  {printed := grizzlyBears, owner := .two, place := .battlefield .two}] }

private def dealt (target : Target) (combat : Bool) : State Text :=
  dealDamage book damagePosition [⟨⟨0,0⟩, damagePosition.board.lookup ⟨0,0⟩, target, 2, combat⟩]

theorem damage_results :
    (dealt (.player .two) true).life = ⟨22,20⟩ ∧
    ((dealt (.player .two) true).playerCounters .two).count .poison = 5 ∧
    ((dealt (.player .two) false).playerCounters .two).count .poison = 2 ∧
    ((dealt (.object ⟨1,0⟩) true).cards[1]?).any (fun c => c.damage == 0 && c.counters.count .minusOne == 2) := by decide

theorem minimum_only (n : Nat) : Constructed (forests n) ↔ 60 ≤ n := by
  simp [Constructed, ConstructedRegistration, RegisteredDeck.cards, forests, copiesAllowed,
    RegisteredDeck.markingsReady, Face.markingValid, Face.colorsToCircle?, Face.mainDeckEligible, Face.typeLine,
    TypeLine.hasKindredCompanion, Face.copyLimit, Face.isBasicLand, forest, Oracle.Builtin.cardForest,
    Oracle.Builtin.cardForestEntry, Oracle.FaceEntry.draft, Oracle.FaceEntry.withTypeLine, Face.withTypeLine]

private def freeTable : Seating Nat := ⟨⟨1, none⟩, ⟨2, none⟩, [⟨3, none⟩], by decide⟩

theorem team_membership :
    freeTable.yourTeam 1 = [1] ∧ freeTable.opponents 1 = [2,3] ∧ duelSeating.yourTeam .two = [.two] ∧
    square.teammates 2 = [0] ∧ square.opponents 2 = [1,3] := by decide

theorem opening_draw (p : Player) :
    (advanceStep ({cards := [], active := p, turn := 1, step := .upkeep} : State Text)).step = .precombatMain ∧
    (advanceStep ({cards := [], active := p, turn := 2, step := .upkeep} : State Text)).failedDraw p := by
  cases p <;> decide

theorem concession (s : State Text) (p : Player) (live : s.outcome = none) :
    play? book s (.concede p) = some { s with outcome := some (.winner p.opponent) } := by simp [live]

theorem loss_checkpoint :
    pending ({cards := [], life := ⟨0,1⟩, failedDraw := ⟨false,true⟩} : State Text) = [.lose .one,.lose .two] ∧
    pending (bothPoison 9) = [] ∧ pending (bothPoison 10) = [.lose .one,.lose .two] := by decide

theorem all_colors (c : Color) : c ∈ Color.all ∧ Color.all.length = 5 ∧ Color.all.Nodup := by cases c <;> decide

theorem mana_types (m : Mana) :
    m ∈ Mana.colorless :: Color.all.map Mana.colored ∧ (Mana.colorless :: Color.all.map Mana.colored).length = 6 := by
  cases m with
  | colorless => decide
  | colored c => cases c <;> decide

private def lifeState : State Text := {
  cards := [{ printed := { grizzlyBears with abilities := [.text (.staticRules {
    lifeRestrictions := [(.controller,.gain), (.opponents,.pay)] })] }, owner := .one, place := .battlefield .one }]
  life := ⟨1,9⟩ }

theorem life_restrictions :
    exchangeLife book lifeState ⟨0,0⟩ .one .two = lifeState ∧
    (payLife? book lifeState .two 1).isNone ∧
    (payLife? book lifeState .one 1).any (fun s => s.life .one == 0) ∧
    (payLife? book lifeState .one 2).isNone ∧
    (payLife? book {lifeState with life := .both (-1)} .two 0).isSome := by decide

private def gainPosition : State Text := { cards := [
  { printed := {grizzlyBears with abilities := [.keyword .lifelink, .keyword .lifelink,
        .text (.triggered (.gainsLife .controller) {})]}, owner := .one, place := .battlefield .one },
  { printed := {grizzlyBears with abilities := [.keyword .lifelink]}, owner := .one, place := .battlefield .one }] }

private def hit (s : State Text) (slot n : Nat) (t : Target) : DamageEvent Text :=
  ⟨⟨slot,0⟩, s.board.lookup ⟨slot,0⟩, t, n, false⟩

theorem life_gain_events :
    let s := gainPosition
    let st := dealDamage book s [hit s 0 1 (.object ⟨1,0⟩), hit s 0 2 (.player .two),
      hit s 1 2 (.player .two), hit s 1 0 (.player .two)]
    st.life = ⟨25,16⟩ ∧ (st.waiting.map AbilityInstance.origin) =
      [.trigger (.gainsLife .controller) (.gainedLife .one 3 ⟨0,0⟩),
       .trigger (.gainsLife .controller) (.gainedLife .one 2 ⟨1,0⟩)] := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem tournament_decisions : (do
    let g ← series.beginGame? .two .one registration openers
    guard ((g.adjudicate? (.intentionalDraw ⟨true,false⟩)).isNone)
    guard (({g with series.tournament := false}.adjudicate? (.gameLoss .two)).isNone)
    let g ← g.adjudicate? (.gameLoss .two)
    guard (g.state.outcome == some (.winner .one) && (g.adjudicate? (.gameLoss .one)).isNone)
    return true) = some true := by decide

private def openingFace : Face Text := { grizzlyBears with abilities := [.opening .reveal, .opening .beginOnBattlefield] }

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem opening_actions : (do
    let deck : RegisteredDeck Text := ⟨openingFace :: forests 39, []⟩
    let decks := PerPlayer.both deck
    let g ← prepareRegisteredGame .two (.limited (.both deck.cards)) decks openers
    guard (g.beginTurn?.isNone && (g.step? book (.useCard .one ⟨0,0⟩ .reveal)).isNone)
    let g ← g.step? book (.useCard .two ⟨40,0⟩ .reveal)
    guard (g.revealed == [⟨40,0⟩] && (g.step? book (.useCard .two ⟨40,0⟩ .reveal)).isNone)
    let g ← g.step? book (.useCard .two ⟨40,0⟩ .beginOnBattlefield)
    guard ((g.step? book (.useCard .two ⟨40,0⟩ .beginOnBattlefield)).isNone)
    let g ← g.step? book (.finish .two)
    let g ← g.step? book (.finish .one)
    let state ← g.beginTurn?
    guard (state.step == .upkeep && state.active == .two &&
      (state.board.lookup ⟨40,1⟩).any (·.zone == .battlefield))
    return true) = some true := by decide

theorem production_symbols :
    manaOutputs none = [[]] ∧ manaOutputs (some (.single (.generic 3))) = [List.replicate 3 .colorless] ∧
    manaOutputs (some .snow) = [[.colorless]] ∧ manaOutputs (some (.phyrexian .red)) = [[.colored .red]] ∧
    manaOutputs (some (.hybridPhyrexian .blue .black)) = [[.colored .blue],[.colored .black]] := by decide

private def hybrid := ManaSymbol.hybrid (.generic 2) (.unit (.colored .blue))

theorem mana_choice_sequence : (do
    let s ← resolve [.addManaSymbol .controller (some hybrid), .changeLife .controller 2,
      .addManaSymbol .controller (some hybrid), .changeLife .controller 3]
    guard (s.life .one == 20 && Play.decision s == .chooseMana .one [[.colorless,.colorless],[.colored .blue]])
    guard ((play? book s (.chooseMana .two [.colored .blue])).isNone &&
      (play? book s (.orderGraveyard .one [])).isNone && (play? book s (.chooseMana .one [.colored .red])).isNone)
    let s ← play? book s (.chooseMana .one [.colored .blue])
    guard (s.life .one == 22 && s.window == .resolving && s.mana .one == [.colored .blue])
    let s ← play? book s (.chooseMana .one [.colorless,.colorless])
    guard (s.life .one == 25 && s.mana .one == [.colorless,.colorless,.colored .blue] &&
      s.stack.isEmpty && s.resolutionPrompt.isNone && s.window == .priority .one)
    return true) = some true := by decide

private def atZone (face : Face Text) (place : Place) : State Text :=
  {cards := [{printed := face, owner := .one, place}]}

theorem zone_exclusions :
    let instant := atZone giantGrowth .hand
    let scheme := atZone { forest with types := [.scheme] } .command
    enterBattlefield book instant ⟨0,0⟩ .one = instant ∧
    scheme.moveToTop ⟨0,0⟩ .graveyard = scheme ∧
    ((scheme.moveToTop ⟨0,0⟩ .command).board.lookup ⟨0,1⟩).isSome := by decide

theorem zone_identity :
    let library := atZone forest .library
    let exiled := atZone forest .exile
    ((library.moveToTop ⟨0,0⟩ .library).board.lookup ⟨0,0⟩).isSome ∧
    ((exiled.moveToTop ⟨0,0⟩ .exile).board.lookup ⟨0,0⟩).isNone ∧
    ((exiled.moveToTop ⟨0,0⟩ .exile).board.lookup ⟨0,1⟩).isSome := by decide

theorem object_descriptions :
    let s : State Text := {cards := [
      {printed := grizzlyBears, owner := .one, place := .graveyard},
      {printed := grizzlyBears, owner := .one, place := .battlefield .two, kind := .token}]}
    let selected := fun d => (s.board.filter ((ObjectDescription.select d (.hasType .creature)).matches s.board)).map Object.ref
    selected .permanent = [⟨1,0⟩] ∧ selected (.cardIn .battlefield) = [] ∧
    selected (.cardIn (.graveyard .one)) = [⟨0,0⟩] ∧ selected .spell = [] ∧ selected (.source ⟨0,1⟩) = [] ∧
    s.board.map Object.controllerOrOwner = [.one,.two] := by decide

theorem permanent_types :
    forest.isPermanentCard ∧ !forest.isPermanentSpell ∧ grizzlyBears.isPermanentSpell ∧
    !giantGrowth.isPermanentCard ∧ !({forest with types := [.kindred]}).isPermanentCard ∧
    ({forest with types := [.kindred,.enchantment]}).isPermanentSpell := by decide

theorem integer_expressions :
    let value := NumberExpr.add (.constant (-8)) (.constant 3)
    (resolve [.addManaAmount .controller .colorless (.multiply (.constant (-1)) (.divide value 2 .down))]).any
      (fun s => (s.mana .one).length == 3) ∧
    (resolve [.addManaAmount .controller .colorless (.multiply (.constant (-1)) (.divide value 2 .up))]).any
      (fun s => (s.mana .one).length == 2) ∧
    (resolve [.addManaAmount .controller .colorless .eventAmount,
              .addManaAmount .controller .colorless (.divide (.constant 8) 0 .up),
              .addManaAmount .controller .colorless value]).any (fun s => (s.mana .one).isEmpty) := by decide

-- CR 107.2. The target slot exists, but its rechecked value is unavailable.
example (s : State α) (origin : StackObject α) :
    (NumberExpr.lifeTotal (slots := [.player]) (.target (.atIndex 0))).eval s origin ⟨[.single none], rfl⟩ = 0 := rfl

private def symbolState (cost : ActivationCost) (tapped : Bool) : State Text :=
  {cards := [{ printed := {grizzlyBears with abilities := [.text (.activated cost {}), .tapForMana .colorless]},
               owner := .one, place := .battlefield .one, tapped, controlledSinceTurnBegan := some .one }]}

private def activate := Action.activate ⟨0,0⟩ 0 []

theorem payment_symbols :
    let price : ActivationCost := {untapSource := true, spendCounters := [.ticket,.energy,.energy]}
    let ready := { symbolState price true with playerCounters := ⟨[.energy,.ticket,.energy,.poison],[]⟩ }
    (play? book ready (.act .one activate)).any (fun s =>
      s.playerCounters .one == [.poison] && s.cards[0]?.any (!·.tapped) && s.stack.length == 1) ∧
    (play? book {ready with playerCounters := .both [.energy,.ticket]} (.act .one activate)).isNone ∧
    (play? book (symbolState {untapSource := true} false) (.act .one activate)).isNone ∧
    (play? book (symbolState {tapSource := true} true) (.act .one activate)).isNone := by decide

theorem untap_after_mana :
    let cost : ActivationCost := {untapSource := true, mana := {generic := 1}}
    let pay : Payment := {taps := [(⟨0,0⟩,.colorless)], spent := [.colorless]}
    (play? book (symbolState cost false) (.act .one activate pay)).any (fun s => s.cards[0]?.any (!·.tapped)) ∧
    (play? book (symbolState cost true) (.act .one activate pay)).isNone ∧
    (play? book {symbolState cost false with mana := .both [.colorless]}
      (.act .one activate {spent := [.colorless]})).isNone := by decide

theorem missing_recipient :
    dealDamage book gainPosition [hit gainPosition 0 3 (.object ⟨4,1⟩)] = gainPosition := by decide

theorem typeless_permanent :
    let s := atZone {forest with types := []} (.battlefield .one)
    (s.board.filter ((ObjectDescription.permanent.select .any).matches s.board)).map Object.ref = [⟨0,0⟩] := by decide

end Qedh.Tests.FirstChapter
