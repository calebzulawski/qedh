import QedhTests.XMage

namespace Qedh.Tests.Copies
open Cards

private def r (slot : Nat) (gen := 0) : Ref := ⟨slot, gen⟩
private def permanent (face : Face Text) (owner := Player.one) : Card Text :=
  {printed := face, place := .battlefield owner, owner}
private def spell (ops : AbilityBody) : Face Text :=
  { name := "Copy rule witness", types := [.instant], cost := some {}, abilities := [.text (.spell ops)] }
private def respond (face : Face Text) : Card Text := {printed := face, owner := .one, place := .hand}
private def original (face : Face Text) (ts : List Target := []) : Card Text :=
  { printed := face, owner := .two, place := .stack .two ts }
private def stackSlot := TargetSlot.object (.inZone .stack)
private def copier (retarget : Bool) := spell (AbilityBody.withTarget stackSlot fun s => [.copySpell s retarget])
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def castAndResolve (s : State Text) (card : Nat) (ts : List Target) :=
  replay book s (.act .one (.cast (r card) ts) :: passes)
private def watcher : Face Text := {forest with abilities := [
  .text (.triggered (.casts .everyone (.hasType .creature)) {}),
  .text (.triggered (.createsToken .everyone .any) {}),
  .text (.triggered (.enters .isToken) {})]}

theorem token_default_name (types : List Subtype) :
    (({subtypes := types} : TokenSpec).face (α := Text)).name =
      String.intercalate " " (types.map Subtype.englishName ++ ["Token"]) := rfl

theorem explicit_token_name (name : String) (spec : TokenSpec) :
    ({spec with name := some name}.face (α := Text)).name = name := rfl

theorem card_filter_iff (b : Board α) (o : Object α) :
    ObjectFilter.isCard.matches b o = true ↔ o.card.kind = .card := by simp [ObjectFilter.matches]

theorem legendary_token_text (name : String) (types : List Subtype) :
    let spec : TokenSpec := {name := name, subtypes := types, supertypes := [.legendary]}
    (spec.face (α := Text)).name = name ∧ (spec.face (α := Text)).supertypes = [.legendary] ∧
      (spec.face (α := Text)).subtypes = types := by exact ⟨rfl, rfl, rfl⟩

theorem nonexistent_token_copy (s : State Text) (original : Ref) (players : List Player) (n : Nat)
    (missing : s.copiableFace? original = none) :
    createTokenCopies book s players original n = s := by
  simp only [State.copiableFace?, Option.map_eq_none_iff] at missing
  simp [createTokenCopies, missing]

theorem forbidden_token_face (s : State Text) (f : Face Text) (ps : List Player) (n : Nat)
    (bad : f.types.any [CardType.instant, .sorcery].contains = true) :
    createTokenFaces book s ps f n = s := by simp [createTokenFaces, bad]

private def observations (s : State Text) := s.waiting.filterMap fun a =>
  match a.origin with | .trigger _ event _ => some event | _ => none

-- 112.1a/2, 608.3f, 707.10f. The stack copy has an independent owner and
-- controller, is never cast, and enters as a token without a creation event.
private def makeCreatureCopy := castAndResolve {
  cards := [original grizzlyBears, respond (copier false), permanent watcher]
  effects := [{ layer := .ptModify, timestamp := 1, selector := .ref (r 0), change := .addStats ⟨3,3⟩ }] }
  1 [.object (r 0)]

theorem permanent_spell_copy : (do
    let s ← makeCreatureCopy
    guard (s.stack.map StackObject.id == [.spell (r 3), .spell (r 0)] && s.waiting.isEmpty)
    let copy ← s.board.lookup (r 3)
    guard (copy.card.kind == .spellCopy && copy.card.owner == .one && copy.values.controller == some .one)
    guard (!ObjectFilter.isCard.matches s.board copy && copy.creatureStats == some ⟨2,2⟩)
    let next ← replay book s passes
    let token ← next.board.lookup (r 3 1)
    guard (token.card.kind == .token && token.values.face == copy.values.face && token.card.owner == .one)
    guard (observations next == [.enteredBattlefield (r 3 1)] && (pending next).isEmpty)
    return next.stack.map StackObject.id) = some [.spell (r 0)] := by decide

private def burner := spell (AbilityBody.withTarget .anyDamageTarget fun t => [.damageTarget t 3])
private def offered := castAndResolve {
  cards := [original burner [.player .one], respond (copier true)] } 1 [.object (r 0)]

theorem choose_copy_targets : (do
    let s ← offered
    guard (Play.decision s == .chooseCopyTargets .one (r 0) [.player .one] && s.stack.length == 2)
    guard ((play? book s (.chooseCopyTargets .two [.player .two])).isNone)
    guard ((play? book s (.chooseCopyTargets .one [])).isNone)
    guard ((play? book s (.chooseCopyTargets .one [.object (r 42)])).isNone)
    let next ← play? book s (.chooseCopyTargets .one [.player .two])
    guard (next.stack.map StackObject.targets == [[.player .two], [.player .one]])
    let hit ← replay book next passes
    guard (hit.life == ⟨20,17⟩ && pending hit == [.ceaseCopy (r 2 1)])
    guard ((play? book hit (.act .one .pass)).isNone)
    let done ← replay book hit (.stateBased [] :: passes)
    return (done.life, (done.board.lookup (r 2 1)).isNone)) = some (⟨17,17⟩, true) := by decide

-- The copy may keep a now-illegal target and fail its ordinary resolution check.
theorem unchanged_illegal_target : (do
    let s ← castAndResolve {cards := [original burner [.object (r 7)], respond (copier true)]} 1 [.object (r 0)]
    let copied ← play? book s (.chooseCopyTargets .one [.object (r 7)])
    let done ← replay book copied passes
    return (done.life, pending done)) = some (.both 20, [.ceaseCopy (r 2 1)]) := by decide

private def giveAbility := spell (AbilityBody.withTarget stackSlot fun s =>
  [.untilEndOfTurn (.target s) (.keyword .flying)])
theorem permanent_spell_effect : (do
    let s ← castAndResolve {cards := [original grizzlyBears, respond giveAbility]} 1 [.object (r 0)]
    let e ← s.effects.head?
    guard (e.selector == .ref (r 0))
    let next ← replay book s passes
    let o ← next.board.lookup (r 0 1)
    guard (o.values.face.keywords == [.flying] && next.effects == [{e with selector := .ref (r 0 1)}])
    let reset := finishCleanup next
    return ((reset.board.lookup (r 0 1)).map (·.values.face.keywords))) = some (some []) := by decide

private def castFromGrave (price : CastPrice) := spell (AbilityBody.withTarget (.object (.inZone (.graveyard .two)))
  fun card => [.offerCastCardCopy .controller card price, .changeLife .controller 1])
private def borrow (price : CastPrice) := castAndResolve {cards := [
    {printed := grizzlyBears, place := .graveyard, owner := .two}, respond (castFromGrave price), permanent watcher]}
    1 [.object (r 0)]

-- 707.12. Casting happens inside resolution. Once that instruction finishes,
-- the remaining instruction grants life before triggers are put on the stack.
theorem cast_card_copy : (do
    let s ← borrow .withoutManaCost
    guard (Play.decision s == .castCardCopy .one (r 3) .withoutManaCost)
    let card ← s.board.lookup (r 3)
    guard (card.zone == .graveyard .two && card.card.owner == .one && card.card.kind == .cardCopy)
    guard ((play? book s (.act .one .pass)).isNone && (play? book s (.castCardCopy .two (some []))).isNone)
    guard ((play? book s (.castCardCopy .one (some [.player .one]))).isNone)
    let declined ← play? book s (.castCardCopy .one none)
    guard (declined.life.one == 21 && declined.waiting.isEmpty && pending declined == [.ceaseCopy (r 3)])
    let next ← play? book s (.castCardCopy .one (some []))
    guard (next.life.one == 21 && observations next == [.spellCast .one (r 3 1) ⟨1,0⟩])
    guard (next.cards[3]?.bind Card.castRecord == some ⟨.one,.outsideSorceryTime,some (.graveyard .two)⟩)
    guard (next.stack.map StackObject.id == [.spell (r 3 1)])
    let stacked ← play? book next (.stackTriggers .one [.plain 0 []])
    let entered ← replay book stacked (passes ++ passes)
    return (observations entered, (entered.board.lookup (r 3 2)).map (·.card.kind))) =
    some ([.enteredBattlefield (r 3 2)], some .token) := by decide

theorem cast_copy_payment_and_prohibition : (do
    let s ← borrow .printed
    guard ((play? book s (.castCardCopy .one (some []))).isNone)
    let units := [Mana.colored .green, .colorless]
    let funded := {s with mana := s.mana.set .one units}
    let next ← play? book funded (.castCardCopy .one (some []) {spent := units})
    let prohibited := {funded with cards := funded.cards ++ [permanent drannithMagistrate .two]}
    return (next.mana.one, (play? book prohibited (.castCardCopy .one (some []) {spent := units})).isNone)) =
    some ([], true) := by decide

private def maker := spell (AbilityBody.withTarget creatureSlot fun c => [.createTokenCopy .controller c 2])
theorem copy_of_copy : (do
    let originalFace := {grizzlyBears with name := "A", stats := some ⟨5,6⟩}
    let s : State Text := {
      cards := [permanent forest .two, respond maker, permanent watcher]
      effects := [{ layer := .copy, timestamp := 1, selector := .ref (r 0), change := .copyFace originalFace },
                  { layer := .ability, timestamp := 2, selector := .ref (r 0), change := .grantKeyword .flying }]}
    let s := s.edit (r 0) (fun c => {c with counters := [.plusOne], tapped := true, damage := 1})
    let next ← castAndResolve s 1 [.object (r 0)]
    let copied ← next.board.lookup (r 3)
    guard (copied.values.face == originalFace && copied.card.counters.isEmpty && !copied.card.tapped && copied.card.damage == 0)
    guard (copied.card.owner == .one && copied.values.controller == some .one && !ObjectFilter.isCard.matches next.board copied)
    return observations next) = some [.enteredBattlefield (r 3), .enteredBattlefield (r 4),
      .tokenCreated .one (r 3), .tokenCreated .one (r 4)] := by decide

theorem owner_and_controller_at_cast (f : Face Text) (p : Player) (ts : List Target) :
    let c : Card Text := {printed := f, owner := p.opponent, place := .stack p ts}
    c.owner = p.opponent ∧ (c.baseObject 0).values.controller = some p := ⟨rfl, rfl⟩

theorem copy_sba_iff (b : Board α) (o : Object α) :
    copyOutsideZone.candidate b o = some (.ceaseCopy o.ref) ↔
      (o.card.kind = .spellCopy ∧ o.zone ≠ .stack) ∨
      (o.card.kind = .cardCopy ∧ o.zone ≠ .stack ∧ o.zone ≠ .battlefield ∧ o.preparedSource? b = none) := by
  cases hk : o.card.kind <;> cases hz : o.zone <;>
    simp [copyOutsideZone, ObjectSBARule.candidate, ObjectFilter.matches, hk, hz]

private def forbidding (rule : EntryRestriction) : Face Text :=
  {forest with abilities := [.text (.staticRules {prohibitions := [.enter rule]})]}

theorem entry_prohibitions : (do
    let tokenMaker := spell {instructions := [.createTokens .eachPlayer {subtypes := [.named "Elf"], stats := some ⟨1,1⟩} 2]}
    let s := {cards := [respond tokenMaker, permanent (forbidding {entrant := .isToken, controllers := .opponents}),
      permanent watcher] : State Text}
    let made ← castAndResolve s 0 []
    guard (made.cards.length == 5 && (made.cards.drop 3).all (fun c => c.owner == .one && c.printed.name == "Elf Token"))
    let blocked : State Text := {cards := [original grizzlyBears,
      permanent (forbidding {entrant := .hasType .creature, origin := some (.inZone .stack)})]}
    let done ← replay book blocked passes
    let c ← done.board.lookup (r 0 1)
    let noLands : State Text := {cards := [respond forest, permanent (forbidding {entrant := .hasType .land})]}
    return (c.zone, isLegal book noLands .one (.playLand (r 0)))) = some (.graveyard .two, false) := by decide

theorem frozen_copy_effect : (do
    let copyFace := spell (AbilityBody.withTargets [creatureSlot,creatureSlot] fun one two =>
      [.becomeCopy (.target one) two .untilEndOfTurn])
    let elf := {grizzlyBears with name := "Elf", stats := some ⟨1,1⟩}
    let s : State Text := {cards := [permanent grizzlyBears, permanent elf, respond copyFace]}
    let next ← castAndResolve s 2 [.object (r 0), .object (r 1)]
    let gone := next.moveToTop (r 1) .exile
    let copy ← gone.copiableFace? (r 0)
    let restored ← (finishCleanup gone).copiableFace? (r 0)
    return (copy.name, restored.name, (gone.board.lookup (r 0)).map Object.ref)) =
      some ("Elf", "Grizzly Bears", some (r 0)) := by decide +kernel

theorem named_tokens : (do
    let make := spell {instructions := [
      .createNamedTokens .controller (.predefined .walker) 1,
      .createNamedTokens .controller (.predefined .heartwood) 1,
      .createNamedTokens .controller (.oracleCard "Grizzly Bears") 1]}
    let rules := {book with oracleCards := [grizzlyBears]}
    let s ← replay rules {cards := [respond make]} (.act .one (.cast (r 0) []) :: passes)
    let walker ← s.board.lookup (r 1)
    let heart ← s.board.lookup (r 2)
    let bears ← s.board.lookup (r 3)
    let mana := fun color => Move.act .one (.tapForMana (r 2) (.colored color))
    guard (walker.values.face.name == "Walker" && walker.values.face.subtypes == [.named "Zombie"] &&
      walker.values.face.colors == [.black] && walker.creatureStats == some ⟨2,2⟩)
    guard (heart.values.face.name == "Heartwood Token" && heart.values.face.types == [.artifact] &&
      heart.values.face.subtypes == [.named "Heartwood"] && heart.values.face.colors == [.red,.green] &&
      heart.values.face.abilities == [.tapForMana (.colored .red) [.colored .green]])
    guard ((play? book s (mana .white)).isNone && (play? book s (mana .red)).isSome)
    let tapped ← play? book s (mana .green)
    return (bears.values.face == grizzlyBears && bears.card.isToken && (play? book tapped (mana .red)).isNone)) =
    some true := by decide

theorem departed_token_stays (s : State α) (r : Ref) (c : Card α) (dest : Place)
    (found : s.cards[r.slot]? = some c) (token : c.isToken = true)
    (departed : c.place.zone c.owner ≠ .battlefield) :
    s.moveToTop r dest = s := by simp [State.moveToTop, State.moveDestination?, found, token, departed]

theorem token_sba_iff (b : Board α) (o : Object α) :
    tokenOutsideBattlefield.candidate b o = some (.ceaseToken o.ref) ↔
      o.card.kind = .token ∧ o.zone ≠ .battlefield := by
  cases hk : o.card.kind <;> cases hz : o.zone <;>
    simp [tokenOutsideBattlefield, ObjectSBARule.candidate, ObjectFilter.matches, Card.isToken, hk, hz]

/-- Pinned CR 111.4, worked examples 1–3. Project each example to its
creating instruction and the characteristics identified in the example. -/
theorem cr111_4_worked_examples :
    let initial : State Text := {cards := []}
    let dwarves := createTokens book initial [.one] {
      subtypes := [.named "Dwarf", .named "Berserker"]
      colors := [.red], stats := some ⟨2,1⟩} 2
    let boo := createTokens book initial [.one] {
      name := "Boo", supertypes := [.legendary]
      subtypes := [.named "Hamster"], colors := [.red], stats := some ⟨1,1⟩, keywords := [.trample,.haste]} 1
    let dissenter := Oracle.Builtin.cardDoomedDissenter
    let image := createTokenCopies book {cards := [permanent dissenter]} [.two] (r 0) 1
    dwarves.cards.map (·.printed.name) = ["Dwarf Berserker Token", "Dwarf Berserker Token"] ∧
      dwarves.cards.all (fun c => c.printed.subtypes == [.named "Dwarf", .named "Berserker"]) ∧
      boo.cards.map (fun c => (c.printed.name, c.printed.subtypes)) = [("Boo", [.named "Hamster"])] ∧
      image.cards[1]?.map Card.printed = some dissenter := by decide

#guard offered.any fun s => (XMage.decodeState (Lean.toJson s)).toOption == some s
#guard (borrow .printed).any fun s => (XMage.decodeState (Lean.toJson s)).toOption == some s
#guard (XMage.decodeState (json% {cards: [{printed: "Grizzly Bears", owner: "one",
  place: {battlefield: {controller: "one"}}, isToken: true}]})).toOption.any (fun s => s.cards.head?.any (·.isToken))

end Qedh.Tests.Copies
