import QedhTests.XMage

namespace Qedh.Tests.PaidObjects
open Cards

private def source : Ref := ⟨0,0⟩
private def payer : Ref := ⟨1,0⟩
private def passes : List Move := [.act .one .pass,.act .two .pass]

private def position : Option (State Text) := do
  let giant ← XMage.catalog.find? (·.name == "Impelled Giant")
  let minotaur ← XMage.catalog.find? (·.name == "Hurloon Minotaur")
  return {
    cards := [{printed := giant, owner := .one, place := .battlefield .one},
      {printed := minotaur, owner := .one, place := .battlefield .one},
      {printed := giantGrowth, owner := .one, place := .hand},
      {printed := cloudshift, owner := .one, place := .hand}]
    mana := ⟨[.colored .green,.colored .white],[]⟩}

private def activate (s : State Text) (chosen : List Ref) :=
  play? book s (.act .one (.activate source 1 [] {tappedForCost := chosen}))

private def power (s : State Text) (r : Ref) := (s.board.lookup r).bind (·.stat? .power)

private def boost (s : State Text) := replay book s
  (.act .one (.cast ⟨2,0⟩ [.object payer]) {spent := [.colored .green]} :: passes)

private def blink (s : State Text) := replay book s
  (.act .one (.cast ⟨3,0⟩ [.object payer]) {spent := [.colored .white]} :: passes)

/-- CR 707.10. Changing the controller or targets of an ability copy preserves
the identity of every object named by the original cost or triggering event. -/
theorem copy_keeps_mention (s : State α) (a : AbilityInstance α) (controller : Player)
    (targets : List Target) (which : AbilityMention) :
    ((s.putAbilityCopy a controller targets).stackAbilities.head?).bind (fun e => which.ref? e.ability) =
      which.ref? a := by
  simp only [State.putAbilityCopy, State.watchAbility, State.watchDurations]
  split <;> cases which <;> rfl

/-- Start with the upstream Impelled Giant position and vary response timing.
A pump spell before resolution changes X. The same spell afterwards leaves X fixed. -/
theorem samples_during_resolution : (do
    let initial ← position
    let announced ← activate initial [payer]
    let boosted ← boost announced
    let late ← replay book boosted passes
    let early ← replay book announced passes >>= boost
    return (power late source,power early source,power late payer,power early payer)) =
      some (some 8,some 5,some 5,some 5) := by decide +kernel

/-- The old Minotaur was 5/6 immediately before leaving. Its successor is
2/3. The original ability uses the departing power, including after serialization. -/
private def departed : Option (State Text) := do
  let initial ← position
  let announced ← activate initial [payer]
  boost announced >>= blink

theorem departure_keeps_paid_generation : (do
    let s ← departed
    let origin ← s.stack.head?
    let op : ObjectOperand [] := .mentioned (.tappedForCost 0)
    let env : TargetBindings [] := ⟨[],rfl⟩
    let after ← replay book s passes
    return ((op.live? s origin env).isNone, (op.information? s origin env).bind (·.stat? .power),
      power s payer.next.next,power after source)) = some (true,some 5,some 2,some 8) := by decide +kernel

#guard (do
  let s ← departed
  let restored ← (XMage.roundTripState s).toOption
  let result ← replay book restored passes
  return s == restored && power result source == some 8) == some true

/-- A one-object tap cost checks count, source exclusion, untapped status and
color. It imposes no power threshold, even for a creature with negative power.
The resulting +X uses zero in that case, as in the CR 107.1b Colossus example. -/
theorem payment_and_negative_magnitude : (do
    let initial ← position
    let legal := fun (s : State Text) refs => (activate s refs).isSome
    let negative := initial.edit payer fun c => {c with printed := {c.printed with stats := some ⟨-2,3⟩}}
    let wrongColor := initial.edit payer fun c => {c with printed := {c.printed with colors := [.green], cost := none}}
    let after ← activate negative [payer] >>= (replay book · passes)
    return ([legal initial [],legal initial [source],legal initial [payer,payer],
      legal (initial.edit payer fun c => {c with tapped := true}) [payer],legal wrongColor [payer]],
      power after source)) = some ([false,false,false,false,false],some 3) := by decide +kernel

/-- The CR 608.2k Wall of Tears example. Its opponent stops being a creature
in response to the block trigger. The delayed return still finds that permanent. -/
theorem rulebook_blocking_example : (do
    let opponent : Face Text := {grizzlyBears with types := [.artifact,.creature], abilities := [
      .text (.activated {} {instructions := [.untilEndOfTurn .source (.typeLine [.removeTypes [.creature]])]})]}
    let wall : Face Text := {grizzlyBears with stats := some ⟨0,4⟩, abilities := [.keyword .defender,
      .text (.triggered (.blocking {kinds := [.blocksCreature], creature := .thisObject})
        {instructions := [.withSelection (.one .blockingPartner) .all
          (.delay (.begins .everyone (.step .endCombat)) .once [] (.returnToHand (.bound .boundObjects)))]})]}
    let initial : State Text := {
      cards := [{printed := opponent, owner := .one, place := .battlefield .one, controlledSinceTurnBegan := some .one},
        {printed := wall, owner := .two, place := .battlefield .two}]
      step := .attackers, window := .turnAction}
    let stacked ← replay book initial ([.act .one (.attack [source])] ++ passes ++
      [.act .two (.block [⟨payer,source⟩]),.stackTriggers .two [.plain 0 []]])
    let changed ← replay book stacked (.act .one (.activate source 0 []) :: passes)
    guard ((changed.board.lookup source).any fun o => !o.values.face.types.contains .creature)
    let final := (Play.advance book changed (.quiet ⟨initial.turn,.postcombatMain⟩) .decline).state
    return (final.step,(← final.cards[0]?).place,(← final.cards[1]?).place)) =
      some (.postcombatMain,.hand,.battlefield .two) := by decide +kernel

-- Older saved activations and effects decode to the same declarative forms.
#guard (do
  let slot : ObjectOperand [] := .enchantingAura .eventSubject
  let nested := Lean.Json.mkObj [("enchantingAura", Lean.Json.mkObj [("original", .str "eventSubject")])]
  let legacyTap := Lean.Json.mkObj [("objects",Lean.toJson (ObjectFilter.hasType .creature)),
    ("minimumPower",Lean.toJson 3),("otherThanSource",Lean.toJson true)]
  let legacyEffect := Lean.Json.mkObj [("continuousEffect",Lean.Json.mkObj [
    ("objects",Lean.toJson (ObjectSelection.source (slots := []))),
    ("change",Lean.toJson (TemporaryChange.stats ⟨2,0⟩)),("additional",.arr #[]),
    ("duration",Lean.toJson Duration.untilEndOfTurn)])]
  let read ← (Lean.fromJson? (α := ObjectOperand []) nested).toOption
  let tap ← (Lean.fromJson? (α := TapGroupCost) legacyTap).toOption
  let effect ← (Lean.fromJson? (α := Instruction []) legacyEffect).toOption
  return read == slot && tap.count == {} && tap.minimumPower == some 3 &&
    effect == .untilEndOfTurn .source (.stats ⟨2,0⟩)) == some true

end Qedh.Tests.PaidObjects
