import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Artifacts
open Cards

set_option maxRecDepth 3500

private def r (slot : Nat) := Ref.mk slot 0
private def card (face : Face Text) (player := Player.one) : Card Text :=
  {printed := face, place := .battlefield player, owner := player}
private def host (s : State Text) := (s.cards[0]?).bind Card.attachedTo
private def pt (s : State Text) (ref : Ref) := (s.board.lookup ref).bind Object.powerToughness
private def resolve (s : State Text) := replay book s [.act .one .pass,.act .two .pass]
private def pair : State Text := {cards := [card ghostfireBlade,card alphaMyr], mana := ⟨[.colorless],[]⟩}

/-- Equip checks control on announcement and resolution. An existing attachment survives a control change. -/
theorem equip_and_control : (do
    let target := r 1
    let equip ← Play.prepareActivation? book pair .one (r 0) 1 [.object target]
    let stack ← play? book pair equip
    guard ((host stack).isNone && (stack.mana .one).isEmpty)
    let steal : Effect Text := {layer := .control,selector := .ref target,change := .setController .two,timestamp := 2}
    let failed ← resolve {stack with effects := [steal]}
    guard ((host failed).isNone && pt failed target == some ⟨2,1⟩)
    let done ← resolve stack
    let changed := {done with effects := [steal]}
    return host changed == some target && pt changed target == some ⟨4,3⟩ && (pending changed book).isEmpty &&
      (changed.board.lookup (r 0)).any (fun o => o.values.controller == some .one)) = some true := by decide

/-- Reattaching to the same host preserves the entire state, including timestamps. Moving to another host retimestamps. -/
theorem attach_and_relocate :
    let s := {pair with cards := pair.cards ++ [card {grizzlyBears with abilities := [.keyword .shroud]} .two,card forest]}
    let first := s.attachArtifact book (r 0) (.object (r 1))
    let moved := first.attachArtifact book (r 0) (.object (r 2))
    first.attachArtifact book (r 0) (.object (r 1)) = first ∧
      first.attachArtifact book (r 0) (.object (r 3)) = first ∧ first.attachArtifact book (r 0) (.player .one) = first ∧
      host moved = some (r 2) ∧ pt moved (r 1) = some ⟨2,1⟩ ∧ pt moved (r 2) = some ⟨4,4⟩ ∧
      ((moved.cards[0]?).map Card.attachmentTimestamp).getD 0 > ((first.cards[0]?).map Card.attachmentTimestamp).getD 0 ∧
      host (moved.moveToTop (r 2) .hand) = none := by decide

private def reconfigurer : Face Text :=
  {ghostfireBlade with
    types := [.artifact,.creature]
    stats := some ⟨2,2⟩
    abilities := [.attachmentActivation .reconfigure {}]}

theorem reconfigure_modes : (do
    let s : State Text := {cards := [card reconfigurer, card grizzlyBears]}
    let gear := r 0
    guard (!(isLegal book s .one (.activate gear 0 [] {} 1)) && !(isLegal book s .one (.activate gear 0 [.object gear])))
    let stack ← play? book s (.act .one (.activate gear 0 [.object (r 1)]))
    let attached ← resolve stack
    guard (host attached == some (r 1) && (pt attached gear).isNone && (pending attached book).isEmpty)
    let animate : Effect Text := {layer := .typeLine,selector := .ref gear,change := .typeLine [.addTypes [.creature]],timestamp := attached.nextEffectTimestamp}
    guard (pending {attached with effects := [animate]} book == [.unattach gear])
    let stack ← play? book attached (.act .one (.activate gear 0 [] {} 1))
    let free ← resolve stack
    return (host free,pt free gear)) = some (none,some ⟨2,2⟩) := by decide +kernel

private def vehicle : Face Text where
  name := "Vehicle"
  types := [.artifact]
  subtypes := [.classified .artifact "Vehicle"]
  stats := some ⟨4,4⟩
  abilities := [.crew 3]

theorem crew_payment_and_resolution : (do
    let s : State Text := {cards := [card vehicle,card grizzlyBears,card alphaMyr,card grizzlyBears .two],step := .beginCombat}
    let activate := fun refs => Action.activate (r 0) 0 [] {tappedForCost := refs}
    guard (![[], [r 1], [r 1,r 1], [r 1,r 3], [r 0,r 2]].any (fun refs => isLegal book s .one (activate refs)))
    let barred := {alphaMyr with abilities := [.text (.staticRules {prohibitions := [.crew true]})]}
    guard (!(isLegal book (s.edit (r 2) fun c => {c with printed := barred}) .one (activate [r 1,r 2])))
    let stack ← play? book s (.act .one (activate [r 1,r 2]))
    guard ((pt stack (r 0)).isNone && [r 1,r 2].all (fun ref => (stack.board.lookup ref).any (·.card.tapped)))
    let done ← resolve stack
    return (pt done (r 0),pt (finishCleanup done book) (r 0))) = some (some ⟨4,4⟩,none) := by decide

theorem indexed_attachments : (do
    let gear := {ghostfireBlade with abilities := [.attachmentActivation (.equip (.hasType .artifact)) {},
      .attachmentActivation (.equip .any) {}, .bearerGrants (.hasType .creature) (.text (.activated {} {}))]}
    let s : State Text := {cards := [card gear,card grizzlyBears,card alphaMyr]}
    let equip := fun i target => Action.activate (r 0) i [.object target]
    guard (!(isLegal book s .one (equip 0 (r 1))) && isLegal book s .one (equip 0 (r 2)) && isLegal book s .one (equip 1 (r 1)))
    let s := s.attachArtifact book (r 0) (.object (r 1))
    let theft : Effect Text := {layer := .control,selector := .ref (r 1),change := .setController .two,timestamp := 2}
    let s := {s with effects := [theft],window := .priority .two}
    let host ← s.board.lookup (r 1)
    guard (isLegal book s .two (.activate host.ref 0 []) && !(isLegal book s .two (equip 1 host.ref)))
    let castle := {gear with subtypes := [.classified .artifact "Fortification"], abilities := [.attachmentActivation .fortify {},.attachmentActivation .fortify {}]}
    let s : State Text := {cards := [card castle,card forest,card alphaMyr]}
    guard (!(isLegal book s .one (equip 0 (r 2))) && isLegal book s .one (equip 0 (r 1)))
    let stack ← play? book s (.act .one (equip 1 (r 1)))
    let done ← resolve stack
    let fort ← done.board.lookup (r 0)
    return ((fort.bearer? done.board .land).map Object.ref,(fort.bearer? done.board .creature).isNone)) =
      some (some (r 1),true) := by decide

theorem artifact_types : (do
    let s : State Text := {cards := [{card alphaMyr with place := .hand}],mana := ⟨[.colorless,.colorless],[]⟩}
    let artifactLand := {forest with types := [.artifact,.land],cost := some {}}
    let land := {s with cards := [{card artifactLand with place := .hand}]}
    guard (!isLegal book land .one (.cast (r 0) []) && isLegal book land .one (.playLand (r 0)))
    guard (!isLegal book {s with step := .beginCombat} .one (.cast (r 0) []))
    let cast ← Play.prepareCast? book s .one (r 0)
    let stack ← play? book s cast
    guard (stack.stack.map StackObject.id == [.spell ⟨0,1⟩])
    let entered ← resolve stack
    let myr ← entered.board.lookup ⟨0,2⟩
    return myr.zone == .battlefield && myr.values.controller == some .one &&
      [CardType.artifact,.creature].all (fun type => (ObjectFilter.hasType type).matches entered.board myr) &&
      alphaMyr.baseColors.isEmpty && forest.baseColors.isEmpty && !({alphaMyr with cost := grizzlyBears.cost}).baseColors.isEmpty) =
    some true := by decide

/-- An ability can still refer to the equipped creature between losing Equipment and the next SBA check. -/
theorem refer_after_subtype_loss : (do
    let attached := pair.attachArtifact book (r 0) (.object (r 1))
    let changed := attached.edit (r 0) fun c => {c with printed := {c.printed with subtypes := []}}
    let source ← changed.board.lookup (r 0)
    let myr ← source.bearer? changed.board .creature
    guard (!source.values.face.isEquipment && myr.ref == r 1 && pending changed book == [.unattach (r 0)])
    let stable ← play? book changed (.stateBased [])
    return (host stable,(stable.board.lookup (r 0)).map Object.zone)) = some (none,some .battlefield) := by decide

theorem redundant_attachment [DecidableEq α] (s : State α) (book : Rulebook α) (source : Ref)
    (gear : Object α) (target : AttachmentTarget) (asCreature : Bool)
    (found : s.board.lookup source = some gear) (same : gear.card.attachment.map (·.target) = some target) :
    s.attachArtifact book source target asCreature = s := by simp [State.attachArtifact, State.attachPermanent, found, same]

theorem equip_planeswalker : (do
    let blade := {ghostfireBlade with abilities := [.attachmentActivation (.equip .any true) {}]}
    let walker : Face Text := {name := "Planeswalker",types := [.planeswalker],startingLoyalty := 3}
    let s : State Text := {cards := [card blade,{card walker with counters := [.loyalty]},card alphaMyr]}
    guard (!(isLegal book s .one (.activate (r 0) 0 [.object (r 2)])))
    let stack ← play? book s (.act .one (.activate (r 0) 0 [.object (r 1)]))
    let attached ← resolve stack
    guard (host attached == some (r 1) && pending attached book == [.unattach (r 0)])
    let fixed ← play? book attached (.stateBased [])
    return (host fixed,(fixed.board.lookup (r 0)).map Object.zone)) = some (none,some .battlefield) := by decide

theorem crew_events : (do
    let tapsToCrew := Trigger.either (.taps .any) (.crews .any .thisObject)
    let watched := {vehicle with abilities := vehicle.abilities ++
      [.text (.triggered tapsToCrew {}), .text (.triggered (.becomesCrewed .thisObject) {})]}
    let s : State Text := {cards := [card watched,card grizzlyBears,card alphaMyr]}
    let crew := [r 1,r 2]
    let stack ← play? book s (.act .one (.activate (r 0) 0 [] {tappedForCost := crew}))
    let events := fun (st : State Text) => st.waiting.filterMap fun a => match a.origin with
      | .trigger _ event _ => some event | _ => none
    guard (events stack == crew.map (fun c => GameEvent.crews c (r 0)))
    let withTriggers ← play? book stack (.stackTriggers .one (stack.waiting.map fun a => .plain a.id []))
    let cleared ← resolve (← resolve withTriggers)
    let done ← resolve cleared
    return events done) = some [.becameCrewed (r 0) [r 1,r 2]] := by decide

#guard (do
  let attached := pair.attachArtifact book (r 0) (.object (r 1))
  let saved ← (Lean.fromJson? (α := State Text) (Lean.toJson attached)).toOption
  return saved == attached) == some true

end Qedh.Tests.Artifacts
