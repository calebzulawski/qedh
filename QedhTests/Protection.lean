import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Protection
open Cards

private def ref (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def field (face : Face Text) (owner := Player.one) : Card Text :=
  {printed := face, owner, place := .battlefield owner}
private def red : ProtectionQuality := .characteristic (.hasColor .red)
private def guardBearer (q : ProtectionQuality) : Face Text :=
  {grizzlyBears with abilities := [.keyword (.protection q)]}
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def bolt : Face Text :=
  {name := "Red damage spell", types := [.instant], colors := [.red], cost := some {exact := [.colored .red]},
    abilities := [.text (.spell (AbilityBody.withTarget .anyDamageTarget fun target => [.damageTarget target 3]))]}

/-- CR 702.16b. Both players' spells and abilities use the same restrictions.
A spell that was legal to announce can lose its only target. -/
theorem spell_targets_rechecked : (do
    let victim := Target.object (ref 1)
    let initial : State Text := {
      cards := [{printed := bolt,owner := .one,place := .hand},field grizzlyBears .two]
      mana := ⟨[.colored .red],[]⟩}
    let grant := fun (s : State Text) => s.edit (ref 1) fun c => {c with printed := guardBearer red}
    guard (!isLegal book (grant initial) .one (.cast (ref 0) [victim]))
    let proposed ← play? book initial (.act .one (.cast (ref 0) [victim]) {spent := [.colored .red]})
    let done ← replay book (grant proposed) passes
    return (done.cards[1]?).any (fun card => card.place == .battlefield .two && card.damage == 0) &&
      (done.cards[0]?).any (·.place == .graveyard)) = some true := by decide +kernel

private def redSource : Face Text :=
  {grizzlyBears with colors := [.red], abilities := [.text (.activated {}
    (AbilityBody.withTarget creatureSlot fun target => [.destroyTarget target]))]}

/-- CR 113.7a, 702.16b/k. Check the incoming ability's source through its
last known characteristics and its controller through the actual stack entry. -/
theorem ability_targets_use_last_known_source : (do
    let victim := Target.object (ref 1)
    let initial : State Text := {cards := [field redSource, field grizzlyBears .two]}
    let activated ← play? book initial (.act .one (.activate (ref 0) 0 [victim]))
    let departed := recordCardDepartures book activated (activated.moveToTop (ref 0) .graveyard) [ref 0]
    let original ← departed.stackAbilities.head?
    guard (original.ability.lastKnownSource.any (·.values.face.colors.contains .red))
    let altered := fun q => departed.edit (ref 1) fun c => {c with printed := guardBearer q}
    let copied := fun q => (altered q).putAbilityCopy original.ability .two [victim]
    let byColor := (altered red).targetContext
    let byPlayer := (altered (.fromPlayer .one)).targetContext
    let byCopy := (copied (.fromPlayer .one)).targetContext
    let finished ← replay book (altered red) passes
    return !creatureSlot.accepts byColor (.ability 0) victim &&
      !creatureSlot.accepts byPlayer (.ability 0) victim &&
      creatureSlot.accepts byCopy (.ability 1) victim &&
      (finished.cards[1]?).any (·.place == .battlefield .two)) = some true := by decide +kernel

/-- CR 702.16e/m, 616.2. A redirected packet sees protection at the new
recipient. Two instances of the same quality require no order choice. -/
theorem redirection_rechecks_protection : (do
    let recipient := Target.object (ref 1)
    let redirection : ActiveDamageRule := {
      origin := ref 0, controller := .two, duration := .untilEndOfTurn,
      rule := ⟨.redirect (.fixed recipient) (some 2),{recipient := .player .controller}⟩}
    let guardFace := {grizzlyBears with abilities := List.replicate 2 (.keyword (.protection red))}
    let initial : State Text := {cards := [field redSource,field guardFace .two], damageRules := [redirection]}
    let packet : DamageEvent Text := ⟨ref 0,initial.board.lookup (ref 0),.player .two,3,true⟩
    let done := dealDamage book initial [packet]
    return done.damageChoice.isNone && done.life.two == 19 && (done.cards[1]?).any (·.damage == 0)) =
      some true := by decide +kernel

/-- CR 702.16g–i. Two qualities a single source satisfies are two
prevention effects. The first one chosen consumes the proposed damage. -/
theorem each_quality_is_separate : (do
    let artifact := ProtectionQuality.characteristic (.hasType .artifact)
    let redArtifact := {redSource with types := [.artifact,.creature]}
    let guardFace := {grizzlyBears with abilities := Ability.protectionFromEach [red,artifact]}
    let s : State Text := {cards := [field guardFace,field redArtifact .two]}
    let packet : DamageEvent Text := ⟨ref 1,s.board.lookup (ref 1),.object (ref 0),1,false⟩
    let waiting := dealDamage book s [packet]
    let work ← waiting.damageChoice
    let (p,options) ← work.offer? waiting.active
    let first := DamageSelection.mk (.staticRule ⟨ref 0,0,0⟩) (some 0)
    let second := DamageSelection.mk (.staticRule ⟨ref 0,1,1⟩) (some 0)
    guard (p == .one && options.map (·.selection) == [first,second])
    let resolved ← play? book waiting (.chooseDamageReplacement .one second)
    return resolved.damageChoice.isNone && (resolved.cards[0]?).any (·.damage == 0)) =
      some true := by decide +kernel

/-- CR 702.16e/f and 615.12. Protection restricts the declaration of blockers.
When a protected creature is blocking, it can still take unpreventable damage. -/
theorem blocking_and_unpreventable_damage : (do
    let fromCreatures : ProtectionQuality := .characteristic (.hasType .creature)
    let s : State Text := {
      cards := [field (guardBearer fromCreatures),field redSource .two]
      attackers := [ref 0], step := .blockers}
    guard (!canBlock s s.board ⟨ref 1,ref 0⟩)
    let attacking := s.edit (ref 0) (fun c => {c with printed := redSource})
    let ready := attacking.edit (ref 1) (fun c => {c with printed := guardBearer fromCreatures})
    guard (canBlock ready ready.board ⟨ref 1,ref 0⟩)
    let hit : DamageEvent Text := ⟨ref 0,ready.board.lookup (ref 0),.object (ref 1),1,true⟩
    let normal := dealDamage book ready [hit]
    let unpreventable := {ready with damageRules := [{
      origin := ref 0, controller := .one, rule := ⟨.cannotPrevent,{}⟩, duration := .untilEndOfTurn}]}
    let bypass := dealDamage book unpreventable [hit]
    return (normal.cards[1]?).any (·.damage == 0) && (bypass.cards[1]?).any (·.damage == 1)) =
      some true := by decide +kernel

private def attached (face : Face Text) (to : AttachmentTarget) : Card Text :=
  {field face with attachment := some ⟨to,false⟩}

/-- CR 702.16c/d. The state-based check sends an illegal Aura to its
owner's graveyard and detaches illegal Equipment and Fortifications. -/
theorem aura_and_equipment_state_based_actions : (do
    let host := AttachmentTarget.object (ref 0)
    let land := {forest with abilities := [.keyword (.protection .everything)]}
    let gear : Face Text := {
      name := "Fortification witness", types := [.artifact]
      subtypes := [.classified .artifact "Fortification"]}
    let s : State Text := {cards := [
      field (guardBearer .everything),attached holyStrength host,attached ghostfireBlade host,
      field land,attached gear (.object (ref 3))]}
    guard (pending s book == [.die (ref 1) .illegalAura,.unattach (ref 2),.unattach (ref 4)])
    let done ← play? book s (.stateBased [])
    let detached := fun slot => (done.cards[slot]?).any (fun c => c.place == .battlefield .one && c.attachment.isNone)
    return (done.cards[1]?).any (·.place == .graveyard) &&
      detached 2 && detached 4) =
      some true := by decide +kernel

/-- CR 702.16n. The granting Aura's exception applies to its own
protection. A second instance still removes it. -/
theorem granting_aura_exception : (do
    let quality := ProtectionQuality.characteristic (.hasColor .white)
    let aura := {holyStrength with abilities := holyStrength.abilities ++
      [.bearerGrants .any (.keyword (.protection quality .grantingAura))]}
    let host := AttachmentTarget.object (ref 0)
    let s : State Text := {cards := [field grizzlyBears,attached aura host,attached holyStrength host]}
    guard (pending s book == [.die (ref 2) .illegalAura])
    let ward := {holyStrength with abilities := holyStrength.abilities ++
      [.bearerGrants .any (.keyword (.protection quality .allAuras))]}
    let withWard := s.edit (ref 1) fun c => {c with printed := ward}
    let ordinary := s.edit (ref 1) fun c => {c with printed := holyStrength}
    let newAura : State Text := {cards := [field forest,field forest,field forest,field holyStrength]}
    let incoming ← newAura.board.lookup (ref 3)
    guard (incoming.canEnchant ordinary.board host && pending withWard book == [] &&
      !incoming.canEnchant withWard.board host)
    let extra := s.edit (ref 0) fun c => {c with printed := guardBearer quality}
    return pending extra book == [.die (ref 1) .illegalAura,.die (ref 2) .illegalAura]) =
      some true := by decide +kernel

private def playerPosition : Option (State Text) :=
  let grant : Face Text := {
    name := "Protection witness", types := [.instant]
    abilities := [.text (.spell {instructions := [.grantPlayerProtection .controller .everything .untilEndOfTurn]})]}
  let curse := {holyStrength with abilities := [.enchant (.player .opponents)]}
  let initial : State Text := {cards := [
    {printed := grant,owner := .one,place := .stack .one},
    {attached curse (.player .one) with owner := .two,place := .battlefield .two},
    field redSource .two]}
  replay book initial passes

#guard playerPosition.isSome && playerPosition.all (fun s => (XMage.roundTripState s).toOption == some s)

/-- CR 702.16b/c/e/j. The same temporary protection affects incoming
targeted spells, existing Auras, and damage, and ends at cleanup. -/
theorem temporary_player_protection : (do
    let s ← playerPosition
    let target := Target.player .one
    let spell := StackId.spell (ref 3)
    let hit : DamageEvent Text := ⟨ref 2,s.board.lookup (ref 2),target,3,false⟩
    let later := s.endAt .cleanup
    return !TargetSlot.player.accepts s.targetContext spell target &&
      pending s book == [.die (ref 1) .illegalAura] &&
      (dealDamage book s [hit]).life.one == 20 && later.playerProtections.isEmpty &&
      TargetSlot.player.accepts later.targetContext spell target && (dealDamage book later [hit]).life.one == 17) =
      some true := by decide +kernel

end Qedh.Tests.Protection
