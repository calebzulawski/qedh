import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ExistingAttachmentProtection
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def host : AttachmentTarget := .object (r 0)
private def link : AbilityLink := ⟨"Blessing color",none⟩
private def white : ProtectionQuality := .characteristic (.hasColor .white)

private def blessing : Face Text := {
  name := "Benevolent Blessing", types := [.enchantment], colors := [.white],
  subtypes := [.classified .enchantment "Aura"], cost := some {generic := 1, exact := [.colored .white]},
  abilities := [.keyword .flash, .enchant (.permanent (.hasType .creature)),
    .linked link (.staticRules {chooseColorAsEnters := true}),
    .bearerGrants (.hasType .creature) (.keyword (.protection (.chosenColor link) (.alreadyAttached .controller)))]}

private def aura : Face Text := {holyStrength with colors := [.white]}
private def equipment (color : Color) : Face Text := {ghostfireBlade with colors := [color]}

private def field (face : Face Text) (owner := Player.one) : Card Text :=
  {printed := face, owner, place := .battlefield owner}

private def attached (face : Face Text) (stamp : Nat) (owner := Player.one) : Card Text :=
  {field face owner with attachment := some ⟨host,false⟩, attachmentTimestamp := stamp}

private def blessingOnStack : Card Text :=
  {printed := blessing, owner := .one, place := .stack .one [.object (r 0)]}

private def resolveBlessing (s : State Text) : Option (State Text) := do
  let waiting ← replay book s [.act .one .pass,.act .two .pass]
  play? book waiting (.chooseColor .one (.color .white))

private def protectedPosition : Option (State Text) :=
  resolveBlessing {cards := [
    field grizzlyBears, attached aura 4, attached (equipment .white) 7,
    attached aura 8 .two, attached (equipment .white) 9 .two, blessingOnStack]}

private def captured (s : State Text) : List AttachmentOccurrence :=
  s.attachmentProtection.flatMap Prod.snd

/-- CR 702.16p, 704.5m–n. The resolving Aura, the controller's Aura and
their Equipment stay attached. The opponent's Aura and Equipment are illegal. -/
theorem resolution_captures_eligible_attachments : (do
    let s ← protectedPosition
    let ward ← s.board.lookup (r 5 1)
    guard (s.attachmentProtection.length == 1 &&
      captured s == [⟨r 1,4⟩,⟨r 2,7⟩,ward.attachmentOccurrence])
    guard (pending s book == [.die (r 3) .illegalAura,.unattach (r 4)])
    let stable ← play? book s (.stateBased [])
    return ((stable.cards[3]?).any (·.place == .graveyard) &&
      (stable.cards[4]?).any (fun c => c.place == .battlefield .two && c.attachment.isNone) &&
      [r 1,r 2,r 5 1].all (fun ref => (stable.board.lookup ref).any (·.card.attachedTo == some (r 0))) &&
      (pending stable book).isEmpty)) = some true := by decide +kernel

#guard protectedPosition.isSome &&
  protectedPosition.all (fun s => (XMage.roundTripState s).toOption == some s)

private def repaint (s : State Text) (ref : Ref) (color : Color) : State Text :=
  let change : Effect Text :=
    {layer := .color, selector := .ref ref, timestamp := s.nextEffectTimestamp, change := .setColors [color]}
  s.observeTransition {s with effects := s.effects ++ [change]}

/-- CR 701.3c and 702.16p. Reattaching the same object creates a new
attachment. A subsequent color change does not restore its old exception. -/
theorem reattachment_has_a_fresh_occurrence : (do
    let s ← resolveBlessing {cards := [field grizzlyBears,attached (equipment .white) 4,blessingOnStack]}
    let old ← s.board.lookup (r 1)
    let detached := s.unattach book (r 1)
    let refused := detached.attachPermanent book (r 1) host
    guard ((refused.board.lookup (r 1)).any (·.card.attachment.isNone))
    let blue := repaint refused (r 1) .blue
    let attachedAgain := blue.attachPermanent book (r 1) host
    let current ← attachedAgain.board.lookup (r 1)
    guard (current.card.attachedTo == some (r 0) && current.attachmentOccurrence != old.attachmentOccurrence &&
      (captured attachedAgain).contains old.attachmentOccurrence && (pending attachedAgain book).isEmpty)
    return pending (repaint attachedAgain (r 1) .white) book == [.unattach (r 1)]) =
    some true := by decide +kernel

/-- CR 702.16p. The granting Aura and an Aura entering attached in the
same entry batch both qualify. An Equipment that matches later is detached. -/
theorem simultaneous_entry_and_later_quality_change : (do
    let bearer := field grizzlyBears .two
    let gear := attached (equipment .blue) 2
    let prior : State Text := {cards := [bearer,gear]}
    let chosen := (attached blessing 3).rememberColor (some link) .white
    let entered := finishEntry book prior {prior with cards := [bearer,gear,chosen,attached aura 6]} [r 2,r 3]
    guard (captured entered == [⟨r 2,3⟩,⟨r 3,6⟩] && (pending entered book).isEmpty)
    return pending (repaint entered (r 1) .white) book == [.unattach (r 1)]) =
    some true := by decide +kernel

/-- CR 702.16p. When the effect ceases and later starts again, it captures
the then-current attachments. An independent instance still applies to them. -/
theorem restarted_grant_and_independent_protection : (do
    let s ← resolveBlessing {cards := [field grizzlyBears,field (equipment .white),blessingOnStack]}
    let ward := r 2 1
    let noGrant := {blessing with abilities := [.enchant (.permanent (.hasType .creature))]}
    let ended := s.observeTransition (s.edit ward fun c => {c with printed := noGrant})
    guard (ended.attachmentProtection.isEmpty)
    let equipped := ended.attachPermanent book (r 1) host
    let restarted := equipped.observeTransition (equipped.edit ward fun c => {c with printed := blessing})
    let gear ← restarted.board.lookup (r 1)
    guard (gear.card.attachedTo == some (r 0) && (captured restarted).contains gear.attachmentOccurrence &&
      (pending restarted book).isEmpty)
    let second := {grizzlyBears with abilities := [.keyword (.protection white)]}
    let doubled := restarted.observeTransition (restarted.edit (r 0) fun c => {c with printed := second})
    return pending doubled book == [.unattach (r 1),.die ward .illegalAura]) =
    some true := by decide +kernel

set_option maxHeartbeats 1500000 in
/-- CR 610.3 and 702.16p. A departure can interrupt the grant between
the original position and the permanent's immediate return effect. -/
theorem immediate_return_can_restart_grant : (do
    let makeCreature : Ability Text := .continuous {
      selector := .ref (r 0), change := .typeLine [.addTypes [.creature]]}
    let paintBlue : Ability Text := .continuous {
      selector := .ref (r 1), change := .setColors [.blue]}
    let animator : Face Text := {
      name := "Animation witness", types := [.enchantment], abilities := [makeCreature]}
    let leaving := {animator with abilities := [makeCreature,paintBlue]}
    let bearer := {grizzlyBears with types := [.artifact]}
    let s ← resolveBlessing {cards := [
      field bearer,attached (equipment .white) 4,blessingOnStack,field leaving,
      {field animator with place := .exile}], zoneReturns := [⟨r 3,r 4,.battlefield .one⟩]}
    let ward ← s.board.lookup (r 2 1)
    guard (captured s == [ward.attachmentOccurrence])
    let returned := recordCardDepartures book s (s.moveToTop (r 3) .graveyard) [r 3]
    let gear ← returned.board.lookup (r 1)
    return (returned.board.lookup (r 4 1)).any (·.zone == .battlefield) &&
      (captured returned).contains gear.attachmentOccurrence && (pending returned book).isEmpty) =
    some true := by decide +kernel

end Qedh.Tests.ExistingAttachmentProtection
