import Qedh.Proposal

namespace Qedh

def Face.isEquipment (f : Face α) := f.subtypes.contains (.classified .artifact "Equipment")
def Face.isFortification (f : Face α) := f.subtypes.contains (.classified .artifact "Fortification")

def Face.hasReconfigure (f : Face α) := f.abilities.any fun
  | .attachmentActivation .reconfigure _ => true | _ => false

/-- CR 301.5a/f and 301.6. “Equipped creature” and “fortified land” refer to the
current host with the given type. The referring source may have lost its own subtype. -/
def Object.bearer? (o : Object α) (board : Board α) (type : CardType) : Option (Object α) := do
  let host ← o.card.attachedTo.bind board.lookup
  guard (host.zone == .battlefield && host.values.face.types.contains type)
  return host

/-- CR 301.5–6. Check the attachment itself separately from an ability's
target restrictions. The planeswalker exception applies to the attach event only. -/
def Object.canAttachArtifact (source : Object α) (board : Board α) (target : AttachmentTarget)
    (asCreature := false) (check : AttachmentCheck := .newAttachment)
    (protectedAttachments : List (AttachmentProtectionGrant × List AttachmentOccurrence) := []) : Bool := Id.run do
  let some host := target.ref?.bind board.lookup | return false
  let f := source.values.face
  let h := host.values.face
  if board.forbidsAttachment source target (check := check) (protectedAttachments := protectedAttachments) ||
      source.ref == host.ref || source.zone != .battlefield || host.zone != .battlefield ||
      f.types.contains .battle || !(f.isEquipment || f.isFortification) then return false
  if f.isEquipment && (!(h.types.contains .creature || (asCreature && h.types.contains .planeswalker)) ||
      (f.types.contains .creature && !f.hasReconfigure)) then return false
  return !f.isFortification || (h.types.contains .land && !f.types.contains .creature)

/-- CR 704.5n/p. A creature can become attached through reconfigure but may
not remain attached if a later effect makes it a creature again. -/
def Object.mustUnattach (o : Object α) (board : Board α)
    (protectedAttachments : List (AttachmentProtectionGrant × List AttachmentOccurrence) := []) : Bool := Id.run do
  let some link := o.card.attachment | return false
  if o.zone != .battlefield then return false
  let f := o.values.face
  if f.types.contains .creature || f.types.contains .battle then return true
  if f.isEquipment || f.isFortification then
    return !o.canAttachArtifact board link.target (check := .existingArtifact)
      (protectedAttachments := protectedAttachments)
  return !f.isAura

structure ActivationMode where
  cost : ActivationCost
  program : AbilityProgram
  timing : ActionTiming := .asInstant
  sourceCondition : ObjectFilter := .any
  subject : CostSubject := .activatedAbility
  deriving DecidableEq, Repr

private def attachMode (cost : ActivationCost) (type : CardType) (quality : ObjectFilter)
    (subject : CostSubject) (asCreature := false) : ActivationMode :=
  let slot := TargetSlot.controlledObject .controller (.both (.inZone .battlefield) (.both (.hasType type) quality))
  {cost, subject, timing := .asSorcery, program := .fixed (AbilityBody.withTarget slot fun target =>
    [.attach .source (.object target) asCreature])}

private def ActivationCost.subject (cost : ActivationCost) : CostSubject :=
  if cost.zoneCosts.contains (.source .cycle) then .cyclingAbility
  else if cost.loyalty.isSome then .loyaltyAbility else .activatedAbility

/-- A printed keyword may denote multiple distinct activated abilities. Use
the printed occurrence and its zero-based mode to identify the chosen one. -/
def AttachmentAbility.modes (kind : AttachmentAbility) (source : Ref) (cost : ActivationCost) : List ActivationMode :=
  match kind with
  | .equip quality planeswalker =>
    [attachMode cost (if planeswalker then .planeswalker else .creature) quality .equipAbility planeswalker]
  | .fortify => [attachMode cost .land .any .activatedAbility]
  | .reconfigure => [attachMode cost .creature (.neg (.ref source)) .activatedAbility,
      {cost, program := .fixed {instructions := [.unattach .source]}, timing := .asSorcery,
       sourceCondition := .attachedTo (.both (.inZone .battlefield) (.hasType .creature))}]

def Object.activationModes [DecidableEq α] (source : Object α) (book : Rulebook α) (ability : Ability α) :
    List ActivationMode :=
  match ability with
  | .crew n => if source.zone == .battlefield then
      [{cost := {tapGroup := some {objects := .hasType .creature, minimumPower := some n, otherThanSource := true}}, program := .fixed {instructions := [.crewVehicle]}, subject := .crewAbility}]
    else []
  | .attachmentActivation kind cost => if source.zone == .battlefield then kind.modes source.ref cost else []
  | other => match source.activeText? book other with
    | some (.activated cost body timing) => [{cost, program := .fixed body, timing, subject := cost.subject}]
    | some (.modalActivated cost modes timing) => [{cost, program := .awaitingModes modes, timing, subject := cost.subject}]
    | _ => []

end Qedh
