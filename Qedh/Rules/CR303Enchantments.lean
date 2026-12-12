import Qedh.Rules.CR702Protection

namespace Qedh

def Face.isAura (f : Face α) := f.subtypes.contains (.classified .enchantment "Aura")
def Face.isRole (f : Face α) := f.subtypes.contains (.classified .enchantment "Role")

def Face.enchantQualities (face : Face α) := face.abilities.filterMap fun
  | .enchant q => some q | _ => none

def Face.enchantSlot (face : Face α) : TargetSlot :=
  let qs := face.enchantQualities
  if qs.any (fun | .player _ => true | _ => false) then .enchantPlayer qs else .enchantObject qs

def EnchantQuality.allows (qualities : List EnchantQuality) (p : Player) (source : Option Ref) (board : Board α) : AttachmentTarget → Bool
  | .object r => (board.lookup r).any fun host => !qualities.isEmpty && qualities.all fun
    | .object condition controllers owners other => condition.matches board host &&
      controllers.all (fun who => host.values.controller.any (who.includes p)) && owners.all (fun who => who.includes p host.card.owner) &&
      other.all (fun filter => board.any (fun o => o.zone == .battlefield && some o.ref != source &&
        o.card.attachedTo == some r && filter.matches board o))
    | .player _ => false
  | .player who => !qualities.isEmpty && qualities.all fun
    | .player players => players.includes p who | _ => false

inductive AttachmentCheck | newAttachment | existingAura | existingArtifact
  deriving DecidableEq, Repr

def Object.rejectsAttachment (host source : Object α) (board : Board α)
    (check : AttachmentCheck := .newAttachment)
    (protectedAttachments : List (AttachmentProtectionGrant × List AttachmentOccurrence) := []) : Bool :=
  host.protections.any (fun (_,quality,except) =>
    let exempt := match except with
      | .aura r => check == .existingAura && source.ref == r && source.values.face.isAura
      | .allAuras => check == .existingAura && source.values.face.isAura
      | .capturedAttachments grant =>
        check != .newAttachment && source.card.attachedTo == some host.ref &&
          (protectedAttachments.lookup grant).any (·.contains source.attachmentOccurrence)
      | _ => false
    !exempt && quality.matches (some source)) ||
  host.values.face.abilities.any (fun | .rejectsAttachment f => f.matches board source | _ => false)

/-- A restriction may be printed on the host or on a different permanent. A player can be the protected recipient. -/
def Board.forbidsAttachment (board : Board α) (source : Object α) (target : AttachmentTarget)
    (active : List PlayerProtection := []) (check : AttachmentCheck := .newAttachment)
    (protectedAttachments : List (AttachmentProtectionGrant × List AttachmentOccurrence) := []) : Bool :=
  (target.ref?.bind board.lookup).any (fun o => o.rejectsAttachment source board check protectedAttachments) ||
    (match target with
      | .object _ => false
      | .player p => (board.playerProtectionGrants active).any fun rule =>
        rule.player == p && rule.quality.matches (some source)) ||
    board.any fun o => o.zone == .battlefield && o.values.face.abilities.any fun
      | .forbidsAttachment incoming hosts => incoming.matches board source && EnchantQuality.allows [hosts] o.controllerOrOwner (some source.ref) board target
      | _ => false

/-- Attachment is a different check from targeting. A host with shroud can receive an Aura put directly onto the battlefield. -/
def Object.canEnchant (source : Object α) (board : Board α) (target : AttachmentTarget)
    (active : List PlayerProtection := []) (existing := false)
    (protectedAttachments : List (AttachmentProtectionGrant × List AttachmentOccurrence) := []) : Bool :=
  let f := source.values.face
  let check := if existing then AttachmentCheck.existingAura else .newAttachment
  f.isAura && !f.types.contains .creature && !f.types.contains .battle && target != .object source.ref &&
    EnchantQuality.allows f.enchantQualities source.controllerOrOwner (some source.ref) board target &&
    !board.forbidsAttachment source target active check protectedAttachments

def Target.attachmentTarget? : Target → Option AttachmentTarget
  | .object r => some (.object r) | .player p => some (.player p) | .ability _ => none

end Qedh
