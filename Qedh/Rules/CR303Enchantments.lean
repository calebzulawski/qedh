import Qedh.Rules.CR109Objects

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

def Object.rejectsAttachment (host source : Object α) (board : Board α) : Bool :=
  host.values.face.abilities.any fun | .rejectsAttachment f => f.matches board source | _ => false

/-- A restriction may be printed on the host or on a different permanent. A player can be the protected recipient. -/
def Board.forbidsAttachment (board : Board α) (source : Object α) (target : AttachmentTarget) : Bool :=
  (target.ref?.bind board.lookup).any (fun o => o.rejectsAttachment source board) ||
    board.any fun o => o.zone == .battlefield && o.values.face.abilities.any fun
      | .forbidsAttachment incoming hosts => incoming.matches board source && EnchantQuality.allows [hosts] o.controllerOrOwner (some source.ref) board target
      | _ => false

/-- Attachment is a different check from targeting. A host with shroud can receive an Aura put directly onto the battlefield. -/
def Object.canEnchant (source : Object α) (board : Board α) (target : AttachmentTarget) : Bool :=
  let f := source.values.face
  f.isAura && !f.types.contains .creature && !f.types.contains .battle && target != .object source.ref &&
    EnchantQuality.allows f.enchantQualities source.controllerOrOwner (some source.ref) board target &&
    !board.forbidsAttachment source target

def Target.attachmentTarget? : Target → Option AttachmentTarget
  | .object r => some (.object r) | .player p => some (.player p) | .ability _ => none

end Qedh
