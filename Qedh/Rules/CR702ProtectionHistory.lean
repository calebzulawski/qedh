import Qedh.Rules.CR301Artifacts

namespace Qedh

private def Ability.observesAttachments : Ability α → Bool
  | .bearerGrants _ (.keyword (.protection _ (.alreadyAttached _))) => true
  | _ => false

/-- CR 702.16p. Read the completed board when the grant first applies.
The same atomic change may have attached several Auras or Equipment. -/
def AttachmentProtectionGrant.capture (grant : AttachmentProtectionGrant) (board : Board α) :
    List AttachmentOccurrence := Id.run do
  let some source := board.lookup grant.source.object | return []
  return board.filterMap fun o => do
    guard (o.zone == .battlefield && o.card.attachedTo == some grant.host)
    guard (o.values.face.isAura || o.values.face.isEquipment)
    guard (o.ref == source.ref || grant.controllers.includes source.controllerOrOwner o.controllerOrOwner)
    guard (grant.quality.matches (some o))
    return o.attachmentOccurrence

/-- A continuing grant keeps its original set. A grant that stops applying
loses its set, even if its source remains attached and later grants it again. -/
private def State.attachmentProtectionAfter (s : State α) :
    List (AttachmentProtectionGrant × List AttachmentOccurrence) :=
  if s.attachmentProtection.isEmpty &&
      !s.cards.any (fun c => c.attachment.isSome && !c.ceased &&
        (c.characteristicFace.abilities.any Ability.observesAttachments ||
          c.stickers.any (fun mark => mark.printed.text.abilities.any Ability.observesAttachments))) &&
      !s.effects.any (·.supplies Ability.observesAttachments) then []
  else
    let board := s.board
    board.attachmentProtectionGrants.map fun grant =>
      (grant, match s.attachmentProtection.lookup grant with
        | some captured => captured
        | none => grant.capture board)

def State.observeAttachmentProtection (s : State α) : State α :=
  {s with attachmentProtection := s.attachmentProtectionAfter}

end Qedh
