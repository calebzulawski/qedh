import Qedh.Rules.CR301Artifacts
import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 701.3b/c. A failed or redundant attach changes nothing. A successful move
gets one timestamp and can cause both a look-back trigger and an attached trigger. -/
def State.attachPermanent [DecidableEq α] (s : State α) (book : Rulebook α) (r : Ref)
    (target : AttachmentTarget) (asCreature := false) : State α := Id.run do
  let before := s.board
  let some gear := before.lookup r | return s
  if (gear.card.attachment.map (·.target)) == some target ||
      !gear.canAttach before target asCreature s.playerProtections then return s
  let link := gear.attachmentFor target
  let attached := (s.edit r fun c =>
    {c with attachment := some link, attachmentTimestamp := s.nextEffectTimestamp}).observeAttachmentProtection
  let observed := match gear.card.attachment with
    | some prior => recordEventOn book before attached (.attachmentChanged .unattached r prior.target)
    | none => attached
  return recordEvent book observed (.attachmentChanged .attached r target)

abbrev State.attachArtifact [DecidableEq α] (s : State α) (book : Rulebook α) (r : Ref)
    (target : AttachmentTarget) (asCreature := false) := s.attachPermanent book r target asCreature

def State.unattach [DecidableEq α] (s : State α) (book : Rulebook α) (r : Ref) : State α := Id.run do
  let before := s.board
  let some gear := before.lookup r | return s
  let some link := gear.card.attachment | return s
  let next := (s.edit r fun c => {c with attachment := none}).observeAttachmentProtection
  return recordEventOn book before next (.attachmentChanged .unattached r link.target)

end Qedh
