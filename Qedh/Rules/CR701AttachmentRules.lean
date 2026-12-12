import Qedh.Rules.CR301Artifacts

namespace Qedh

/-- CR 701.3. A permanent with several attachment subtypes must satisfy every applicable restriction. -/
def Object.canAttach (source : Object α) (board : Board α) (target : AttachmentTarget) (asCreature := false)
    (active : List PlayerProtection := []) : Bool :=
  let f := source.values.face
  let gear := f.isEquipment || f.isFortification
  source.zone == .battlefield && (f.isAura || gear) && (!f.isAura || source.canEnchant board target active) &&
    (!gear || source.canAttachArtifact board target asCreature)

def Object.attachmentFor (source : Object α) (target : AttachmentTarget) : Attachment :=
  ⟨target,source.values.face.isEquipment && source.values.face.hasReconfigure⟩

inductive EntryAttachmentPlan | ready (link : Option Attachment) | select (options : List AttachmentTarget) | impossible
  deriving DecidableEq, Repr

/-- The prospective entrant can attach to pre-existing objects only. A designated missing host is a failed instruction, distinct from a choice. -/
def Object.entryAttachment (source : Object α) (before : Board α) (intent : EntryAttachment)
    (active : List PlayerProtection := []) : EntryAttachmentPlan := Id.run do
  let aura := source.values.face.isAura
  let valid := fun target => !(target.ref?.any (fun r => r.slot == source.ref.slot)) && source.canAttach before target false active
  match intent with
  | .specified target =>
    if let some host := target.filter valid then return .ready (some (source.attachmentFor host))
    return if aura then .impossible else .ready none
  | .choose =>
    if !aura then return .ready none
    let hosts := (before.map (fun (o : Object α) => AttachmentTarget.object o.ref) ++ [AttachmentTarget.player .one,AttachmentTarget.player .two]).filter valid
    match hosts with
    | [] => return .impossible
    | [h] => return .ready (some (source.attachmentFor h))
    | _ => return .select hosts

end Qedh
