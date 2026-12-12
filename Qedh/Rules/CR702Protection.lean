import Qedh.Rules.CR109Objects

namespace Qedh

/-- CR 702.16g–i. A listed set grants one independent ability per quality. -/
def Ability.protectionFromEach (qualities : List ProtectionQuality)
    (exception : ProtectionAuraException := .none) : List (Ability α) :=
  qualities.map fun quality => .keyword (.protection quality exception)

/-- The name chosen by the granting declaration is fixed before the quality
is compared against any incoming object. -/
def ProtectionQuality.bindNames (quality : ProtectionQuality) (names : List String) : List ProtectionQuality :=
  match quality with
  | .chosenName => names.map .named
  | other => [other]

def ProtectionQuality.forCard (quality : ProtectionQuality) (card : Card α)
    (link : Option AbilityLink := none) : List ProtectionQuality :=
  match quality with
  | .chosenColor chosenBy =>
    (card.colorFor (some chosenBy)).toList.map fun color => .characteristic (.hasColor color)
  | other => other.bindNames (card.namesFor link)

def ProtectionQuality.atGrant (quality : ProtectionQuality) (time : Option Nat) : ProtectionQuality :=
  match quality with
  | .chosenColor link => .chosenColor {link with acquiredAt := time}
  | other => other

/-- CR 702.16a, j–k. Read the incoming object even if it is a spell, card
or last known source. For targeting, protection from a player tests the
controller of the spell or ability itself. -/
def ProtectionQuality.matches (quality : ProtectionQuality) (source : Option (Object α))
    (targetingController : Option Player := none) : Bool :=
  match quality with
  | .everything => true
  | .fromPlayer p => targetingController.elim
      (source.any fun o => o.controllerOrOwner == p) (· == p)
  | .characteristic test => source.any (fun o => test.matchesCharacteristics o.values.face o.manaValue)
  | .spells test => source.any (fun o => o.zone == .stack && test.matchesCharacteristics o.values.face o.manaValue)
  | .colorless => source.any (·.values.face.colors.isEmpty)
  | .named name => source.any (·.values.face.hasName name)
  | .chosenName | .chosenColor _ => false

def Object.protections (o : Object α) : List (Nat × ProtectionQuality × ProtectionAuraException) :=
  if o.zone != .battlefield then [] else
    o.values.face.abilities.zipIdx.flatMap fun
      | (.keyword (.protection quality except), index) =>
        (quality.forCard o.card).map (index, ·, except)
      | _ => []

/-- CR 702.16. A granted player ability follows the current controller of
its static source. Resolving grants already have fixed players. -/
def Board.playerProtectionGrants (board : Board α)
    (active : List PlayerProtection := []) : List PlayerProtection :=
  (board.flatMap fun o =>
    if o.zone != .battlefield then [] else
      o.values.face.abilities.flatMap fun
        | .protectsPlayer who quality link =>
          [Player.one, .two].flatMap fun p =>
            if !who.includes o.controllerOrOwner p then [] else
              (quality.forCard o.card link).map (⟨p,o.ref,o.controllerOrOwner,·,.indefinite⟩)
        | _ => []) ++ active

def Object.protectedFrom (host : Object α) (source : Object α) : Bool :=
  host.protections.any fun (_,quality,_) => quality.matches (some source)

def Object.attachmentOccurrence (o : Object α) : AttachmentOccurrence :=
  ⟨o.ref, o.card.attachmentTimestamp⟩

def Board.attachmentProtectionGrants (board : Board α) : List AttachmentProtectionGrant :=
  (board.flatMap fun o => o.protections.filterMap fun
    | (_,_,.capturedAttachments grant) => some grant
    | _ => none).eraseDups

end Qedh
