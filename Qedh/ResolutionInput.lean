import Qedh.Rules.CR106Payment
import Qedh.Rules.CR701Search

namespace Qedh

/-- Submitted values are distinct from the currently offered choices.
The submitting player (or referee) is carried by the move. -/
inductive ResolutionAnswer
  | chooseDoor (door : Door)
  | answerManaPayment (payment : Option Payment)
  | answerCost (payment : Option Payment) (symbols : List SymbolPayment := [])
      (zonePayments : List (Nat × Ref) := [])
  | castOfferedCard (targets : Option (List Target)) (payment : Payment := {}) (choices : AnnouncementChoices := {})
      (modes : ModeChoices := []) (face : Option CastFace := none)
      (alternative : Option (CastAbilityLocation × StackCastAlternative) := none)
  | castCardCopy (targets : Option (List Target)) (payment : Payment := {}) (choices : AnnouncementChoices := {})
      (modes : ModeChoices := []) (face : Option CastFace := none)
      (alternative : Option (CastAbilityLocation × StackCastAlternative) := none)
  | chooseLandPlay (accept : Bool)
  | changeTargets (targets : Option (List Target))
  | chooseCopyTargets (targets : List Target)
  | chooseLifeTotals (assignment : List (Player × Int))
  | chooseDrawReveal (reveal : Bool)
  | chooseDrawReplacement (effect : DrawRuleId)
  | chooseTokenReplacement (effect : ReplacementRuleId)
  | chooseDestructionReplacement (effect : DestructionReplacement)
  | chooseDamageReplacement (choice : DamageSelection) (shares : List (Nat × Nat) := [])
  | chooseDamageSource (source : DamageSourceChoice)
  | chooseSticker (id : Option StickerId)
  | chooseSubtype (spelling : String)
  | chooseAttachment (host : AttachmentTarget)
  | orderEntryAttachments (order : List Nat)
  | reselectDefenders (answers : List Attack)
  | chooseDivision (shares : List (Target × Nat))
  | selectObject (object : Ref)
  | selectObjects (objects : List Ref)
  | selectHolders (holders : List CounterHolder)
  | chooseNumber (number : Nat)
  | dividePiles (groups : List (List Ref))
  | chooseEntryAttacker (attacker : Ref)
  | chooseEntryDefender (defender : Target)
  | chooseEntryForm (index : Nat)
  | chooseCardName (spelling : String)
  | chooseColor (answer : ColorChoice)
  | chooseNamePosition (afterWords : Nat)
  | chooseMana (units : List Mana)
  | acceptSearch (accept : Bool)
  | findCards (found : List Ref)
  | chooseScry (choice : LibrarySplit)
  | splitLibrary (choice : LibrarySplit)
  | findCardGroups (groups : List (List Ref))
  | shuffleOutcome (order : List Ref)
  | orderLibrary (order : List Ref)
  | orderGraveyard (order : List Ref)
  | confirm (answer : Bool)
  deriving DecidableEq, Repr

@[match_pattern] abbrev ResolutionAnswer.castFromExile (targets : Option (List Target)) (payment : Payment := {})
    (choices : AnnouncementChoices := {}) (modes : ModeChoices := []) (face : Option CastFace := none)
    (alternative : Option (CastAbilityLocation × StackCastAlternative) := none) : ResolutionAnswer :=
  .castOfferedCard targets payment choices modes face alternative

/-- Public input to an in-progress procedure. Private continuation data
stays on the prompt. The referee supplies a shuffle outcome. -/
inductive ResolutionRequest
  | chooseDoor (options : List Door)
  | payCost (requirement : CostRequirement) (cost : BoundCost)
  | payMana (cost : Cost)
  | castOfferedCard (card : Ref) (zone : Zone) (face : CastFace) (price : CastPrice)
      (castEffect : CardCastEffect := .none) (otherFaces : List CastFace := []) (landOption : Bool := false)
  | castCardCopy (copy : Ref) (price : CastPrice) (faces : List CastFace := [.front])
  | playLand (land : Ref)
  | changeTargets (subject : StackId) (change : TargetChange) (optional : Bool) (current : List Target)
  | chooseAbilityCopyTargets (original : Nat) (current : List Target)
  | chooseCopyTargets (original : Ref) (current : List Target)
  | chooseLifeTotals (affected : List Player)
  | revealDraw
  | chooseDrawReplacement (options : List DrawRuleId)
  | chooseTokenReplacement (options : List ReplacementRuleId)
  | chooseDestructionReplacement (object : Ref) (options : List DestructionReplacement)
  | chooseDamageReplacement (options : List DamageReplacementOption)
  | chooseDamageSource (options : List DamageSourceChoice)
  | chooseSticker (task : StickerTask) (options : List StickerId)
  | chooseSubtype (family : SubtypeFamily)
  | chooseAttachment (options : List AttachmentTarget)
  | orderEntryAttachments (indices : List Nat)
  | reselectDefenders (options : List (Ref × List Target)) (optional : Bool)
  | chooseDivision (offer : DivisionOffer)
  | selectObject (options : List Ref)
  | selectObjects (offer : ObjectGroupOffer)
  | selectHolders (offer : HolderGroupOffer)
  | chooseNumber (offer : NumberOffer)
  | dividePiles (offer : PileOffer)
  | chooseEntryAttacker (blocker : Ref) (attackers : List Ref)
  | chooseEntryDefender (options : List Target)
  | chooseEntryForm (options : List EntryForm)
  | chooseCardName (options : List CardNameChoice)
  | chooseColor (options : List ColorChoice)
  | chooseNamePosition (object : Ref) (wordCount : Nat)
  | chooseMana (options : List (List Mana))
  | offerSearch (zone : Zone)
  | findCards (options : SearchOptions)
  | librarySplit (action : LibrarySplitAction) (cards : List Ref)
  | findCardGroups (options : List SearchOptions)
  | shuffleOutcome (library : Player)
  | orderLibrary (cards : List Ref)
  | orderGraveyard (cards : List Ref)
  | orderZoneMoves (library graveyard : List Ref)
  | confirm (options : List Bool)
  deriving DecidableEq, Repr

structure ResolutionOffer where
  actor : Option Player
  request : ResolutionRequest
  deriving DecidableEq, Repr

@[match_pattern] abbrev ResolutionRequest.castFromExile (card : Ref) (face : CastFace) (price : CastPrice) : ResolutionRequest :=
  .castOfferedCard card .exile face price

@[match_pattern] abbrev ResolutionRequest.scry (cards : List Ref) : ResolutionRequest :=
  .librarySplit .scry cards

end Qedh
