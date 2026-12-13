import Qedh.Rules.CR702Phasing

namespace Qedh

/-- CR 502.1–2, 703.4a–b. Phase before checking the previous active
player's cast count. Check once per untap step even when untapping
pauses for a choice. -/
def State.untapBeginnings [DecidableEq α] (s : State α) (book : Rulebook α) : State α :=
  if s.dayNightChecked then s else
    let phased := (s.untapPhasing book).refreshDayNight book
    let checked := {phased with dayNightChecked := true}
    let designation := phased.previousTurnSpellCount.bind (DayNight.afterTurn phased.dayNight)
    if designation == phased.dayNight then checked else
      designation.elim checked (checked.setDayNight book)

theorem State.untapBeginnings_effects_subset [DecidableEq α] (s : State α) (book : Rulebook α) :
    (s.untapBeginnings book).effects ⊆ s.effects := by
  unfold untapBeginnings
  split
  · exact List.Subset.refl _
  · have phased := (State.refreshDayNight_effects_subset _ book).trans (State.untapPhasing_effects_subset s book)
    dsimp only
    split
    · exact phased
    · cases (s.untapPhasing book |>.refreshDayNight book).previousTurnSpellCount.bind
        (DayNight.afterTurn (s.untapPhasing book |>.refreshDayNight book).dayNight)
      · simp only [Option.elim]
        exact phased
      · simp only [Option.elim]
        exact (State.setDayNight_effects_subset ..).trans phased

/-- One simultaneous choice, expressed in current object incarnations.
Limits may overlap. A compulsory object must be included whenever it
can be added without exceeding any limit. -/
structure UntapOffer where
  mandatory : List Ref
  optional : List Ref
  limits : List (List Ref × Nat)
  deriving DecidableEq, Repr

def UntapOffer.withinLimits (offer : UntapOffer) (chosen : List Ref) : Bool :=
  offer.limits.all fun (group, limit) => (chosen.filter group.contains).length ≤ limit

def UntapOffer.Legal (offer : UntapOffer) (chosen : List Ref) : Prop :=
  chosen.Nodup ∧ chosen ⊆ offer.mandatory ++ offer.optional ∧ offer.withinLimits chosen = true ∧
  ∀ r ∈ offer.mandatory, r ∈ chosen ∨ offer.withinLimits (r :: chosen) = false

instance UntapOffer.decidableLegal (offer : UntapOffer) (chosen : List Ref) : Decidable (offer.Legal chosen) := by
  unfold UntapOffer.Legal
  infer_instance

/-- Prohibitions have already removed ineligible objects. With no optional
objects, all mandatory ones are forced exactly when they fit together. -/
def UntapOffer.forced? (offer : UntapOffer) : Option (List Ref) :=
  if offer.optional.isEmpty && offer.withinLimits offer.mandatory then some offer.mandatory else none

theorem UntapOffer.forced_legal (offer : UntapOffer) (uniqueRefs : offer.mandatory.Nodup)
    (found : offer.forced? = some chosen) : offer.Legal chosen := by
  unfold forced? at found
  split at found
  next h =>
    cases found
    exact ⟨uniqueRefs, fun _ member => List.mem_append_left _ member,
      (Bool.and_eq_true_iff.mp h).2, fun _ member => Or.inl member⟩
  next => contradiction

/-- Derive restrictions from the sources still active at the untap step.
A resolving spell's group predicate is evaluated on this same board. -/
def Board.untapRules [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player) : List UntapRule :=
  board.flatMap fun source => source.values.face.abilities.flatMap fun ability =>
    match source.activeText? book ability with
    | some (.staticRules text) => text.untapRules.filterMap fun rule =>
      if rule.players.includes source.controllerOrOwner p && rule.sourceCondition.matches board source then
        let objects := if rule.onlySource then .both rule.objects (.ref source.ref) else rule.objects
        some {rule.toUntapRule with objects}
      else none
    | _ => []

def State.untapOffer [DecidableEq α] (s : State α) (book : Rulebook α) : UntapOffer := Id.run do
  let board := (s.untapBeginnings book).board
  let tapped := board.filter fun o => o.zone == .battlefield && o.values.controller == some s.active && o.card.tapped
  if tapped.isEmpty then return ⟨[], [], []⟩
  let rules := s.nextUntapRules s.active ++ board.untapRules book s.active
  let mut optional := []
  let mut prohibited := []
  let mut limits := []
  for rule in rules do
    let group := (tapped.filter (rule.objects.matches board)).map Object.ref
    match rule.adjustment with
    | .optional => optional := group ++ optional
    | .atMost 0 => prohibited := group ++ prohibited
    | .atMost (n + 1) => limits := (group, n + 1) :: limits
  let eligible := (tapped.map Object.ref).filter (!prohibited.contains ·)
  return ⟨eligible.filter (!optional.contains ·), eligible.filter optional.contains, limits⟩

end Qedh
