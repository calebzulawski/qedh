import Qedh.Proposal
import Qedh.Rules.CR603Events
import Qedh.Rules.CR702GraveyardCasting

namespace Qedh

/-- CR 305.2. Recompute the allowance from the current derived abilities. A
source leaving play can lower it below the number of lands already played. -/
def Situation.allowedLandPlays [DecidableEq α] (v : Situation α) (book : Rulebook α) : Nat :=
  v.board.foldl (fun total o =>
    if o.controllerOrOwner != v.actor then total else
      o.values.face.abilities.foldl (fun n a => match o.activeText? book a with
        | some (.staticRules rules) => n + rules.additionalLandPlays
        | _ => n) total) (v.game.landLimit v.actor)

def Situation.canPlayLandFrom [DecidableEq α] (v : Situation α) (book : Rulebook α) (land : Object α) : Bool :=
  land.zone == .hand v.actor || land.mayPlayByMayhem v.actor v.game.turn || land.canPlayAfterAdventure v.actor ||
    v.hasPlayRule book fun src rules scope _ =>
    rules.playLandsFrom.any fun grant =>
      scope.admits grant.onlySelf && (!grant.onlySelf || src.ref == land.ref) && grant.players.includes src.controllerOrOwner v.actor && grant.zone.eval v.actor == land.zone &&
      grant.filter.matches v.board land && (!grant.topOnly || (v.board.inZone land.zone).head?.any (·.ref == land.ref))

/-- CR 305.2a–3. These conditions also apply when an effect instructs a player
to play a land. The permission itself determines the origin and timing. -/
def landPlayAvailable [DecidableEq α] (book : Rulebook α) (v : Situation α) (o : Object α) : Bool :=
  let forbidden := v.hasPlayRule book fun source rules scope link => rules.prohibitions.any fun
    | .playLand condition => scope.admits condition.requiresThisCard && condition.eval v source o (link := link)
    | _ => false
  !forbidden && v.actor == v.game.active && o.card.kind == .card && o.values.face.types.contains .land &&
    v.game.landsPlayed v.actor < v.allowedLandPlays book

abbrev LandPlayable [DecidableEq α] (book : Rulebook α) (v : Situation α) (o : Object α) : Prop :=
  MainTiming v ∧ v.canPlayLandFrom book o = true ∧ landPlayAvailable book v o = true ∧
    (prospectiveEntry? book v.game o.ref v.actor).isSome = true

inductive LandEntry (α : Type)
  | declared (names : List String) (forms : List Nat := []) (startingLore : Option Nat := none)
      (colors : List Color := [])
  | resolving (origin : StackObject α)
  deriving DecidableEq, Repr

/-- Putting a land onto the battlefield uses the ordinary entry function and
does not consume this allowance. Only an instruction to *play* it does. -/
def playLandFrom? [DecidableEq α] (book : Rulebook α) (v : Situation α) (o : Object α)
    (entry : LandEntry α := .declared []) : Option (State α) := do
  guard (landPlayAvailable book v o)
  let entered ← match entry with
    | .declared names forms startingLore colors =>
      enterBattlefield? book v.game o.ref v.actor (names := names) (forms := forms) (startingLore := startingLore) (colors := colors)
    | .resolving origin => enterDuringResolution? book v.game origin o.ref v.actor false .resumeInstructions
  return {entered with landsPlayed := v.game.landsPlayed.set v.actor (v.game.landsPlayed v.actor + 1)}

theorem playLandFrom_consumes_allowance [DecidableEq α] {book : Rulebook α} {v : Situation α}
    {o : Object α} {t : State α} (h : playLandFrom? book v o = some t) :
    v.actor = v.game.active ∧ v.game.landsPlayed v.actor < v.allowedLandPlays book ∧
    t.landsPlayed = v.game.landsPlayed.set v.actor (v.game.landsPlayed v.actor + 1) := by
  cases ok : landPlayAvailable book v o with
  | false =>
    simp [playLandFrom?, ok, guard] at h
    contradiction
  | true =>
    cases entry : enterBattlefield? book v.game o.ref v.actor with
    | none => simp [playLandFrom?, ok, entry, guard] at h
    | some entered =>
      simp [playLandFrom?, ok, entry, guard] at h
      subst t
      simp only [landPlayAvailable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      exact ⟨ok.1.1.1.2,ok.2,rfl⟩

end Qedh
