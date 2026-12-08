import Qedh.Rules.CR611Durations
import Qedh.Rules.CR302Creatures
import Qedh.Rules.CR506Combat

namespace Qedh

/-- A grant of world may come from the printed face, a copy effect, or layer four. -/
private def Effect.canGrantWorld (e : Effect α) : Bool :=
  e.anyChange fun
  | .copyFace f => f.supertypes.contains .world
  | .typeLine changes => changes.any fun | .addSupertypes ts => ts.contains .world | _ => false
  | _ => false

def Object.isWorldPermanent (o : Object α) : Bool :=
  o.zone == .battlefield && o.values.face.supertypes.contains .world

/-- CR 704.5k. Acquisitions in one atomic update share a timestamp. If an
inner step already observed an acquisition, the enclosing step preserves it. -/
def State.worldTenuresAfter (prior next : State α) : List (Ref × Nat) := Id.run do
  if !next.cards.any (fun c => (c.visibleBack?.getD c.printed).supertypes.contains .world) &&
      !next.effects.any Effect.canGrantWorld then return []
  let old := prior.board
  let worlds := next.board.filter Object.isWorldPermanent
  let stamp := 1 + ((prior.worldTenures ++ next.worldTenures).map Prod.snd).foldl max 0
  return worlds.filterMap fun o => do
    if let some existing := next.worldTenures.lookup o.ref then return (o.ref, existing)
    if (old.lookup o.ref).any Object.isWorldPermanent then none else some (o.ref, stamp)

def State.observeWorld (prior next : State α) : State α :=
  {next with worldTenures := prior.worldTenuresAfter next}

/-- Observe changes in continuous control, world status and combat participation
at the same boundaries, including between instructions in one resolution. -/
def State.observeTransition (prior next : State α) : State α :=
  let current := next.expireDurations
  let observed := {next with
    effects := current.effects, damageRules := current.damageRules, durationWatches := current.durationWatches,
    worldTenures := prior.worldTenuresAfter current, cards := prior.observedControlCards current,
    toCombatState := prior.observeAttackedPermanents current}
  {observed with lastDefendingPlayers := prior.observeDefendingPlayers observed}

end Qedh
