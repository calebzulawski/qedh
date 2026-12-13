import Qedh.Model

namespace Qedh

/-- CR 700.10. The recorded source keeps its identity through ability loss
and changes of control. A new incarnation never inherits the fact. -/
def State.recordActivation (s : State α) (source : Ref) : State α :=
  let activity := s.turnActivity
  if activity.activationSources.contains source then s else
    {s with turnActivity := {activity with activationSources := source :: activity.activationSources}}

def State.wasActivatedThisTurn (s : State α) (source : Ref) : Bool :=
  s.turnActivity.activationSources.contains source

theorem State.wasActivatedThisTurn_recordActivation (s : State α) (source : Ref) :
    (s.recordActivation source).wasActivatedThisTurn source = true := by
  by_cases previous : source ∈ s.turnActivity.activationSources <;>
    simp [recordActivation, wasActivatedThisTurn, previous]

end Qedh
