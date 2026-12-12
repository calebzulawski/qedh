import Qedh.Rules.CR611Effects

namespace Qedh.Resolution

/-- Perform one bound instruction and observe its completed game change. -/
def perform [DecidableEq α] (book : Rulebook α) (origin : StackObject α)
    (s : State α) (op : BoundInstruction) : State α :=
  s.observeGameTransition (op.op.apply book s origin op.targets op.chosenSticker) book

def awaitAnswer (s : State α) (prompt : ResolutionPrompt α)
    (remaining : List BoundInstruction) : State α :=
  {s with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ remaining}}

/-- A spell or ability executes its instructions in order. A pending choice
saves the rest of its text, and an ended game performs no further instructions.
The only game transition inside an uninterrupted resolution is an instruction. -/
inductive FollowsText [DecidableEq α] (book : Rulebook α) (origin : StackObject α) :
    State α → List BoundInstruction → State α → Prop
  | done : FollowsText book origin s [] s
  | ended : s.outcome = some outcome → FollowsText book origin s (op :: rest) s
  | choice : s.outcome = none → s.resolutionPrompt = some prompt →
      FollowsText book origin s (op :: rest) (awaitAnswer s prompt (op :: rest))
  | instruction : s.outcome = none → s.resolutionPrompt = none →
      FollowsText book origin (perform book origin s op) rest result →
      FollowsText book origin s (op :: rest) result

/-- Execute a segment of resolution up to a choice, game end, or the end of the text. -/
def runInstructions [DecidableEq α] (book : Rulebook α) (origin : StackObject α)
    (s : State α) : List BoundInstruction → State α
  | [] => s
  | op :: rest =>
    if s.outcome.isSome then s else
    match s.resolutionPrompt with
    | some prompt => awaitAnswer s prompt (op :: rest)
    | none => runInstructions book origin (perform book origin s op) rest

/-- CR 704.4, ordinary resolution. The result is exactly the position reached
by following the text. No state-based check intervenes between instructions. -/
theorem followsText_iff [DecidableEq α] (book : Rulebook α) (origin : StackObject α)
    (s : State α) (text : List BoundInstruction) (result : State α) :
    FollowsText book origin s text result ↔ runInstructions book origin s text = result := by
  constructor
  · intro execution
    induction execution with
    | done => rfl
    | ended ended => simp [runInstructions, ended]
    | choice ongoing prompt => simp [runInstructions, ongoing, prompt]
    | instruction ongoing ready _ ih => simpa [runInstructions, ongoing, ready] using ih
  · rintro rfl
    induction text generalizing s with
    | nil => exact .done
    | cons op rest ih =>
      cases game : s.outcome with
      | some outcome => simpa [runInstructions, game] using
          (FollowsText.ended (book := book) (origin := origin) (op := op) (rest := rest) game)
      | none =>
        cases waiting : s.resolutionPrompt with
        | some prompt => simpa [runInstructions, game, waiting] using
            (FollowsText.choice (book := book) (origin := origin) (op := op) (rest := rest) game waiting)
        | none =>
          rw [runInstructions, if_neg (by simp [game]), waiting]
          exact .instruction game waiting (ih _)

instance [DecidableEq α] (book : Rulebook α) (origin : StackObject α)
    (s : State α) (text : List BoundInstruction) (result : State α) :
    Decidable (FollowsText book origin s text result) :=
  decidable_of_iff' _ (followsText_iff ..)

end Qedh.Resolution
