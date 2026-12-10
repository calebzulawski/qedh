import Qedh.Play

namespace Qedh.Tests

/-- References are to the CR edition pinned in RULES.md. The ordinal counts
worked examples under one clause, starting at one. -/
inductive ScenarioSource where
  | workedExample (clause : String) (ordinal : Nat)
  | rule (clause : String)
  | xmage (caseId : String)
  deriving DecidableEq, Repr

/-- Expectations observe the public model at the current step. An object
reference denotes exactly one incarnation, even after its card changes zones. -/
inductive Expectation where
  | legal (actor : Player) (action : Action) (expected : Bool)
  | priority (player : Player)
  | stack (topFirst : List StackId)
  | zone (object : Ref) (zone : Zone)
  | stats (object : Ref) (power toughness : Int)
  | playerCounters (player : Player) (kind : CounterKind) (count : Nat)
  | life (player : Player) (amount : Int)
  | outcome (result : Option Outcome)
  | commandObjects (player : Player) (count : Nat)
  | libraryOrder (player : Player) (names : List String)
  | exileCount (cardName : String) (count : Nat)
  | zoneCount (player : Player) (zone : Zone) (cardName : Option String) (count : Int)
  | turnStep (step : TurnStep)
  deriving DecidableEq, Repr

inductive ScenarioStep where
  | play (move : Move)
  | expect (observation : Expectation)
  deriving DecidableEq, Repr

structure Scenario (α : Type) where
  source : ScenarioSource
  given : State α
  steps : List ScenarioStep
  deriving DecidableEq, Repr

def Expectation.holds [DecidableEq α] (book : Rulebook α) (s : State α) : Expectation → Bool
  | .legal p a expected => isLegal book s p a == expected
  | .priority p => s.window == .priority p && isLegal book s p .pass
  | .stack ids => s.stack.map StackObject.id == ids
  | .zone object z => (s.board.lookup object).any (·.zone == z)
  | .stats object power toughness =>
    ((s.board.lookup object).bind Object.creatureStats) == some ⟨power, toughness⟩
  | .playerCounters p k n => (s.playerCounters p).count k == n
  | .life p amount => s.life p == amount
  | .outcome result => s.outcome == result
  | .commandObjects player count =>
    ((s.board.inZone .command).filter (·.values.controller == some player)).length == count
  | .libraryOrder player names => ((s.board.inZone (.library player)).map (·.values.face.name)) == names
  | .exileCount name count => ((s.board.inZone .exile).filter (·.values.face.hasName name)).length == count
  | .zoneCount player z name count =>
    let cards := (s.board.inZone z).filter fun o =>
      (if z == .battlefield then o.values.controller == some player else o.card.owner == player) &&
      name.all (· == o.values.face.name)
    (cards.length : Int) == count
  | .turnStep step => s.step == step

inductive ScenarioResult where
  | passed
  | failed (source : ScenarioSource) (stepNumber : Nat) (step : ScenarioStep)
  deriving DecidableEq, Repr

/-- An unexpected rejection or a false assertion stops the scenario at the
one-based step index. Checking legality never performs the action. -/
def Scenario.check [DecidableEq α] (test : Scenario α) (book : Rulebook α) : ScenarioResult := Id.run do
  let mut state := test.given
  for (step, i) in test.steps.zipIdx do
    let failure := ScenarioResult.failed test.source (i + 1) step
    match step with
    | .play m =>
      let .ok next := Play.applyMove book state m | return failure
      state := next
    | .expect e => unless e.holds book state do return failure
  return .passed

namespace ScenarioSyntax

scoped macro "When " m:term:arg : term => `(ScenarioStep.play $m)
scoped macro "When " p:term:arg &"passes" &"priority" : term => `(ScenarioStep.play (Move.act $p Action.pass))
scoped macro "When " p:term:arg &"performs" a:term:arg : term => `(ScenarioStep.play (Move.act $p $a))
scoped macro "Then " p:term:arg &"may" a:term:arg : term => `(ScenarioStep.expect (.legal $p $a true))
scoped macro "Then " p:term:arg &"cannot" a:term:arg : term => `(ScenarioStep.expect (.legal $p $a false))
scoped macro "Then " &"priority" &"belongs" &"to" p:term:arg : term => `(ScenarioStep.expect (.priority $p))
scoped macro "Then " &"the" &"stack" &"is" ids:term:arg : term => `(ScenarioStep.expect (.stack $ids))
scoped macro "Then " &"object" r:term:arg &"is" "in" z:term:arg : term => `(ScenarioStep.expect (.zone $r $z))
scoped macro "Then " &"object" r:term:arg &"has" &"power" p:term:arg &"and" &"toughness" t:term:arg : term =>
  `(ScenarioStep.expect (.stats $r $p $t))
scoped macro "Then " p:term:arg &"has" &"life" n:term:arg : term => `(ScenarioStep.expect (.life $p $n))
scoped macro "Then " &"the" &"turn" &"step" &"is" st:term:arg : term => `(ScenarioStep.expect (.turnStep $st))

end ScenarioSyntax
end Qedh.Tests
