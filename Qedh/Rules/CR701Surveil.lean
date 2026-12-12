import Qedh.Rules.CR701Scry
import Qedh.Rules.CR404Graveyard

namespace Qedh

/-- CR 701.25a/d. Commit the chosen moves against one board, then arrange
the cards left on top. Only actual graveyard arrivals are bound for later
instructions. Exposure of those cards comes from their public destination. -/
def finishSurveil [DecidableEq α] (book : Rulebook α) (s : State α)
    (choices : List (LibraryLook × LibrarySplit)) : State α × List Ref :=
  if choices.isEmpty then (s, []) else Id.run do
    let toMove := choices.flatMap (·.2.rest)
    let moved := if toMove.isEmpty then s else moveGroupToGraveyard s s.board toMove toMove
    let arranged := choices.foldl (init := moved) fun state (look,split) =>
      if look.cards.isEmpty then state else
        let middle := (state.library look.player).filter (!split.top.contains ·)
        let ordered := state.setLibraryOrder look.player (split.top ++ middle)
        ordered.renewReorderedLibraryCards look.player (s.library look.player) split.top look.cards
    let board := arranged.board
    let arrivals := choices.map fun (look,split) =>
      let cards := split.rest.filterMap fun old => do
        let o ← board.lookup old.next
        guard (o.zone == .graveyard look.player)
        return o.ref
      (look,cards)
    let events := arrivals.map fun (look,cards) =>
      GameEvent.surveilled look.player look.cards.length cards
    let after := recordCardDepartures book s arranged toMove
    return (recordEventBatchOn book after.board after events, arrivals.flatMap Prod.snd)

def collectSurveil [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (after : SelectionBody) (chosen : List (LibraryLook × LibrarySplit)) (looks : List LibraryLook) :
    State α × List Ref :=
  collectLibrarySplits s origin .surveil (some after) (finishSurveil book s) chosen looks

/-- Every positive allowance is independently optional. Enumerate the
distinct totals because the selected total determines the inspected portion. -/
def additionalSurveilTotals (sources : List Nat) : List Nat :=
  sources.foldl (init := [0]) fun sums n => (sums ++ sums.map (· + n)).eraseDups

private def State.surveilAllowances [DecidableEq α] (s : State α) (book : Rulebook α)
    (p : Player) : List Nat :=
  s.board.flatMap fun object =>
    if object.values.controller != some p then [] else
      object.values.face.abilities.filterMap fun a => do
        let .staticRules rules ← object.activeText? book a | none
        guard (rules.additionalSurveilCards > 0)
        return rules.additionalSurveilCards

/-- CR 701.25b. Each player chooses a total from their active allowances.
All cards in that enlarged portion participate in the same partition. -/
def prepareSurveil [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (after : SelectionBody) (chosen : List (Player × Nat)) :
    List (Player × Nat) → State α × List Ref
  | [] => collectSurveil book s origin after [] (chosen.map fun (p,n) => s.lookAtTop p n)
  | (player, base) :: remaining =>
    let allowances := s.surveilAllowances book player
    if allowances.isEmpty || base ≥ s.librarySize player then
      prepareSurveil book s origin after (chosen ++ [(player,base)]) remaining
    else
      let menu := (additionalSurveilTotals allowances).map fun extra =>
        let next := chosen ++ [(player,base + extra)]
        let bound : BoundInstruction :=
          ⟨after.slots, .continueSurveil next remaining after.op, after.outer, after.sticker⟩
        (extra, ChoiceContinuation.instructions [bound])
      ({s with resolutionPrompt := some ⟨player,.instructionChoice (.numberMenu ⟨menu⟩),origin,[]⟩}, [])

/-- CR 701.25c. Remove zero-count actions before consulting any allowances. -/
def beginSurveil [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (players : List Player) (amounts : PerPlayer Nat) (after : SelectionBody) : State α × List Ref :=
  let order := (duelSeating.apnap s.active).filter fun p => players.contains p && amounts p > 0
  prepareSurveil book s origin after [] (order.map fun p => (p,amounts p))

theorem beginSurveil_zero [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (players : List Player) (after : SelectionBody) :
    beginSurveil book s origin players (.both 0) after = (s, []) := by
  have zero (p : Player) : (PerPlayer.both 0 : PerPlayer Nat) p = 0 := by cases p <;> rfl
  simp [beginSurveil,duel_order,zero,prepareSurveil,collectSurveil,collectLibrarySplits,finishSurveil]

end Qedh
