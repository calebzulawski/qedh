import Qedh.Rules.CR404Graveyard
import Qedh.Rules.CR401Library

namespace Qedh

/-- A multiplier replaces the amount once for each applicable static ability. -/
def Board.millFactor [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player) : Nat :=
  (board.flatMap fun o => o.values.face.abilities.flatMap fun a =>
    match o.activeText? book a with
    | some (.staticRules rules) => rules.millMultipliers.filterMap fun (who,n) =>
        if who.includes o.controllerOrOwner p then some n else none
    | _ => []).foldl Nat.mul 1

/-- CR 701.17a/b. Mandatory milling takes the available prefix after replacements.
Electing or paying to mill requires the originally requested number to be available. -/
def Board.millPrefix (board : Board α) (p : Player) (amount : Nat) : List Ref :=
  (((board.inZone (.library p)).filter (·.card.kind == .card)).take amount).map Object.ref

def State.canMill (s : State α) (p : Player) (amount : Nat) : Bool :=
  amount ≤ s.librarySize p

theorem Board.millPrefix_size (b : Board α) (p : Player) (n : Nat) :
    (b.millPrefix p n).length = min n ((b.inZone (.library p)).countP (·.card.kind == .card)) := by
  simp [millPrefix, List.countP_eq_length_filter]

theorem State.canMill_iff (s : State α) (p : Player) (n : Nat) :
    s.canMill p n = true ↔ (s.baseBoard.millPrefix p n).length = n := by
  simp [canMill, State.librarySize, Board.millPrefix_size]
  omega

/-- CR 701.17c. Only the immediate public successor belongs in the result binder. -/
def State.millArrivals (s : State α) (refs : List Ref) : List Ref :=
  let board := s.board
  refs.filterMap fun old => (board.lookup old.next).bind fun o => if o.zone.isPublic then some old.next else none

theorem State.mem_millArrivals (s : State α) (refs : List Ref) (r : Ref) :
    r ∈ s.millArrivals refs ↔ ∃ old ∈ refs, s.publicSuccessor? old = some r := by
  simp [millArrivals, State.publicSuccessor?, List.mem_filterMap, Bind.bind, Option.bind]

/-- All libraries leave the old position together. Queue each player's mill occurrence
after every destination is established, independently of the chosen graveyard order. -/
def finishMill [DecidableEq α] (book : Rulebook α) (s : State α) (selected ordered : List Ref) : State α := Id.run do
  if selected.isEmpty then return s
  let before := s.board
  let leaving := selected.eraseDups.filter fun r => (before.lookup r).any fun o =>
    o.card.kind == .card && o.zone == .library o.card.owner
  return moveAndRecordByOwner book s before leaving ordered .cardsMilled

def continueMill [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (selected ordered : List Ref) (orders : List (Player × List Ref)) (body : Option SelectionBody) : State α :=
  match orders with
  | [] => finishMill book s selected ordered
  | (owner,cards) :: rest =>
    let use := if rest.isEmpty && ordered.isEmpty && body.isNone then
      (if cards == selected then GraveyardOrderUse.move else .mill selected)
      else .millBatch selected ordered rest body
    {s with resolutionPrompt := some ⟨owner,.graveyardOrder cards use,origin,[]⟩}

def millSelection [DecidableEq α] (book : Rulebook α) (board : Board α)
    (players : List Player) (n : Nat) : List Ref :=
  players.eraseDups.flatMap fun p => board.millPrefix p (n * board.millFactor book p)

def beginMill [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (players : List Player) (n : Nat) (body : Option SelectionBody := none) : State α × List Ref :=
  let board := s.board
  let selected := millSelection book board players n
  (continueMill book s origin selected [] (graveyardOrders s.active board selected) body, selected)

/-- Mill for one player. If an earlier instruction is awaiting an answer,
keep this instruction on the same resolution continuation. -/
def mill [DecidableEq α] (origin : StackObject α) (n : Nat) (st : State α) (p : Player)
    (book : Rulebook α := .empty) : State α :=
  match st.resolutionPrompt with
  | none => (beginMill book st origin [p] n).1
  | some prompt =>
    let later : BoundInstruction := ⟨[], .millCards (.one (.specified p)) n, ⟨[],rfl⟩, none⟩
    {st with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ [later]}}

end Qedh
