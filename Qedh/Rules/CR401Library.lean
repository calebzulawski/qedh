import Qedh.Rules.CR603Events
import Qedh.Rules.CR102Players

namespace Qedh

/-- The referee's ordered view of the library, with the top card first. -/
def State.library (s : State α) (owner : Player) : List Ref :=
  (s.baseBoard.inZone (.library owner)).map Object.ref

/-- CR 401.3. The count is available independently of who asks. -/
def State.librarySize (s : State α) (owner : Player) : Nat :=
  (s.baseBoard.inZone (.library owner)).countP (·.card.kind == .card)

/-- CR 401.4/7. The caller supplies the ordered arrivals. A depth larger
than the number of remaining cards puts the whole group at the bottom. -/
def LibraryPosition.insert (position : LibraryPosition Nat) (arriving prior : List β) : List β :=
  match position with
  | .bottom => prior ++ arriving
  | .belowTop n => prior.take n ++ arriving ++ prior.drop n

theorem LibraryPosition.deep_is_bottom (arriving prior : List β) (h : prior.length ≤ n) :
    (LibraryPosition.belowTop n).insert arriving prior = prior ++ arriving := by
  simp [insert,List.take_of_length_le h,List.drop_of_length_le h]

/-- Printed positions are one-based. The top card has zero cards above it. -/
def LibraryPosition.nthFromTop (n : Nat) : LibraryPosition Nat := .belowTop (n - 1)

theorem LibraryPosition.nth_beyond_library (arriving prior : List β) (h : prior.length < n) :
    (nthFromTop n).insert arriving prior = prior ++ arriving :=
  deep_is_bottom arriving prior (by omega)

/-- Change only position fields within this library. A reorder keeps every
physical slot, incarnation, and characteristic in the game. -/
def State.setLibraryOrder (s : State α) (p : Player) (order : List Ref) : State α :=
  {s with cards := s.cards.zipIdx.map fun (c,i) =>
    if !c.ceased && c.place.zone c.owner == .library p then
      {c with position := order.idxOf ⟨i,c.generation⟩}
    else c}

theorem State.card_after_library_order (s : State α) (p : Player) (order : List Ref)
    (i : Nat) (card : Card α) (h : s.cards[i]? = some card) :
    (s.setLibraryOrder p order).cards[i]? = some
      (if !card.ceased && card.place.zone card.owner == .library p then
        {card with position := order.idxOf ⟨i,card.generation⟩} else card) := by
  simp [setLibraryOrder, List.getElem?_zipIdx, h]

private def State.renewLibraryCards (s : State α) (renewing : List Ref) : State α :=
  if renewing.isEmpty then s else
    let board := s.board
    let remembered := s.rememberSources board renewing
    let old := if s.window == .resolving then (renewing.filterMap board.lookup) ++ s.resolutionDepartures
      else s.resolutionDepartures
    let changed := renewing.foldl (fun st r => st.edit r fun c =>
      c.enter c.place c.position (objectTimestamp := s.nextEffectTimestamp)) remembered
    let scopes := changed.inspections.map fun scope => {scope with cards := scope.cards.filter (!renewing.contains ·)}
    {changed with inspections := scopes, resolutionDepartures := old}

/-- CR 701.20d–e. A reordered inspected card loses its incarnation.
This is a change of identity within the library rather than a zone event. -/
def State.renewInspectedLibraryCards (s : State α) (p : Player) (participants : List Ref) : State α :=
  if !participants.any s.hasInspection then s else
    s.renewLibraryCards ((s.library p).filter fun r => participants.contains r && s.hasInspection r)

/-- A deterministic placement only reorders a selected card if it crosses
another existing card. Include the cards inspected by this placement. -/
def State.renewReorderedLibraryCards (s : State α) (p : Player) (prior participants : List Ref)
    (lookedAt : List Ref := []) : State α :=
  let inspected := fun r => s.hasInspection r || lookedAt.contains r
  if !participants.any inspected then s else
    let current := s.library p
    let reordered := current.filter fun r =>
      participants.contains r && inspected r && prior.contains r && prior.any fun other =>
        current.contains other && (decide (prior.idxOf r < prior.idxOf other) !=
          decide (current.idxOf r < current.idxOf other))
    s.renewLibraryCards reordered

private def PlannedZoneMove.libraryArrival? (move : PlannedZoneMove) (s : State α) : Option Ref := do
  guard (move.destination == .library)
  let c ← s.cards[move.object.slot]?
  guard (!c.ceased && c.place == .library &&
    (c.generation == move.object.generation || c.generation == move.object.next.generation))
  return ⟨move.object.slot, c.generation⟩

/-- Commit one common plan. Within every ordered destination the selected
cards arrive in the stated order. Other objects keep their relative order. -/
private def relocateBatch (s : State α) (before : Board α) (moves : List PlannedZoneMove)
    (topFirst : List Ref) (position : LibraryPosition Nat) : State α := Id.run do
  let ordered := topFirst.filterMap fun r => moves.find? (·.object == r)
  let others := moves.filter (!topFirst.contains ·.object)
  let moved := (others ++ ordered.reverse).foldl (fun st move =>
    st.moveToTop move.object move.destination (before := some before)) s
  let arrivals := (ordered ++ others).filterMap (·.libraryArrival? moved)
  if arrivals.isEmpty then return moved
  return [Player.one,.two].foldl (init := moved) fun st owner =>
    let library := st.library owner
    let members := arrivals.filter library.contains
    if members.isEmpty then st else
      let placed := st.setLibraryOrder owner (position.insert members (library.filter (!members.contains ·)))
      placed.renewReorderedLibraryCards owner (s.library owner) members

/-- CR 400.7j, 401.4, 404.3. Publish the whole event after the moves and
ordering are complete. The continuation's public references identify the
first arrivals, including when a second effect has already moved them. -/
def commitZoneMoves [DecidableEq α] (book : Rulebook α) (s : State α) (moves : List PlannedZoneMove)
    (topFirst : List Ref) (position : LibraryPosition Nat) : State α × List Ref :=
  if moves.isEmpty then (s, []) else
    let before := s.board
    let positioned := relocateBatch s before moves topFirst position
    let refs := moves.map (·.object)
    let board := positioned.board
    let publicArrivals := refs.filterMap fun r =>
      (board.lookup r.next).filter (·.zone.isPublic) |>.map (·.ref)
    (recordDepartures book before positioned refs, publicArrivals)

/-- Move a group for a later shuffle without asking for its temporary order.
Return the first library arrivals, including same-library relocations. -/
def moveIntoLibraries [DecidableEq α] (book : Rulebook α) (s : State α) (objects : List Ref) :
    State α × List Ref :=
  let before := s.board
  let moves := s.planZoneMoves before (objects.map (·, .library))
  let moving := moves.filter fun move =>
    !(move.destination == .library && (before.lookup move.object).any (·.zone == .library move.owner))
  let positioned := relocateBatch s before moving [] (.belowTop 0)
  let arrivals := moves.filterMap (·.libraryArrival? positioned)
  (recordDepartures book before positioned (moves.map (·.object)), arrivals)

def putOrderedInLibraries [DecidableEq α] (book : Rulebook α) (s : State α)
    (position : LibraryPosition Nat) (objects : List Ref) : State α :=
  let moves := s.planZoneMoves s.board (objects.map (·, .library))
  (commitZoneMoves book s moves objects.eraseDups position).1

/-- CR 101.4, 401.4. Gather each owner's private ordering before committing
the simultaneous movement. A singleton requires no input. -/
def arrangeLibraryGroups [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (position : LibraryPosition Nat) (ordered : List Ref) : List (Player × List Ref) → State α
  | [] => putOrderedInLibraries book s position ordered
  | (p,cards) :: rest =>
    if cards.length < 2 then arrangeLibraryGroups book s origin position (ordered ++ cards) rest
    else {s with resolutionPrompt := some ⟨p,.libraryOrder cards position ordered rest,origin,[]⟩}

def putInLibrary [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (position : LibraryPosition Nat) (objects : List Ref) : State α :=
  let before := s.board
  let eligible := objects.eraseDups.filterMap fun r => do
    let (card,destination) ← s.moveDestination? r .library (some before)
    guard (destination == .library)
    return (card.owner,r)
  let groups := (duelSeating.apnap s.active).map fun owner =>
    (owner, (eligible.filter (·.1 == owner)).map Prod.snd)
  arrangeLibraryGroups book s origin position [] groups

end Qedh
