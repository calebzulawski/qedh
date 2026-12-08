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

/-- Record departures against the shared pre-event battlefield. Return just
the objects that arrived, using the same generation for within-library moves. -/
def moveIntoLibraries [DecidableEq α] (book : Rulebook α) (s : State α) (objects : List Ref) :
    State α × List Ref := Id.run do
  let before := s.board
  let refs := objects.eraseDups
  let moved := refs.foldl (fun st r => st.moveToTop r .library (before := some before)) s
  let arrivals := refs.filterMap fun r => do
    let old ← before.lookup r
    let now ← moved.cards[r.slot]?
    guard (!now.ceased && now.place == .library && !(old.card.isToken && old.zone != .battlefield))
    let dest := if old.zone == .library old.card.owner then r else r.next
    guard (now.generation == dest.generation)
    return (r,dest)
  let leaving := arrivals.filterMap fun (old,dest) => if old == dest then none else some old
  return (recordDepartures book before (moved.rememberSources before leaving) leaving, arrivals.map Prod.snd)

def putOrderedInLibraries [DecidableEq α] (book : Rulebook α) (s : State α)
    (position : LibraryPosition Nat) (objects : List Ref) : State α := Id.run do
  let (moved,arrived) := moveIntoLibraries book s objects
  return [Player.one,.two].foldl (init := moved) fun st owner =>
    let library := st.library owner
    let members := arrived.filter library.contains
    if members.isEmpty then st else
      st.setLibraryOrder owner (position.insert members (library.filter (!members.contains ·)))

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
