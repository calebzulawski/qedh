import Qedh.Rules.CR401Library

namespace Qedh

/-- CR 701.22a. Assign exactly the inspected cards, in any order, to two
ordered lists. No card can be omitted, invented or assigned twice. -/
def LibrarySplit.Valid (choice : LibrarySplit) (seen : List Ref) : Prop :=
  (choice.top ++ choice.bottom).Perm seen

instance LibrarySplit.decidableValid (choice : LibrarySplit) (seen : List Ref) : Decidable (choice.Valid seen) :=
  inferInstanceAs (Decidable ((choice.top ++ choice.bottom).Perm seen))

def LibrarySplit.order (choice : LibrarySplit) (middle : List Ref) : List Ref :=
  choice.top ++ middle ++ choice.bottom

theorem LibrarySplit.keep_all (seen : List Ref) : (LibrarySplit.mk seen []).Valid seen := by
  simp [Valid]

/-- A valid partition preserves every card. All unexamined cards remain
together in their previous relative order. -/
theorem LibrarySplit.order_perm (choice : LibrarySplit) (h : choice.Valid seen) (middle : List Ref) :
    (choice.order middle).Perm (seen ++ middle) := by
  unfold order
  apply List.Perm.trans _ (h.append_right middle)
  simpa [List.append_assoc] using (List.perm_append_comm (l₁ := middle) (l₂ := choice.bottom)).append_left choice.top

def State.lookAtTop (s : State α) (p : Player) (amount : Nat) : LibraryLook :=
  ⟨p,amount,(((s.baseBoard.inZone (.library p)).filter (·.card.kind == .card)).take amount).map Object.ref⟩

def PendingScry.views (batch : PendingScry) : List LibraryLook :=
  batch.chosen.map Prod.fst ++ batch.current :: batch.later

/-- Check that even a directly supplied position contains exactly the
indicated players' top cards and valid answers from the earlier seats. -/
def State.scryBatch? (s : State α) : Option (ResolutionPrompt α × PendingScry) := do
  guard (s.outcome.isNone && s.window == .resolving)
  let prompt ← s.resolutionPrompt
  let .scry batch := prompt.question | none
  let players := batch.views.map LibraryLook.player
  guard (prompt.owner == batch.current.player && !batch.current.cards.isEmpty &&
    players == (duelSeating.apnap s.active).filter players.contains &&
    batch.views.all (fun look => look.amount > 0 && look == s.lookAtTop look.player look.amount) &&
    batch.chosen.all (fun (look,choice) => decide (choice.Valid look.cards)))
  return (prompt,batch)

/-- The library you looked at is private even when another player is making
the current choice. The referee can inspect the full pending position. -/
def State.scryView? (s : State α) (viewer : Player) : Option (List Ref) := do
  let (_,batch) ← s.scryBatch?
  return (← batch.views.find? (·.player == viewer)).cards

/-- All library orders are committed before capturing any triggers. An event
identifies counts only, so its payload reveals no card names or ordering. -/
private def finishScry [DecidableEq α] (book : Rulebook α) (s : State α)
    (allChoices : List (LibraryLook × LibrarySplit)) : State α :=
  let moved := allChoices.foldl (init := s) fun st (look,choice) =>
    let middle := (s.library look.player).filter (!look.cards.contains ·)
    if look.cards.isEmpty then st else st.setLibraryOrder look.player (choice.order middle)
  let board := moved.board
  recordEventBatchOn book board moved (allChoices.map fun (look,choice) =>
    .scried look.player look.amount look.cards.length choice.bottom.length)

/-- A short library contributes every available card. An empty library
requires no choice and still scries when the requested amount is positive. -/
def collectScry [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (chosen : List (LibraryLook × LibrarySplit)) : List LibraryLook → State α
  | [] => finishScry book s chosen
  | look :: rest =>
    if look.cards.isEmpty then collectScry book s origin (chosen ++ [(look,⟨[],[]⟩)]) rest
    else {s with resolutionPrompt := some ⟨look.player,.scry ⟨chosen,look,rest⟩,origin,[]⟩}

def beginScry [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (players : List Player) (amounts : PerPlayer Nat) : State α :=
  let order := (duelSeating.apnap s.active).filter fun p => players.contains p && amounts p > 0
  collectScry book s origin [] (order.map fun p => s.lookAtTop p (amounts p))

theorem beginScry_zero [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (players : List Player) : beginScry book s origin players (.both 0) = s := by
  have zero (p : Player) : (PerPlayer.both 0 : PerPlayer Nat) p = 0 := by cases p <;> rfl
  simp [beginScry,duel_order,zero,collectScry,finishScry]

end Qedh
