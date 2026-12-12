import Qedh.Rules.CR401Library

namespace Qedh

/-- CR 701.22a, 701.25a. Assign exactly the inspected cards to two
ordered lists. No card can be omitted, invented or assigned twice. -/
def LibrarySplit.Valid (choice : LibrarySplit) (seen : List Ref) : Prop :=
  (choice.top ++ choice.rest).Perm seen

instance LibrarySplit.decidableValid (choice : LibrarySplit) (seen : List Ref) : Decidable (choice.Valid seen) :=
  inferInstanceAs (Decidable ((choice.top ++ choice.rest).Perm seen))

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

def PendingLibrarySplit.views (batch : PendingLibrarySplit) : List LibraryLook :=
  batch.chosen.map Prod.fst ++ batch.current :: batch.later

/-- Check that even a directly supplied position contains exactly the
indicated players' top cards and valid answers from the earlier seats. -/
def State.librarySplitBatch? (s : State α) :
    Option (ResolutionPrompt α × LibrarySplitAction × PendingLibrarySplit) := do
  guard (s.outcome.isNone && s.window == .resolving)
  let prompt ← s.resolutionPrompt
  let .librarySplit action batch := prompt.question | none
  let players := batch.views.map LibraryLook.player
  guard (batch.after.isSome == (action == .surveil) &&
    prompt.owner == batch.current.player && !batch.current.cards.isEmpty &&
    players == (duelSeating.apnap s.active).filter players.contains &&
    batch.views.all (fun look => look.amount > 0 && look == s.lookAtTop look.player look.amount) &&
    batch.chosen.all (fun (look,choice) => decide (choice.Valid look.cards)))
  return (prompt,action,batch)

def State.scryBatch? (s : State α) : Option (ResolutionPrompt α × PendingScry) := do
  let (prompt,.scry,batch) ← s.librarySplitBatch? | none
  return (prompt,batch)

/-- The library you looked at is private even when another player is making
the current choice. The referee can inspect the full pending position. -/
def State.librarySplitView? (s : State α) (viewer : Player) : Option (List Ref) := do
  let (_,_,batch) ← s.librarySplitBatch?
  return (← batch.views.find? (·.player == viewer)).cards

def State.scryView? (s : State α) (viewer : Player) : Option (List Ref) := do
  let (_,batch) ← s.scryBatch?
  return (← batch.views.find? (·.player == viewer)).cards

/-- All library orders are committed before capturing any triggers. An event
identifies counts only, so its payload reveals no card names or ordering. -/
private def finishScry [DecidableEq α] (book : Rulebook α) (s : State α)
    (allChoices : List (LibraryLook × LibrarySplit)) : State α :=
  let moved := allChoices.foldl (init := s) fun st (look,choice) =>
    let middle := (s.library look.player).filter (!look.cards.contains ·)
    if look.cards.isEmpty then st else
      let ordered := st.setLibraryOrder look.player (choice.order middle)
      ordered.renewReorderedLibraryCards look.player (s.library look.player) look.cards look.cards
  let board := moved.board
  recordEventBatchOn book board moved (allChoices.map fun (look,choice) =>
    .scried look.player look.amount look.cards.length choice.bottom.length)

/-- The shared partition procedure collects a whole batch before the action
commits it. An empty portion contributes its unique answer without asking. -/
def collectLibrarySplits (s : State α) (origin : StackObject α) (action : LibrarySplitAction)
    (after : Option SelectionBody) (commit : List (LibraryLook × LibrarySplit) → State α × List Ref)
    (chosen : List (LibraryLook × LibrarySplit)) : List LibraryLook → State α × List Ref
  | [] => commit chosen
  | look :: rest =>
    if look.cards.isEmpty then
      collectLibrarySplits s origin action after commit (chosen ++ [(look,⟨[],[]⟩)]) rest
    else
      ({s with resolutionPrompt := some ⟨look.player,
        .librarySplit action ⟨chosen,look,rest,after⟩,origin,[]⟩}, [])

def collectScry [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (chosen : List (LibraryLook × LibrarySplit)) (looks : List LibraryLook) : State α :=
  (collectLibrarySplits s origin .scry none (fun choices => (finishScry book s choices, [])) chosen looks).1

def beginScry [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (players : List Player) (amounts : PerPlayer Nat) : State α :=
  let order := (duelSeating.apnap s.active).filter fun p => players.contains p && amounts p > 0
  collectScry book s origin [] (order.map fun p => s.lookAtTop p (amounts p))

theorem beginScry_zero [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (players : List Player) : beginScry book s origin players (.both 0) = s := by
  have zero (p : Player) : (PerPlayer.both 0 : PerPlayer Nat) p = 0 := by cases p <;> rfl
  simp [beginScry,duel_order,zero,collectScry,collectLibrarySplits,finishScry]

end Qedh
