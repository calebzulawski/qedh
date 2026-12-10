import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Search
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def card (f : Face Text) (p : Player) (place : Place) (pos := 0) : Card Text :=
  {printed := f,owner := p,place,position := pos}
private def spell (ops : List (Instruction [])) : Card Text :=
  card {name := "Search spell",types := [.sorcery],abilities := [.text (.spell {instructions := ops})]} .one (.stack .one)
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def witness : Face Text := {
  name := "Observer", types := [.enchantment]
  abilities := [.text (.triggered (.searches .everyone .library) {}),
    .text (.triggered (.reveals .everyone .any) {})]}
private def events (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ e _ => some e | _ => none

/-- CR 701.23a/d/e. An unqualified search of a short library requires
every card. Looking, finding, and explicitly revealing are different events. -/
theorem quantity_and_reveal : (do
    let run := fun (reveal : Bool) => do
      let spec : SearchSpec [] := {quantity := .exactly 3}
      let op := Instruction.bindSearch spec fun found => if reveal then .revealCards .controller found else .nothing
      let s : State Text := {cards := [spell [op],card grizzlyBears .one .library 4,card forest .one .library 1,
        card witness .two (.battlefield .two),card forest .two .library]}
      let searching ← replay book s passes
      let view ← searching.searchOptionsFor? .one
      guard ((searching.searchOptionsFor? .two).isNone && view.examined == [r 2,r 1] && view.minimum == 2 &&
        view.maximum == 2 && (play? book searching (.findCards .one [r 2])).isNone &&
        (play? book searching (.findCards .one [r 1,r 1])).isNone &&
        (play? book searching (.findCards .one [r 1,r 4])).isNone &&
        (play? book searching (.findCards .two [r 1,r 2])).isNone)
      let done ← play? book searching (.findCards .one [r 1,r 2])
      return (events done,done.library .one)
    return (← run false,← run true)) =
    some (([.searched .one (.library .one)],[r 2,r 1]),
      ([.searched .one (.library .one),.revealed .one (r 1),.revealed .one (r 2)],[r 2,r 1])) := by decide

private def namedSearch (zone : PrivateZone) (known : Ref) := do
  let spec : SearchSpec [] := {
    zone := .ofPlayer zone .controller, quality := .sameNameAs (.specific known), quantity := .all}
  let s : State Text := {cards := [spell [.search spec .nothing],card grizzlyBears .one .hand,
    card grizzlyBears .one .graveyard,card grizzlyBears .one .graveyard 1,card grizzlyBears .one .library,
    card grizzlyBears .one .library 1,card forest .one .library 2]}
  replay book s passes

/-- The Splinter and Lobotomy examples in CR 701.23b/c. A public graveyard
requires all matches. A hidden library permits any subset, and a missing
name still permits the player to inspect the entire searched zone. -/
theorem hidden_and_public_qualities : (do
    let gy ← namedSearch .graveyard (r 1)
    let lib ← namedSearch .library (r 1)
    let hand ← namedSearch .hand (r 1)
    let unnamed ← namedSearch .library (r 80)
    let view ← unnamed.searchOptionsFor? .one
    return ((play? book gy (.findCards .one [r 2])).isNone &&
      (play? book gy (.findCards .one [r 2,r 3])).isSome &&
      [[],[r 4],[r 4,r 5]].all (fun found => (play? book lib (.findCards .one found)).isSome) &&
      (play? book lib (.findCards .one [r 6])).isNone && (play? book hand (.findCards .one [])).isSome &&
      view.examined == [r 4,r 5,r 6] && view.candidates.isEmpty && (play? book unnamed (.findCards .one [])).isSome)) =
    some true := by decide

private def offer := do
  let land := ObjectOperand.onlyMember (slots := [.objectsResult]) .boundObjects
  let spec : SearchSpec [] := {optional := true}
  let s : State Text := {cards := [spell [.search spec (.sequence (.putOnBattlefield land .controller)
    (.changeLife .controller 1)),.changeLife .controller 2],card giantGrowth .one .library,
    card witness .two (.battlefield .two)]}
  replay book s passes

/-- CR 701.23g. The only available card is an instant that cannot enter the
battlefield. Declining keeps the library private. Accepting conducts the
search and continues past the impossible instruction. -/
theorem optional_with_impossible_followup : (do
    let offered ← offer
    guard (Play.decision offered book == .offerSearch .one (.library .one) &&
      (offered.searchOptionsFor? .one).isNone && (play? book offered (.acceptSearch .two true)).isNone)
    let declined ← play? book offered (.acceptSearch .one false)
    let searching ← play? book offered (.acceptSearch .one true)
    let done ← play? book searching (.findCards .one [r 1])
    return (declined.life.one,events declined,done.life.one,events done,done.library .one)) =
    some (22,[],23,[.searched .one (.library .one)],[r 1]) := by decide

private def pool := List.replicate 7 (Mana.colored .green)
private def restricted : State Text := {mana := ⟨pool,[]⟩, cards := [
  card untamedWilds .one (.stack .one), card panglacialWurm .one .library 1,
  card grizzlyBears .one .library 2,card forest .one .library 3,card grizzlyBears .one .library 4,
  card panglacialWurm .one .library 5,card forest .one .library 6,
  card avenMindcensor .two (.battlefield .two),card witness .two (.battlefield .two)]}
private def castWurm (i : Nat) := Move.act .one (.cast (r i) []) {spent := pool}

/-- The CR 701.23f replacement restricts inspection and search-time casts.
The search resumes under the newly cast spell and the shuffle uses the
whole remaining library. Only then does the Wurm resolve. -/
theorem cast_while_searching : (do
    let searching ← replay book restricted passes
    let view ← searching.searchOptionsFor? .one
    guard (view.examined == [r 1,r 2,r 3,r 4] && view.candidates == [r 3] &&
      events searching == [.searched .one (.library .one)] &&
      (play? book searching (.findCards .one [r 6])).isNone && (play? book searching (castWurm 5)).isNone &&
      (play? book searching (.act .one .pass)).isNone && (play? book searching (.act .two .pass)).isNone)
    let cast ← play? book searching (castWurm 1)
    guard (cast.window == .searching .one .one && cast.stack.length == 2 && cast.mana.one.isEmpty &&
      (← cast.searchOptionsFor? .one).examined == [r 2,r 3,r 4])
    let shuffle ← play? book cast (.findCards .one [r 3])
    guard (Play.decision shuffle book == .shuffleOutcome .one &&
      (shuffle.board.lookup (r 3).next).any (·.zone == .battlefield))
    let done ← play? book shuffle (.shuffleOutcome [r 6,r 2,r 5,r 4])
    let [searchEvent] := done.waiting | none
    guard (done.stack.length == 1 && (done.board.lookup (r 0).next).any (·.zone == .graveyard .one))
    let endPos ← replay book done ([.stackTriggers .two [.plain searchEvent.id []]] ++ passes ++ passes)
    return (endPos.library .one, (endPos.board.lookup (r 1).next.next).map Object.zone)) =
    some ([r 6,r 2,r 5,r 4],some .battlefield) := by decide

/-- CR 118.12b. Accepting a qualified search and finding nothing still
executes its conditional instructions. Declining leaves those instructions unused. -/
theorem accepted_without_finding : (do
    let spec : SearchSpec [] := {optional := true, quality := .matching (.hasType .land)}
    let s : State Text := {cards := [spell [.search spec (.changeLife .controller 3)],card forest .one .library]}
    let offered ← replay book s passes
    let declined ← play? book offered (.acceptSearch .one false)
    let searched ← replay book offered [.acceptSearch .one true,.findCards .one []]
    return (declined.life.one,searched.life.one,searched.library .one)) = some (20,23,[r 1]) := by decide

/-- CR 701.24b. The search binds the actual found references. They remain
in the library during the shuffle and are placed only after it completes. -/
theorem hold_found_through_shuffle : (do
    let op := Instruction.bindSearch (slots := []) {} fun found =>
      .sequence (.shuffleLibrary .controller .controller (.exceptFound found)) (.putInLibrary found .bottom)
    let s : State Text := {cards := [spell [op],card forest .one .library,card grizzlyBears .one .library 1,
      card forest .one .library 2,card widespreadPanic .two (.battlefield .two)]}
    let shuffle ← replay book s (passes ++ [.findCards .one [r 2]])
    guard (shuffle.library .one == [r 1,r 2,r 3] && (play? book shuffle (.shuffleOutcome [r 2,r 1,r 3])).isNone)
    let done ← play? book shuffle (.shuffleOutcome [r 3,r 2,r 1])
    return (done.library .one,events done)) = some ([r 3,r 1,r 2],[.libraryShuffled ⟨.one,.one,.spell (r 0),.one⟩]) := by decide

/-- Searching another player's library opens it to the searcher and
distinguishes triggers for searching one's own library. -/
theorem search_someone_elses_library : (do
    let own : Face Text := {witness with abilities := [.text (.triggered (.searches .everyone .library true) {})]}
    let spec : SearchSpec [] := {zone := .fixed (.library .two),quality := .matching (.hasType .land)}
    let s : State Text := {
      cards := [spell [.search spec .nothing],card forest .two .library,
      card witness .two (.battlefield .two),card own .two (.battlefield .two),card panglacialWurm .one .library]
      mana := ⟨pool,[]⟩}
    let opened ← replay book s passes
    let view ← opened.searchOptionsFor? .one
    guard ((opened.searchOptionsFor? .two).isNone && (play? book opened (castWurm 4)).isNone)
    let done ← play? book opened (.findCards .one [r 1])
    return (view.examined,events done)) = some ([r 1],[.searched .one (.library .two)]) := by decide

#guard (do
  let offered ← offer
  let searching ← replay book restricted passes
  let cast ← play? book searching (castWurm 1)
  let loaded ← (XMage.roundTripState cast).toOption
  return (← (XMage.roundTripState offered).toOption) == offered && loaded == cast &&
    (play? book loaded (.findCards .one [r 3])).isSome) == some true

private def instant (name : String) (value : Nat) : Face Text :=
  {name,types := [.instant],cost := some {generic := value}}

private def foresightPosition (restricted : Bool) : State Text := {
  cards := [card firemindsForesight .one (.stack .one),card (instant "Three" 3) .one .library,
    card (instant "Two" 2) .one .library 1,card giantGrowth .one .library 2,
    card panglacialWurm .one .library 3,card (instant "Another three" 3) .one .library 4,
    card panglacialWurm .one .library 5,card witness .two (.battlefield .two),
    card widespreadPanic .two (.battlefield .two)] ++
    (if restricted then [card avenMindcensor .two (.battlefield .two)] else [])
  mana := ⟨pool,[]⟩}

/-- CR 701.23h. Firemind's Foresight has three printed searches and one
shuffle. The restricted portion persists across a search-time cast. A single
accepted allocation binds the three different results for reveal and movement. -/
theorem foresight_searches_once : (do
    let opened ← replay book (foresightPosition true) passes
    let .findCardGroups .one opts := Play.decision opened book | none
    let inspected := [r 1,r 2,r 3,r 4]
    guard (opts.all (·.examined == inspected) && opts.map SearchOptions.candidates == [[r 1],[r 2],[r 3]] &&
      events opened == [.searched .one (.library .one)] && (opened.combinedSearchFor? .two).isNone &&
      (play? book opened (.findCards .one [r 1])).isNone &&
      (play? book opened (.findCardGroups .two [[r 1],[r 2],[r 3]])).isNone &&
      (play? book opened (.findCardGroups .one [[r 5],[],[]])).isNone &&
      (play? book opened (.findCardGroups .one [[r 2],[r 1],[]])).isNone &&
      (play? book opened (.findCardGroups .one [[],[]])).isNone && (play? book opened (castWurm 6)).isNone)
    let cast ← play? book opened (castWurm 4)
    let (_,search) ← cast.combinedSearchFor? .one
    guard ((search.options cast.board).all (·.examined == [r 1,r 2,r 3]))
    let shuffle ← play? book cast (.findCardGroups .one [[r 1],[r 2],[r 3]])
    guard (Play.decision shuffle book == .shuffleOutcome .one && shuffle.library .one == [r 5,r 6] &&
      [1,2,3].all (fun i => (shuffle.board.lookup (r i).next).any (·.zone == .hand .one)))
    let done ← play? book shuffle (.shuffleOutcome [r 6,r 5])
    return (done.stack.length,done.library .one,events done)) = some (1,[r 6,r 5],
      [.searched .one (.library .one),.revealed .one (r 1),.revealed .one (r 2),.revealed .one (r 3),
       .libraryShuffled ⟨.one,.one,.spell (r 0),.one⟩]) := by decide +kernel

#guard (do
  let opened ← replay book (foresightPosition true) passes
  let cast ← play? book opened (castWurm 4)
  let loaded ← (XMage.roundTripState cast).toOption
  return loaded == cast && (play? book loaded (.findCardGroups .one [[r 1],[],[r 3]])).isSome) == some true

private def pairSearch (a b : SearchSpec []) (middle final : Instruction []) : State Text :=
  {cards := [spell [.sequence (.search a .nothing) (.sequence middle (.search b .nothing)),final],
    card forest .one .library,card witness .two (.battlefield .two),card forest .two .library]}

/-- An overlapping Forest and unrestricted request cannot use one Forest
twice. With a short library either request can get it, but both cannot fail.
The public move keeps intervening instructions in their original position. -/
theorem overlapping_requests : (do
    let open_ ← replay book (pairSearch {} {quality := .matching (.hasType .land)}
      (.changeLife .controller 3) (.shuffleLibrary .controller .controller)) passes
    let two := fun (gs : List (List Ref)) => play? book open_ (.findCardGroups .one gs)
    let first ← two [[r 1],[]]
    let second ← two [[],[r 1]]
    return (first.life.one,second.life.one,events first,(two [[r 1],[r 1]]).isNone,(two [[],[]]).isNone)) =
    some (23,23,[.searched .one (.library .one)],true,true) := by decide

/-- Two unqualified requests collectively exhaust a short library. Reversing
the allocation is legal even though the card would fit either request. -/
theorem two_quantities : (do
    let s ← replay book (pairSearch {} {} .nothing (.shuffleLibrary .controller .controller)) passes
    return ([ [[r 1],[]], [[],[r 1]] ].all (fun gs => (play? book s (.findCardGroups .one gs)).isSome) &&
      (play? book s (.findCardGroups .one [[],[]])).isNone)) = some true := by decide

/-- Searches without a common shuffle, searches divided by a shuffle, and
searches of different libraries keep their own events. A shuffle inside a result body is a boundary. -/
theorem separate_searches : (do
    let next := Instruction.shuffleLibrary (slots := []) .controller .controller
    let noShuffle ← replay book (pairSearch {} {} .nothing .nothing) (passes ++ [.findCards .one [r 1]])
    let intervenes ← replay book (pairSearch {} {} next next) (passes ++ [.findCards .one [r 1]])
    let other ← replay book (pairSearch {} {zone := .fixed (.library .two)} .nothing next)
      (passes ++ [.findCards .one [r 1]])
    let nested : State Text := {cards := [spell [.search {} (.shuffleLibrary .controller .controller),
      .search {} .nothing,next],card witness .two (.battlefield .two)]}
    let inner ← replay book nested (passes ++ [.findCards .one []])
    return ([noShuffle,intervenes,inner].all (fun s => (s.searchOptionsFor? .one).isSome &&
      events s == [.searched .one (.library .one),.searched .one (.library .one)]) &&
      events other == [.searched .one (.library .one),.searched .one (.library .two)])) = some true := by decide

/-- The last result's own binder can contain the common shuffle. Both
groups are chosen before either result is used. The second result can stay
in the library through the shuffle; the operations between requests run once. -/
theorem shuffle_in_last_binder : (do
    let spec : SearchSpec [] := {quality := .matching (.hasType .land)}
    let first := Instruction.search spec (.sequence (.setLife .controller 7)
      (.withResult (.move (.onlyMember .boundObjects) .ownersHand) .nothing))
    let last := Instruction.bindSearch spec fun found =>
      .sequence (.shuffleLibrary .controller .controller (.exceptFound found)) (.putInLibrary found .bottom)
    let op := Instruction.sequence first (.sequence (.changeLife .controller 3) last)
    let s : State Text := {cards := [spell [op],card forest .one .library,card forest .one .library 1,
      card grizzlyBears .one .library 2,card forest .one .library 3,card witness .two (.battlefield .two)]}
    let top ← s.stack.head?
    -- Load a continuation just as it would have been saved before grouping was supported.
    let prior := op.apply book {s with window := .resolving} top ⟨[],rfl⟩
    let opened ← replay book s passes
    guard ((prior.searchOptionsFor? .one).isNone && (prior.combinedSearchFor? .one).isSome &&
      (play? book prior (.findCards .one [r 1])).isNone)
    let gs := Move.findCardGroups .one [[r 1],[r 2]]
    let shuffling ← play? book opened gs
    let loaded ← play? book prior gs
    guard (loaded.life == shuffling.life && loaded.library .one == shuffling.library .one &&
      shuffling.life.one == 10 && (shuffling.board.lookup (r 1).next).any (·.zone == .hand .one) &&
      (play? book shuffling (.shuffleOutcome [r 3,r 2,r 4])).isNone)
    let endPos ← play? book shuffling (.shuffleOutcome [r 2,r 4,r 3])
    return (endPos.library .one,events endPos)) = some ([r 4,r 3,r 2],[.searched .one (.library .one)]) := by decide +kernel

/-- Every quality in Firemind's Foresight may fail, even when a match is
present. The same shuffle follows whichever groups the searcher leaves empty. -/
theorem omit_all_three : (do
    let opened ← replay book (foresightPosition false) passes
    let shuffle ← play? book opened (.findCardGroups .one [[],[],[]])
    return (Play.decision shuffle book,shuffle.library .one,events shuffle)) =
    some (.shuffleOutcome .one,[r 1,r 2,r 3,r 4,r 5,r 6],[.searched .one (.library .one)]) := by decide

/-- A search and shuffle of Bob's library intervene between two requests
for Alice's library. Bob receives his own private decision and shuffle. -/
theorem interleaved_libraries : (do
    let mine : SearchSpec [] := {quality := .matching (.hasType .land)}
    let observeShuffle : Face Text := {witness with abilities := [.text (.triggered (.shuffles .everyone) {})]}
    let theirs : SearchSpec [] := {searcher := .specified .two,zone := .fixed (.library .two)}
    let s : State Text := {cards := [spell [.search mine .nothing,.search theirs .nothing,
      .shuffleLibrary (.specified .two) (.specified .two),.search mine .nothing,.shuffleLibrary .controller .controller],
      card forest .one .library,card forest .two .library,card witness .two (.battlefield .two),
      card observeShuffle .two (.battlefield .two)]}
    let alice ← replay book s passes
    let (_,search) ← alice.combinedSearchFor? .one
    guard (search.requests.length == 2 && events alice == [.searched .one (.library .one)])
    let bob ← play? book alice (.findCardGroups .one [[],[r 1]])
    guard ((bob.combinedSearchFor? .one).isNone && (← bob.searchOptionsFor? .two).examined == [r 2])
    let done ← play? book bob (.findCards .two [r 2])
    return (events done)) = some [.searched .one (.library .one),.searched .two (.library .two),
      .libraryShuffled ⟨.two,.two,.spell (r 0),.one⟩,.libraryShuffled ⟨.one,.one,.spell (r 0),.one⟩] := by decide

/-- CR 701.20b/c. Two reveal instructions on the same found card each
trigger while it remains the same object in the library. A stale generation
and a token cannot stand in for that card in an instruction to reveal cards. -/
theorem repeated_reveal : (do
    let op := Instruction.bindSearch (slots := []) {} fun found =>
      .sequence (.revealCards .controller found) (.revealCards .controller found)
    let token : Card Text := {card forest .one .library 1 with kind := .token}
    let s : State Text := {cards := [spell [op],card forest .one .library,card witness .two (.battlefield .two)]}
    let opened ← replay book s passes
    let selected ← play? book opened (.findCards .one [r 1])
    let before := {selected with cards := selected.cards ++ [token]}
    let again := revealCards book before .one [r 1,(r 1).next,r 3,r 1]
    return (selected.library .one,again.cards == before.cards,events again)) =
    some ([r 1],true,[.searched .one (.library .one),.revealed .one (r 1),.revealed .one (r 1),
      .revealed .one (r 1)]) := by decide

end Qedh.Tests.Search
