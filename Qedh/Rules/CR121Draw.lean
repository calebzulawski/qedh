import Qedh.Rules.CR119Life
import Qedh.Rules.CR102Players
import Qedh.Rules.CR701Actions
import Qedh.Rules.CR616Replacements
import Qedh.Rules.CR701Reveal
import Qedh.Rules.CR104Ending

namespace Qedh

variable [DecidableEq α]

def Seating.drawOrder [DecidableEq ι] (seats : Seating ι) (active : ι) (drawers : List ι) : List ι :=
  (seats.apnap active).filter drawers.contains

/-- CR 121.2d. Teams draw in turn order. A team's choice must be a
permutation of exactly its instructed members. Empty teams need no choice. -/
def Seating.teamDrawOrder? [DecidableEq ι] (seats : Seating ι) (active : ι) (drawers : List ι)
    (choices : List (List ι)) : Option (List ι) := do
  guard (seats.players.contains active && drawers.all seats.players.contains)
  let teams := ((seats.apnap active).map seats.yourTeam).eraseDups
  let expected := (teams.map (·.filter drawers.contains)).filter (!·.isEmpty)
  guard (expected.length == choices.length && (expected.zip choices).all fun (team,order) => decide (order.Perm team))
  return choices.flatten

def State.topOfLibrary? (s : State α) (p : Player) : Option Ref :=
  ((s.baseBoard.inZone (.library p)).head?).map Object.ref

/-- CR 121.5. Moving a card into hand has no draw event or empty-library penalty. -/
def State.putTopIntoHand (s : State α) (p : Player) : State α :=
  (s.topOfLibrary? p).elim s (fun r => s.moveToTop r .hand)

def State.putTopIntoHandRecording [DecidableEq α] (s : State α) (book : Rulebook α) (p : Player) : State α :=
  recordCardDepartures book s (s.putTopIntoHand p) (s.topOfLibrary? p).toList

/-- CR 121.1, 121.4. Carry the actual hand incarnation and the ordinal on
this turn. The state-based loss is checked separately before priority. -/
def performCardDraw (book : Rulebook α) (s : State α) (p : Player) : State α × Option GameEvent :=
  match s.topOfLibrary? p with
  | none => ({s with failedDraw := s.failedDraw.set p true}, none)
  | some r =>
    let moved := s.moveToTop r .hand
    let handRef := {r with generation := r.generation + 1}
    if !(moved.cards[r.slot]?).any (fun c => c.generation == handRef.generation && c.place == .hand) then (s,none)
    else
      let n := s.drawsThisTurn p + 1
      let event := GameEvent.cardDrawn p handRef n
      let counted := {moved with drawsThisTurn := s.drawsThisTurn.set p n}
      (recordEvent book (recordCardDepartures book s counted [r]) event, some event)

def State.permitsDrawCount (s : State α) (book : Rulebook α) (p : Player) (n : Nat) : Bool :=
  n == 0 || s.board.all fun o => o.values.face.abilities.all fun a => match o.activeText? book a with
    | some (.staticRules rules) => rules.drawLimits.all fun (who,limit) =>
        !who.includes o.controllerOrOwner p || s.drawsThisTurn p + n ≤ limit
    | _ => true

def State.drawReplacements (s : State α) (book : Rulebook α) : List DrawOccurrence :=
  s.board.flatMap fun o => o.values.face.abilities.zipIdx.flatMap fun (a,i) => match o.activeText? book a with
    | some (.staticRules rules) => rules.drawReplacements.zipIdx.map fun (r,j) => ⟨⟨o.ref,i,j⟩,o.controllerOrOwner,r⟩
    | _ => []

def DrawOccurrence.applies (s : State α) (p : Player) (stage : DrawStage) (e : DrawOccurrence) : Bool :=
  e.rule.affects.includes e.controller p &&
    (match e.rule.event, stage with
    | .individual, .individual => true
    | .multiple minimum, .group n => 2 ≤ n && minimum ≤ n
    | _, _ => false) &&
    match e.rule.when_ with
    | .always => true
    | .emptyHand => (s.baseBoard.inZone (.hand p)).isEmpty
    | .emptyLibrary => (s.topOfLibrary? p).isNone

private def DrawPlayer.resolve (drawer controller : Player) : DrawPlayer → Player
  | .drawer => drawer
  | .controller => controller

/-- A child draw can use each remaining replacement once. A follow-up on the
original card does not propagate to the replacement's children (CR 121.6c). -/
def DrawOccurrence.tasks (e : DrawOccurrence) (active drawer : Player) (remaining : List DrawOccurrence) (used : List DrawRuleId := []) : List DrawTask :=
  let player := DrawPlayer.resolve drawer e.controller
  e.rule.instead.flatMap fun
    | .draw who n => (duelSeating.drawOrder active (who.map player)).map fun p =>
        .attempt p (.group n) remaining .none (e.id :: used)
    | .putTopIntoHand who => [.putTopIntoHand (player who)]
    | .loseLife who n => [.loseLife (player who) n e.id.source]
    | .win who => [.win (player who)]

theorem DrawOccurrence.replaced_followUp (e : DrawOccurrence) (active drawer : Player)
    (remaining : List DrawOccurrence) (p : Player) (stage : DrawStage) (rules : List DrawOccurrence)
    (follow : DrawFollowUp) (used prior : List DrawRuleId)
    (h : DrawTask.attempt p stage rules follow used ∈ e.tasks active drawer remaining prior) :
    follow = .none := by
  obtain ⟨action,_,child⟩ := List.mem_flatMap.mp h
  cases action with
  | draw who n =>
    obtain ⟨_,_,eq⟩ := List.mem_map.mp child
    cases eq
    rfl
  | putTopIntoHand who | loseLife who n | win who => simp at child

private def DrawTask.rank : DrawTask → Nat
  | .attempt _ (.group _) rules _ _ => 2 * rules.length + 2
  | .attempt _ .individual rules _ _ => 2 * rules.length + 1
  | _ => 0

private theorem replacement_smaller (e : DrawOccurrence) (active drawer : Player)
    (rules : List DrawOccurrence) (member : e ∈ rules) (stage : DrawStage) (afterDraw : DrawFollowUp)
    (used : List DrawRuleId) (t : DrawTask) (h : t ∈ e.tasks active drawer (rules.erase e) used) :
    t.rank < (DrawTask.attempt drawer stage rules afterDraw used).rank := by
  have shorter := List.length_erase_of_mem member
  have positive := List.length_pos_of_mem member
  obtain ⟨action, _, child⟩ := List.mem_flatMap.mp h
  cases action with
  | draw who n =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp child
    cases stage <;> simp only [DrawTask.rank] <;> omega
  | putTopIntoHand who | loseLife who n | win who =>
    simp only [List.mem_singleton] at child
    subst t
    cases stage <;> simp [DrawTask.rank]

/-- Append ordered work to a suspended choice. Each sibling sees the changes
of the previous one, including changes to the hand and the turn draw count. -/
private def runTasks (s : State α) (tasks : List β) (task : β → DrawWork)
    (run : State α → β → State α) : State α :=
  match tasks with
  | [] => s
  | t :: rest =>
    if s.outcome.isSome then s else match s.drawChoice with
      | some c => {s with drawChoice := some {c with remaining := c.remaining ++ tasks.map task}}
      | none => runTasks (run s t) rest task run

/-- CR 121.2, 121.6 and 616.1. An instruction can be replaced before it
splits. Forced replacements finish immediately. Competing replacements
suspend before priority and retain the affected player's exact alternatives. -/
private def performWithin (book : Rulebook α) : (fuel : Nat) → (s : State α) → (t : DrawTask) →
    t.rank < fuel → State α
  | 0, _, _, bound => nomatch bound
  | fuel + 1, s, t, bound =>
    match t with
    | .win p => {s with outcome := s.board.effectOutcome book [] (some p)}
    | .loseLife p n source => changeLifeOn book s.board s source p (-(n : Int))
    | .putTopIntoHand p => (s.putTopIntoHandRecording book p).observeStateTriggers book
    | .attempt drawer stage rules afterDraw used => Id.run do
      if stage == .individual && !s.permitsDrawCount book drawer 1 then return s
      let live := (s.drawReplacements book).filter fun e => !used.contains e.id
      -- A previous sibling may have brought a new ability into its functioning zone.
      -- Continue from the live set in a fresh small step. A single option is forced.
      if live.any (fun e => !rules.contains e && e.applies s drawer stage) then
        let options := (replacementOptions live (·.applies s drawer stage) (fun _ => .ordinary)).map DrawOccurrence.id
        return {s with drawChoice := some ⟨drawer,.replace stage used live options,[]⟩}
      let applicable := replacementOptions rules.attach
        (fun e => e.val.applies s drawer stage && live.contains e.val) (fun _ => .ordinary)
      match applicable with
      | [chosen] =>
        let tasks := chosen.val.tasks s.active drawer (rules.erase chosen.val) used
        return runTasks s tasks.attach (fun t => .descendant t.val) fun st next =>
          performWithin book fuel st next.val (by
            have h := replacement_smaller chosen.val s.active drawer rules chosen.property stage afterDraw used next.val next.property
            omega)
      | first :: second :: rest =>
        let ids := (first :: second :: rest).map (·.val.id)
        return {s with drawChoice := some ⟨drawer,.replace stage used rules ids,[]⟩}
      | [] => match stage with
        | .group n =>
          let one := DrawTask.attempt drawer .individual rules afterDraw used
          return runTasks s (List.replicate n ()) (fun _ => .descendant one) fun st _ =>
            performWithin book fuel st one (by
              simp only [one, DrawTask.rank] at bound ⊢
              omega)
        | .individual =>
          let (next, event) := performCardDraw book s drawer
          match afterDraw, event with
          | .mayReveal, some (.cardDrawn _ card _) => return {next with drawChoice := some ⟨drawer,.reveal card,[]⟩}
          | .discardThatCard, some (.cardDrawn _ card _) => return next.discardCard card book
          | _, _ => return next

def DrawTask.perform (book : Rulebook α) (s : State α) (t : DrawTask) : State α :=
  performWithin book (t.rank + 1) s t (Nat.lt_succ_self _)

/-- The original instruction's siblings are fresh events. A rule entering
or leaving its functioning zone on one draw affects the next one. -/
private def performOriginal (book : Rulebook α) (s : State α) (p : Player) (stage : DrawStage)
    (afterDraw : DrawFollowUp) : State α :=
  let rules := s.drawReplacements book
  match stage with
  | .individual => (DrawTask.attempt p stage rules afterDraw).perform book s
  | .group n =>
    if rules.any (·.applies s p stage) then
      (DrawTask.attempt p stage rules afterDraw).perform book s
    else
      runTasks s (List.replicate n ()) (fun _ => .original p .individual afterDraw) fun st _ =>
        (DrawTask.attempt p .individual (st.drawReplacements book) afterDraw).perform book st

private def DrawWork.perform (book : Rulebook α) (s : State α) : DrawWork → State α
  | .original p stage follow => performOriginal book s p stage follow
  | .descendant task => task.perform book s

/-- CR 121.2c. The active player's entire instruction precedes the other
player's instruction, including its replacement choices. -/
def drawFor (book : Rulebook α) (s : State α) (players : List Player) (count : Nat)
    (afterDraw := DrawFollowUp.none) : State α :=
  let tasks := (duelSeating.drawOrder s.active players).map fun p =>
    DrawWork.original p (.group count) afterDraw
  runTasks s tasks id (fun st t => t.perform book st)

def applyDrawReplacement? (book : Rulebook α) (s : State α) (p : Player) (id : DrawRuleId) : Option (State α) := do
  let choice ← s.drawChoice
  guard (choice.player == p && s.outcome.isNone)
  let .replace stage used available options := choice.question | none
  guard (!used.contains id && options.contains id && (stage != .individual || s.permitsDrawCount book p 1))
  let selected ← available.find? (·.id == id)
  guard (selected.applies s p stage && (s.drawReplacements book).contains selected)
  let work := (selected.tasks s.active p (available.erase selected) used).map DrawWork.descendant
  return runTasks {s with drawChoice := none} (work ++ choice.remaining) _root_.id
    (fun st t => t.perform book st)

/-- CR 121.9. The drawer can inspect the card before deciding whether to reveal it. -/
def State.drawPreview? (s : State α) (viewer : Player) : Option (Object α) := do
  let choice ← s.drawChoice
  guard (choice.player == viewer)
  let .reveal card := choice.question | none
  let object ← s.board.lookup card
  guard (object.zone == .hand viewer)
  return object

def applyDrawReveal? (book : Rulebook α) (s : State α) (p : Player) (reveal : Bool) : Option (State α) := do
  let choice ← s.drawChoice
  guard s.outcome.isNone
  let card ← s.drawPreview? p
  let cleared := {s with drawChoice := none}
  let next := if reveal then revealCards book cleared p [card.ref] else cleared
  return runTasks next choice.remaining id (fun st t => t.perform book st)

/-- Tie a replacement decision to the resolving stack object and its next instructions. -/
def State.awaitDrawChoice (s : State α) (origin : StackObject α) (remaining : List BoundInstruction := []) : State α :=
  match s.drawChoice with
  | none => s
  | some choice => {s with resolutionPrompt := some ⟨choice.player,.drawChoice,origin,remaining⟩}

def State.draw (s : State α) (p : Player) (book : Rulebook α := .empty) : State α := drawFor book s [p] 1

theorem DrawTask.prohibited (book : Rulebook α) (s : State α) (p : Player)
    (rules : List DrawOccurrence) (follow : DrawFollowUp) (h : s.permitsDrawCount book p 1 = false) :
    (DrawTask.attempt p .individual rules follow).perform book s = s := by
  simp [DrawTask.perform,performWithin,h]

theorem drawn_card_identity (book : Rulebook α) (s : State α) (p : Player) (r : Ref)
    (top : s.topOfLibrary? p = some r) (event : GameEvent) (drew : (performCardDraw book s p).2 = some event) :
    event = .cardDrawn p {r with generation := r.generation + 1} (s.drawsThisTurn p + 1) := by
  simp only [performCardDraw,top] at drew
  split at drew <;> simp_all

theorem empty_draw_attempt (book : Rulebook α) (s : State α) (p : Player) (h : s.topOfLibrary? p = none) :
    performCardDraw book s p = ({s with failedDraw := s.failedDraw.set p true},none) := by
  simp [performCardDraw,h]

end Qedh
