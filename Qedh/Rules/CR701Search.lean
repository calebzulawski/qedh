import Qedh.Rules.CR603Events
import Qedh.Rules.CR107Numbers

namespace Qedh

def SearchSpec.resolve? (spec : SearchSpec slots) (s : State α) (origin : StackObject α)
    (targets : TargetBindings slots) : Option (Player × SearchPlan) := do
  let actor ← spec.searcher.resolve s origin targets
  let zone ← match spec.zone with
    | .fixed z => some z
    | .ofPlayer kind who => (who.resolve s origin targets).map kind.ofPlayer
  let manaValue := fun (which : ObjectOperand slots) =>
    (which.information? s origin targets).map Object.manaValue
  let quality := match spec.quality with
    | .fixed criterion => criterion
    | .sameNameAs which =>
      let names := ((which.information? s origin targets).map (·.values.face.rulesNames)).getD []
      if names.isEmpty then .undefined else .matching (.nameIn names)
    | .sameManaValueAs which => (manaValue which).elim .undefined fun n => .matching (.manaValue n)
    | .sameManaValueAmong which filter =>
      (manaValue which).elim .undefined fun n => .matching (.both filter (.manaValue n))
  return (actor,⟨zone,quality,spec.quantity⟩)

/-- A token or spell copy can be in a library transiently before a priority
checkpoint. It does not occupy one of the cards a search may examine. -/
def SearchPlan.cards (plan : SearchPlan) (board : Board α) : Board α :=
  (board.inZone plan.zone).filter (·.card.kind == .card)

/-- CR 701.23f. Library search caps restrict which cards may be examined
by the searching player. The searched zone keeps its identity. -/
def SearchPlan.open [DecidableEq α] (plan : SearchPlan) (board : Board α) (book : Rulebook α) (actor : Player) :
    OpenSearch := Id.run do
  if plan.zone.kind != .library then return ⟨plan,none⟩
  let limits := board.flatMap fun o => o.values.face.abilities.flatMap fun a =>
    match o.activeText? book a with
    | some (.staticRules rules) => rules.librarySearchLimits.filterMap fun (who,n) =>
      if who.includes o.controllerOrOwner actor then some n else none
    | _ => []
  let portion := limits.min?.map fun n => ((plan.cards board).take n).map Object.ref
  return ⟨plan,portion⟩

/-- A player's view during a search distinguishes everything they may look
at from the matching cards they may actually find. -/
structure SearchOptions where
  zone : Zone
  examined : List Ref
  candidates : List Ref
  minimum : Nat
  maximum : Nat
  deriving DecidableEq, Repr

def SearchPlan.bounds (plan : SearchPlan) (available : Nat) : Nat × Nat :=
  let maximum := match plan.quantity with
    | .exactly n | .upTo n => min n available
    | .all => available
  let mayFindFewer := (!plan.zone.isPublic && plan.quality != .anyCard) ||
    (match plan.quantity with | .upTo _ => true | _ => false)
  (if mayFindFewer then 0 else maximum, maximum)

def SearchCriterion.accepts (b : Board α) (o : Object α) : SearchCriterion → Bool
  | .anyCard => true
  | .matching f => f.matches b o
  | .undefined => false

def OpenSearch.options (search : OpenSearch) (board : Board α) : SearchOptions :=
  let plan := search.plan
  let examined := (plan.cards board).filter fun o => search.portion.all (·.contains o.ref)
  let matching := examined.filter fun o => plan.quality.accepts board o
  let (low,high) := plan.bounds matching.length
  ⟨plan.zone,examined.map Object.ref,matching.map Object.ref,low,high⟩


theorem SearchPlan.mem_cards_iff (plan : SearchPlan) (b : Board α) (o : Object α) :
    o ∈ plan.cards b ↔ o ∈ b ∧ o.zone = plan.zone ∧ o.card.kind = .card := by
  unfold cards Board.inZone
  rw [List.mem_filter, (orderedBy_perm _ _).mem_iff]
  simp [and_assoc]

/-- The searcher can examine cards that fail the quality. Only live cards
in the specified zone and portion can appear in either list. -/
theorem OpenSearch.examined_iff (search : OpenSearch) (b : Board α) (r : Ref) :
    r ∈ (search.options b).examined ↔ ∃ o ∈ b, o.zone = search.plan.zone ∧ o.card.kind = .card ∧
      search.portion.all (·.contains o.ref) = true ∧ o.ref = r := by
  simp [options,SearchPlan.mem_cards_iff,and_assoc]

theorem OpenSearch.candidate_iff (search : OpenSearch) (b : Board α) (r : Ref) :
    r ∈ (search.options b).candidates ↔ ∃ o ∈ b, o.zone = search.plan.zone ∧ o.card.kind = .card ∧
      search.portion.all (·.contains o.ref) = true ∧ search.plan.quality.accepts b o = true ∧ o.ref = r := by
  simp [options,SearchPlan.mem_cards_iff,and_assoc,and_left_comm,and_comm]

def SearchOptions.Legal (options : SearchOptions) (found : List Ref) : Prop :=
  found.Nodup ∧ (∀ r ∈ found, r ∈ options.candidates) ∧
    options.minimum ≤ found.length ∧ found.length ≤ options.maximum

instance SearchOptions.decidableLegal (options : SearchOptions) (found : List Ref) : Decidable (options.Legal found) := by
  unfold SearchOptions.Legal
  infer_instance

theorem SearchOptions.may_find_none (options : SearchOptions) : options.Legal [] ↔ options.minimum = 0 := by
  simp [Legal]

theorem SearchPlan.hidden_quality (z : Zone) (hidden : z.isPublic = false) (f : ObjectFilter)
    (q : SearchQuantity) (available : Nat) :
    (SearchPlan.bounds ⟨z,.matching f,q⟩ available).1 = 0 := by simp [bounds,hidden]

theorem SearchPlan.quantity_required (z : Zone) (n available : Nat) :
    SearchPlan.bounds ⟨z,.anyCard,.exactly n⟩ available = (min n available,min n available) := by simp [bounds]

theorem SearchPlan.public_quality (z : Zone) (visible : z.isPublic = true) (f : ObjectFilter)
    (available : Nat) : SearchPlan.bounds ⟨z,.matching f,.all⟩ available = (available,available) := by
  simp [bounds,visible]

/-- CR 701.23c. The search still has an examined portion. Its only legal
answer is the empty list, independently of the printed count. -/
theorem OpenSearch.undefined_iff (b : Board α) (z : Zone) (q : SearchQuantity) (portion : Option (List Ref))
    (found : List Ref) :
    ((OpenSearch.mk ⟨z,.undefined,q⟩ portion).options b).Legal found ↔ found = [] := by
  have noMatches (xs : List (Object α)) : xs.filter (fun _ => false) = [] := by simp
  cases q <;> cases found <;> simp [options,SearchOptions.Legal,SearchPlan.bounds,SearchCriterion.accepts,noMatches]

def beginSearch [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (plan : SearchPlan)
    (origin : StackObject α) (body : SelectionBody) (remaining : List BoundInstruction := []) : State α :=
  let search := plan.open s.board book p
  let window := match plan.zone with | .library owner => Window.searching p owner | _ => .resolving
  {recordEvent book s (.searched p plan.zone) with window, resolutionPrompt := some ⟨p,.findCards search body,origin,remaining⟩}

private def Instruction.hasSearchOrShuffle : Instruction slots → Bool
  | .search .. | .shuffleLibrary .. => true
  | .reflexive .. | .finishReflexive .. => true
  | .withSurveilled .. | .continueSurveil .. => true
  | .explore .. | .exploreNext .. | .finishExplore .. => true
  | .withAmassed .. | .chooseAmassArmy .. | .finishAmass .. => true
  | .proliferate .. | .finishProliferate .. => true
  | .connive .. | .conniveNext .. | .conniveDiscard .. | .conniveSelected .. | .finishConnive .. => true
  | .sequence a b | .chooseBetween _ a b | .byPlayer _ a b | .ifPaysCost _ _ _ a b _ => a.hasSearchOrShuffle || b.hasSearchOrShuffle
  | .chooseColor _ w u b r g artifacts _ => w.hasSearchOrShuffle || u.hasSearchOrShuffle ||
    b.hasSearchOrShuffle || r.hasSearchOrShuffle || g.hasSearchOrShuffle || artifacts.hasSearchOrShuffle
  | .withNumber _ body | .withCaptured _ _ body | .divideAmong _ _ _ _ body _ | .withResult _ body
  | .withCountersPlaced _ _ _ body | .withMilled _ _ body | .withSelection _ _ body | .sticker _ _ _ _ _ body
  | .withInspection _ _ body | .withZoneMoves _ body _ | .divideIntoPiles _ _ _ body _ | .choosePile _ _ body | .chooseNumber _ _ _ body => body.hasSearchOrShuffle
  | _ => false

private def Instruction.linearize (env : TargetBindings slots) (sticker : Option StickerId) :
    Instruction slots → List BoundInstruction
  | .sequence a b => a.linearize env sticker ++ b.linearize env sticker
  | op => [⟨slots,op,env,sticker⟩]

/-- The final common shuffle may itself occur inside the last result's
binder (including a shuffle that holds those results aside). The binder is
kept intact. A library owner that depends on the unchosen cards is unknown. -/
private def SelectionBody.firstShufflesLibrary (body : SelectionBody) (s : State α)
    (origin : StackObject α) (owner : Player) : Bool := Id.run do
  let ops := body.op.linearize (body.outer.bindObjects []) body.sticker
  let some first := ops.find? (·.op.hasSearchOrShuffle) | return false
  let .shuffleLibrary _ library _ := first.op | return false
  return library.resolve s origin first.targets == some owner

/-- Consume the instructions up to the common shuffle. Other players'
searches and shuffles of other libraries retain their own instructions.
A branch that could itself search or shuffle remains a boundary. -/
private def collectLibraryFinds (s : State α) (origin : StackObject α) (actor owner : Player)
    (current : LibraryFind) : List BoundInstruction → Option (List LibraryFind × List BoundInstruction)
  | [] => none
  | op :: rest => do
    let withOp := {current with following := current.following ++ [op]}
    match op.op with
    | .shuffleLibrary _ library _ =>
      let shuffled ← library.resolve s origin op.targets
      if shuffled == owner then return ([current],op :: rest)
      collectLibraryFinds s origin actor owner withOp rest
    | .search spec body =>
      let (p,plan) ← spec.resolve? s origin op.targets
      if p != actor || plan.zone != .library owner then
        guard (!body.hasSearchOrShuffle)
        return ← collectLibraryFinds s origin actor owner withOp rest
      guard (!spec.optional)
      let use : SelectionBody := ⟨op.slots,body,op.targets,op.chosenSticker⟩
      let next : LibraryFind := ⟨plan.quality,plan.quantity,use,[]⟩
      if body.hasSearchOrShuffle then
        guard (use.firstShufflesLibrary s origin owner)
        return ([current,next],rest)
      let (more,tail) ← collectLibraryFinds s origin actor owner next rest
      return (current :: more,tail)
    | other =>
      guard (!other.hasSearchOrShuffle)
      collectLibraryFinds s origin actor owner withOp rest

def ResolutionPrompt.combineLibraryFinds (prompt : ResolutionPrompt α) (s : State α) : ResolutionPrompt α := Id.run do
  let .findCards search body := prompt.question | return prompt
  let .library owner := search.plan.zone | return prompt
  if body.op.hasSearchOrShuffle then return prompt
  let ops := prompt.remaining.flatMap fun op => op.op.linearize op.targets op.chosenSticker
  let first : LibraryFind := ⟨search.plan.quality,search.plan.quantity,body,[]⟩
  let some (requests,tail) := collectLibraryFinds s prompt.origin prompt.owner owner first ops | return prompt
  if requests.length < 2 then return prompt
  return {prompt with question := .findCardGroups ⟨owner,search.portion,requests⟩,remaining := tail}

/-- Reconstruct the same decision for a directly supplied or saved position
whose older continuation still contains several printed search instructions. -/
def State.effectiveSearchPrompt? (s : State α) : Option (ResolutionPrompt α) :=
  s.resolutionPrompt.map (·.combineLibraryFinds s)

/-- Grouping rewrites only the pending decision, preserving the search event
and its trigger occurrences, the viewed portion, and the current stack. -/
def State.combineLibraryFinds (s : State α) : State α :=
  {s with resolutionPrompt := s.effectiveSearchPrompt?}

theorem State.combine_preserves_waiting (s : State α) : s.combineLibraryFinds.waiting = s.waiting := rfl

/-- No look permission is granted merely by offering the search. -/
def State.currentSearch? (s : State α) (p : Player) : Option (ResolutionPrompt α × OpenSearch × SelectionBody) := do
  let prompt ← s.effectiveSearchPrompt?
  guard (s.outcome.isNone && prompt.owner == p)
  let .findCards search body := prompt.question | none
  let expected := match search.plan.zone with | .library owner => Window.searching p owner | _ => .resolving
  guard (s.window == expected)
  return (prompt,search,body)

def State.searchOptionsFor? (s : State α) (p : Player) : Option SearchOptions :=
  (s.currentSearch? p).map fun (_,search,_) => search.options s.board

end Qedh
