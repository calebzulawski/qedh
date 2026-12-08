import Qedh.Rules.CR603Events
import Qedh.Rules.CR100Decks

namespace Qedh

/-- In Constructed the order witnesses a shuffle of the registered sheets.
In Limited it lists the chosen physical slots in the opened product. -/
structure StickerSetup where
  materials : List Nat := []
  selection : List Nat := []
  deriving DecidableEq, Repr

structure StickerReveal (α : Type) where
  revealed : List Nat
  chosen : List (StickerSheet α)
  deriving DecidableEq, Repr

def StickerSetup.reveal? (setup : StickerSetup) (format : DeckFormat α)
    (catalog : List (StickerSheet α)) : Option (StickerReveal α) := do
  let sheets ← setup.materials.mapM fun number => do
    let [sheet] := catalog.filter (·.number == number) | none
    return sheet
  let indices ← match format with
    | .constructed | .constructedIn _ => do
      guard (setup.materials.isEmpty || (setup.materials.length ≥ 10 && setup.materials.Nodup))
      guard (decide (setup.selection.Perm (List.range sheets.length)))
      pure (setup.selection.take 3)
    | .limited _ => do
      guard (setup.selection.length ≤ 3 && setup.selection.Nodup)
      pure setup.selection
  let chosen ← indices.mapM fun i => sheets[i]?
  let revealed := match format with
    | .constructed | .constructedIn _ => setup.materials
    | .limited _ => chosen.map StickerSheet.number
  return ⟨revealed,chosen⟩

def State.accessibleStickers (s : State α) (p : Player) : List StickerId :=
  (s.stickerSheets p).zipIdx.flatMap fun (sheet,i) =>
    (List.range sheet.stickers.length).map fun j => ⟨p,i,j⟩

/-- The finite choice list contains every address that resolves on this
player's chosen sheets, including repeated prints at different addresses. -/
theorem State.accessibleStickers_iff (s : State α) (p : Player) (id : StickerId) :
    id ∈ s.accessibleStickers p ↔ id.owner = p ∧ (s.sticker? id).isSome = true := by
  constructor
  · intro h
    obtain ⟨⟨sheet,i⟩, hin, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have hs := List.mk_mem_zipIdx_iff_getElem?.mp hin
    simp [State.sticker?, hs, List.mem_range.mp hj]
  · rintro ⟨rfl, h⟩
    obtain ⟨p,i,j⟩ := id
    cases hs : (s.stickerSheets p)[i]? with
    | none => simp [State.sticker?, hs] at h
    | some sheet =>
      apply List.mem_flatMap.mpr
      refine ⟨(sheet,i),List.mk_mem_zipIdx_iff_getElem?.mpr hs,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
      simpa [State.sticker?, hs, List.mem_range] using h

def State.stickerHolder? (s : State α) (id : StickerId) : Option Ref :=
  (s.baseBoard.find? fun o => o.card.stickers.any (·.id == id)).map Object.ref

private def ticketPayment (p : Player) (n : Nat) : CounterRequest := ⟨.player p,.ticket,-(n : Int),some p,false⟩

/-- Check live generations, physical availability, ownership, and the ability
to pay tickets. Transfer of an existing sticker requires its actual source. -/
def StickerTask.eligible [DecidableEq α] (task : StickerTask) (book : Rulebook α) (s : State α)
    (id : StickerId) : Bool := Id.run do
  if task.player != id.owner then return false
  let some dest := s.board.lookup task.destination | return false
  if dest.card.owner != task.player then return false
  let some sticker := s.sticker? id | return false
  if let .name words := sticker.text then
    if (nameWords words).isEmpty then return false
  if !task.kind.all (· == sticker.text.kind) || s.stickerHolder? id != task.fromObject then return false
  if let some old := task.fromObject then
    return old != task.destination && (s.board.lookup old).any (·.card.owner == task.player)
  let cost := ticketPayment task.player sticker.tickets
  return sticker.tickets == 0 || cost.actual book s.board ((s.playerCounters task.player).count .ticket) == cost.delta

def StickerTask.options [DecidableEq α] (task : StickerTask) (book : Rulebook α) (s : State α) :=
  (s.accessibleStickers task.player).filter (task.eligible book s)

def StickerTask.prompt [DecidableEq α] (task : StickerTask) (book : Rulebook α) (s : State α) (origin : StackObject α) (body : BoundInstruction) : State α :=
  let ids := task.options book s
  if ids.isEmpty then s else
    {s with resolutionPrompt := some ⟨task.player,.sticker task ids body,origin,[]⟩}

/-- Commit payment and placement together after all players have supplied
their choices. The post-placement receipt carries the announced name. -/
def StickerTask.place? [DecidableEq α] (task : StickerTask) (book : Rulebook α) (s : State α)
    (id : StickerId) (afterWords : Option Nat) : Option (State α) := do
  guard (task.eligible book s id)
  let sticker ← s.sticker? id
  let dest ← s.board.lookup task.destination
  match sticker.text, afterWords with
  | .name _, some i => guard (i ≤ (nameWords dest.values.face.rulesName).length)
  | .name _, none | _, some _ => failure
  | _, none => pure ()
  let paid := if task.fromObject.isNone && sticker.tickets > 0 then
    changeCounterBatch book s.board s [ticketPayment task.player sticker.tickets] else s
  let freed := task.fromObject.elim paid fun old =>
    paid.edit old fun c => {c with stickers := c.stickers.filter (·.id != id)}
  let mark : PlacedSticker α := ⟨id,sticker,paid.nextEffectTimestamp,afterWords.getD 0⟩
  let placed := freed.edit task.destination fun c => {c with stickers := c.stickers ++ [mark]}
  let announced := afterWords.bind fun _ =>
    (placed.board.lookup task.destination).map fun o => (dest.controllerOrOwner,o.values.face.rulesName)
  return recordEvent book placed (.stickerPlaced id task.destination sticker.text.kind announced)

/-- CR 123.5a. A melded permanent receives the stickers from every component.
The timestamp order before the simultaneous entry decides their new order. -/
def stickersOnMeld (components : List (Card α)) (firstTime : Nat) :=
  PlacedSticker.retimestamp (components.flatMap Card.stickers) firstTime

/-- CR 123.5b. The permanent keeps its existing stickers. The object joining it
contributes all its stickers, with fresh timestamps in their original order. -/
def stickersOnMerge (permanent joining : Card α) (firstTime : Nat) :=
  permanent.stickers ++ PlacedSticker.retimestamp joining.stickers firstTime

/-- CR 123.5c. Given the public-zone objects a melded or merged permanent
became, its owner directs the entire inventory to exactly one of them. -/
def stickersOnSplit? (permanent : Card α) (chooser : Player) (zone : Zone)
    (arrivals : List Ref) (chosen : Ref) (firstTime : Nat) : Option (List (Ref × List (PlacedSticker α))) := do
  guard (zone.isPublic && permanent.owner == chooser && arrivals.Nodup && arrivals.contains chosen)
  let marks := PlacedSticker.retimestamp permanent.stickers firstTime
  return arrivals.map fun r => (r,if r == chosen then marks else [])

theorem hidden_zone_clears (c : Card α) (place : Place) (h : (place.zone c.owner).isPublic = false) (stamp : Nat) :
    (c.enter place (firstStickerTime := stamp)).stickers = [] := by
  change c.enteringStickers place stamp = []
  simp [Card.enteringStickers, h]

theorem stickered_iff (board : Board α) (obj : Object α) :
    (ObjectFilter.stickered none).matches board obj = true ↔ obj.card.stickers ≠ [] := by
  cases h : obj.card.stickers <;> simp [ObjectFilter.matches, h]

theorem not_owned_ineligible [DecidableEq α] (task : StickerTask) (book : Rulebook α) (s : State α)
    (id : StickerId) (o : Object α) (atDest : s.board.lookup task.destination = some o) (other : o.card.owner ≠ task.player) :
    task.eligible book s id = false := by
  by_cases same : task.player = id.owner
  · have different : o.card.owner ≠ id.owner := same ▸ other
    simp [StickerTask.eligible, same, atDest, different]
  · simp [StickerTask.eligible, same]

theorem StickerTask.options_iff [DecidableEq α] (task : StickerTask) (book : Rulebook α) (s : State α) (id : StickerId) :
    id ∈ task.options book s ↔ id ∈ s.accessibleStickers task.player ∧ task.eligible book s id = true := List.mem_filter

end Qedh
