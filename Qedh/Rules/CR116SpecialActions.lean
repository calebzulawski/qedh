import Qedh.Rules.CR305Lands
import Qedh.Rules.CR601Proposal
import Qedh.Rules.CR701Actions
import Qedh.Rules.CR709DoorActions

namespace Qedh

/-- Work that must happen after paying. Plot exiles before payment (CR
702.170a), while suspend exiles with counters after payment (CR 702.62a). -/
inductive SpecialFinish
  | done | exileWithCounters (source : Ref) (kind : CounterKind) (amount : Nat)
  | unlockDoor (room : Ref) (door : Door) (player : Player)
  deriving DecidableEq, Repr

structure PreparedSpecial (α : Type) where
  position : State α
  cost : Option ResourceCost := none
  finish : SpecialFinish := .done
  deriving DecidableEq, Repr

def SpecialFinish.apply [DecidableEq α] (s : State α) (finish : SpecialFinish) (book : Rulebook α := .empty) : State α :=
  match finish with
  | .done => s
  | .unlockDoor room door player => (s.changeRoomDoor? book player room .unlock door).getD s
  | .exileWithCounters r k n =>
    let next := s.moveToTop r .exile
    let dest := {r with generation := r.generation + 1}
    let marked := changeCounterBatch book next.board next [⟨.object dest,k,n,(s.board.lookup r).map Object.controllerOrOwner,true⟩]
    recordCardDepartures book s marked [r]

def Object.specialAction? [DecidableEq α] (o : Object α) (book : Rulebook α) (index : Nat) : Option CardSpecialAction := do
  let entry ← o.values.face.abilities[index]?
  let .specialAction action ← o.activeText? book entry | none
  return action

def CardSpecialAction.cost? : CardSpecialAction → Option PrintedManaCost
  | .discardSelf => none
  | .plot cost | .suspend _ cost => some cost

/-- CR 107.3d and 118.13c. The cost choice belongs to this special action.
A prospective spell announcement used to check timing has its own X. -/
def CardSpecialAction.price? (action : CardSpecialAction) (choice : ManaCostChoice) : Option (Option ResourceCost) := do
  match action.cost? with
  | some cost => return some (← cost.payment? choice.x choice.symbols)
  | none => guard (choice == {}); return none

theorem CardSpecialAction.price_iff (action : CardSpecialAction) (cost : PrintedManaCost)
    (printed : action.cost? = some cost) (choice : ManaCostChoice) :
    (action.price? choice).isSome = true ↔
      (choice.x = 0 ∨ .variable ∈ cost.symbols) ∧ choice.symbols ∈ symbolAnnouncements choice.x cost.symbols := by
  have h := cost.payment_iff choice.x choice.symbols false
  simp only [Bool.false_eq_true, or_false] at h
  rw [← h]
  simp only [CardSpecialAction.price?, printed]
  cases cost.payment? choice.x choice.symbols <;> rfl

/-- CR 116.1–2. Resolve the occurrence on the current object. There is no
intervening grant of priority or stack object for the action. -/
def prepareSpecial? [DecidableEq α] (book : Rulebook α) (v : Situation α) :
    SpecialAction → Option (PreparedSpecial α)
  | .playLand r names forms startingLore colors => do
    guard (decide (MainTiming v))
    let o ← v.board.lookup r
    guard (v.canPlayLandFrom book o)
    return {position := ← playLandFrom? book v o (.declared names forms startingLore colors)}
  | .unlockDoor r door choice => do
    guard (decide (MainTiming v) && choice.x == 0)
    let room ← v.board.lookup r
    guard (room.values.controller == some v.actor)
    let cost ← room.unlockPrice? door
    let price ← cost.payment? 0 choice.symbols
    return {position := v.game, cost := some price, finish := .unlockDoor r door v.actor}
  | .fromAbility r i prospectiveX choice => do
    guard (decide (HasPriority v))
    let o ← v.board.lookup r
    guard (o.card.kind == .card && o.controllerOrOwner == v.actor)
    let action ← o.specialAction? book i
    let cost ← action.price? choice
    match action with
    | .discardSelf =>
      guard (prospectiveX == 0 && o.zone == .hand v.actor)
      return {position := v.game.discardCard r book}
    | .plot _ =>
      guard (prospectiveX == 0 && decide (MainTiming v))
      let moved := v.game.moveToTop r .exile
      let next := {r with generation := r.generation + 1}
      guard ((moved.cards[r.slot]?).any (fun c => c.generation == next.generation && c.place == .exile))
      return {position := recordCardDepartures book v.game (moved.markPlotted next) [r], cost}
    | .suspend n _ =>
      -- The value witnesses permission to begin casting. Suspending pays its own cost.
      guard ((o.castFaceCandidates v.actor).any fun face =>
        ((v.announceCast? book o [] (choices := {x := prospectiveX}) (face := face)).bind (·.proposedSpell? r)).any
          fun proposed =>
            (prospectiveX == 0 || proposed.spell.values.face.cost.any (·.symbols.contains .variable)) &&
            spellType proposed.spell.values.face && o.zone == .hand v.actor &&
            (decide (NormalCastTiming v (o.forCastTiming proposed.spell)) || extraCastPermission v book o proposed) &&
            !v.forbidsCast book o proposed)
      return {position := v.game, cost, finish := .exileWithCounters r .time n}

def SpecialPayable [DecidableEq α] (book : Rulebook α) (p : Player) (a : PreparedSpecial α) : Prop :=
  match a.cost with
  | none => True
  | some cost =>
    let paying := {a.position with window := .manaPayment p}
    (payLife? book paying p cost.life).isSome = true ∧
      (Situation.mk paying paying.board p).CanPayMana book cost.mana

instance [DecidableEq α] (book : Rulebook α) (p : Player) (a : PreparedSpecial α) :
    Decidable (SpecialPayable book p a) := by unfold SpecialPayable; split <;> infer_instance

end Qedh
