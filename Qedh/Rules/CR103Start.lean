import Qedh.Rules.CR211Vanguard
import Qedh.Rules.CR810SharedLife
import Qedh.Rules.CR123Stickers
import Qedh.Rules.CR500Turn

namespace Qedh

/-- CR 103.3, 103.5. A shuffle outcome is a permutation of physical deck slots.
Bottom choices name cards from the new hand, in their chosen order. -/
structure OpeningRound where
  order : List Nat
  bottom : List Nat := []
  deriving DecidableEq, Repr

def OpeningRound.Valid (round : OpeningRound) (size mulligans : Nat) (handSize : Nat := 7) : Prop :=
  round.order.Perm (List.range size) ∧ round.bottom.length = mulligans ∧ round.bottom.Nodup ∧
  round.bottom.all (round.order.take handSize |>.contains ·) = true

instance (r : OpeningRound) (n m h : Nat) : Decidable (r.Valid n m h) := by
  unfold OpeningRound.Valid; infer_instance

structure OpeningRules where
  life : Int := 20
  handSize : Nat := 7
  freeMulligans : Nat := 0
  baseMaximumHandSize : Int := 7
  deriving DecidableEq, Repr

/-- CR 103.4–5. Keep the Vanguard hand limit through cleanup. -/
def OpeningRules.vanguard (lifeModifier handModifier : Int) : OpeningRules :=
  let m : VanguardModifiers := ⟨handModifier,lifeModifier⟩
  {life := m.startingLife, handSize := m.handSize, baseMaximumHandSize := m.handLimit}

/-- CR 902.3–5. Derive both players’ opening parameters from their registered faces. -/
def OpeningRules.forVanguards? (cards : PerPlayer (Face α)) (rules : PerPlayer OpeningRules := .both {}) :
    Option (PerPlayer OpeningRules) := do
  let opening (p : Player) := do
    let m ← (cards p).vanguardModifiers?
    return {rules p with life := m.startingLife, handSize := m.handSize, baseMaximumHandSize := m.handLimit}
  return ⟨← opening .one, ← opening .two⟩

def OpeningRules.brawl (multiplayer : Bool) : OpeningRules :=
  {life := if multiplayer then 30 else 25, freeMulligans := 1}

/-- Apply the selected variant's starting totals to the independent duel
opening parameters, such as each player's hand-size modifier. -/
def OpeningRules.forDuel? (variant : LifeVariant Player) (rules : PerPlayer OpeningRules := .both {}) :
    Option (PerPlayer OpeningRules) := do
  let pools ← duelSeating.openingLife? variant
  let life p := pools.findSome? (·.balanceFor? p)
  let opening (p : Player) := do
    let free := if variant == .brawl then max 1 (rules p).freeMulligans else (rules p).freeMulligans
    return {rules p with life := ← life p, freeMulligans := free}
  return ⟨← opening .one, ← opening .two⟩

/-- CR 401.1. Each registered physical card starts in its owner's library. -/
def startingLibrary (p : Player) (deck : List (Face α)) : List (Card α) :=
  deck.zipIdx.map fun (face,i) => {printed := face, owner := p, place := .library, position := i}

theorem startingLibrary_slot (p : Player) (deck : List (Face α)) (i : Nat) :
    (startingLibrary p deck)[i]? = deck[i]?.map fun f =>
      ({printed := f, owner := p, place := .library, position := i} : Card α) := by
  simp [startingLibrary,List.getElem?_zipIdx]
  cases deck[i]? <;> rfl

private def dealOpening (p : Player) (deck : List (Face α)) (rounds : List OpeningRound)
    (rules : OpeningRules := {}) : Option (List (Card α)) := do
  guard (rounds.length ≤ 1 + rules.handSize + rules.freeMulligans)
  guard (rounds.length ≤ 1 || (0 < rules.handSize && !deck.isEmpty))
  let final ← rounds.getLast?
  guard (rounds.zipIdx.all fun (round, n) => decide (round.Valid deck.length (n - rules.freeMulligans) rules.handSize))
  let kept := (final.order.take rules.handSize).filter (!final.bottom.contains ·)
  let library := final.order.drop rules.handSize ++ final.bottom
  return (startingLibrary p deck).map fun card =>
    {card with place := if kept.contains card.position then .hand else .library
               position := library.idxOf card.position}

def openingCards (p : Player) (deck : List (Face α)) (rounds : List OpeningRound) :
    Option (List (Card α)) := do
  guard (decide (Constructed deck))
  dealOpening p deck rounds

inductive PregameAction
  | useCard (player : Player) (object : Ref) (action : OpeningAbility) (names : List String := []) (forms : List Nat := [])
  | finish (player : Player)
  deriving DecidableEq, Repr

/-- CR 103.6. Opening-hand choices happen after mulligans and before untap.
Reveals remain inspectable for the duration of this stage. -/
structure Pregame (α : Type) where
  state : State α
  remaining : List Player
  revealed : List Ref
  revealedSheets : PerPlayer (List Nat) := .both []
  deriving DecidableEq, Repr

def Pregame.step? [DecidableEq α] (g : Pregame α) (book : Rulebook α) : PregameAction → Option (Pregame α)
  | .finish p => do
    guard (g.remaining.head? == some p)
    return { g with remaining := g.remaining.tail }
  | .useCard p r action names forms => do
    guard (g.remaining.head? == some p)
    let o ← g.state.board.lookup r
    guard (o.zone == .hand p && o.values.face.abilities.contains (.opening action))
    match action with
    | .beginOnBattlefield => return {g with state := ← enterBattlefield? book g.state r p (names := names) (forms := forms)}
    | .reveal =>
      guard (names.isEmpty && forms.isEmpty && !g.revealed.contains r)
      return { g with revealed := r :: g.revealed }

def Pregame.beginTurn? [DecidableEq α] (g : Pregame α) (book : Rulebook α := .empty) : Option (State α) := do
  guard g.remaining.isEmpty
  return beginTurn g.state g.state.active 1 book

/-- CR 103.2a. Sideboards remain outside the game when the decks become libraries.
Each limited player must account for their own pool. -/
def prepareRegisteredGame [DecidableEq α] (first : Player) (format : MatchFormat α)
    (decks : PerPlayer (RegisteredDeck α)) (openings : PerPlayer (List OpeningRound))
    (rules : PerPlayer OpeningRules := .both {}) (stickers : PerPlayer StickerSetup := .both {})
    (book : Rulebook α := .empty) (vanguards : Option (PerPlayer (Face α)) := none) : Option (Pregame α) := do
  guard (decide (decks.one.Valid (format.forPlayer .one)) && decide (decks.two.Valid (format.forPlayer .two)))
  let one ← stickers.one.reveal? (format.forPlayer .one) book.stickerSheets
  let two ← stickers.two.reveal? (format.forPlayer .two) book.stickerSheets
  let rules ← match vanguards with
    | none => pure rules | some faces => OpeningRules.forVanguards? faces rules
  let command := vanguards.toList.flatMap fun faces =>
    [Player.one,.two].map fun p => ({printed := faces p, owner := p, place := .command} : Card α)
  let a ← dealOpening .one decks.one.main openings.one rules.one
  let b ← dealOpening .two decks.two.main openings.two rules.two
  let state : State α := {
    active := first
    stickerSheets := ⟨one.chosen,two.chosen⟩
    window := .resolving
    cards := a ++ b ++ command
    -- The command-zone face supplies its hand modifier throughout play.
    baseMaximumHandSize := if vanguards.isSome then .both 7 else ⟨rules.one.baseMaximumHandSize,rules.two.baseMaximumHandSize⟩
    life := ⟨rules.one.life, rules.two.life⟩
    failedDraw := ⟨decks.one.main.length < rules.one.handSize, decks.two.main.length < rules.two.handSize⟩ }
  return ⟨state, duelSeating.apnap first, [], ⟨one.revealed,two.revealed⟩⟩

/-- The transcript contains each optional action in seat order. With no requested
actions both players decline. An interactive client can use prepareRegisteredGame. -/
def startRegisteredGame [DecidableEq α] (first : Player) (format : MatchFormat α)
    (decks : PerPlayer (RegisteredDeck α)) (openings : PerPlayer (List OpeningRound))
    (rules : PerPlayer OpeningRules := .both {}) (actions : PerPlayer (List (Ref × OpeningAbility)) := .both [])
    (book : Rulebook α := .empty) (stickers : PerPlayer StickerSetup := .both {})
    (vanguards : Option (PerPlayer (Face α)) := none) : Option (State α) := do
  let g ← prepareRegisteredGame first format decks openings rules stickers book vanguards
  let ready ← g.remaining.foldlM (init := g) fun st p => do
    let used ← (actions p).foldlM (init := st) fun position (r, a) => position.step? book (.useCard p r a)
    used.step? book (.finish p)
  ready.beginTurn? book

/-- CR 103.2–5, 103.8a. Each player's transcript ends at their keep. The two
independent transcripts summarize the opening choices leading to turn one. -/
def startGame [DecidableEq α] (first : Player) (one two : List (Face α)) (openingOne openingTwo : List OpeningRound) (book : Rulebook α := .empty)
    (stickers : PerPlayer StickerSetup := .both {}) :
    Option (State α) := do
  let a ← openingCards .one one openingOne
  let b ← openingCards .two two openingTwo
  let sheetsA ← stickers.one.reveal? .constructed book.stickerSheets
  let sheetsB ← stickers.two.reveal? .constructed book.stickerSheets
  return beginTurn { cards := a ++ b, stickerSheets := ⟨sheetsA.chosen,sheetsB.chosen⟩ } first 1 book

end Qedh
