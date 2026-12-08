import Qedh.Rules.CR103Start
import Qedh.Rules.CR102Players

namespace Qedh

inductive HandDecision | keep | mulligan
  deriving DecidableEq, Repr

/-- Declarations are public. Shuffle and bottom-card witnesses are supplied
together only once all players for this round have declared. -/
inductive OpeningMove
  | declare (actor : Player) (choice : HandDecision)
  | redraw (outcomes : List (Player × OpeningRound))
  deriving DecidableEq, Repr

structure Mulligans where
  starting : Player
  sizes : PerPlayer Nat
  rules : PerPlayer OpeningRules
  dealt : PerPlayer (List OpeningRound)
  kept : List Player := []
  declarations : List (Player × HandDecision) := []
  deriving DecidableEq, Repr

def Mulligans.begin? (starting : Player) (sizes : PerPlayer Nat) (initial : PerPlayer OpeningRound)
    (rules : PerPlayer OpeningRules := .both {}) : Option Mulligans := do
  guard ([Player.one, .two].all fun p => decide ((initial p).Valid (sizes p) 0 (rules p).handSize))
  return { starting, sizes, rules, dealt := ⟨[initial.one], [initial.two]⟩ }

def Mulligans.nextPlayer? (s : Mulligans) : Option Player :=
  (duelSeating.apnap s.starting).find? fun p => !s.kept.contains p && !s.declarations.any (·.1 == p)

def Mulligans.finished (s : Mulligans) : Bool := s.kept.contains .one && s.kept.contains .two

def Mulligans.step? (s : Mulligans) : OpeningMove → Option Mulligans
  | .declare p choice => do
    guard (s.nextPlayer? == some p)
    if choice == .mulligan then
      let last ← (s.dealt p).getLast?
      guard (last.bottom.length < min (s.sizes p) (s.rules p).handSize)
    return { s with
      declarations := s.declarations ++ [(p, choice)]
      kept := if choice == .keep then p :: s.kept else s.kept }
  | .redraw outcomes => do
    guard (s.nextPlayer?.isNone && !s.finished)
    let required := s.declarations.filterMap fun (p, d) => if d == .mulligan then some p else none
    guard (!required.isEmpty && decide ((outcomes.map Prod.fst).Perm required))
    let dealt ← outcomes.foldlM (init := s.dealt) fun acc (p, round) => do
      let rules := s.rules p
      guard (decide (round.Valid (s.sizes p) ((s.dealt p).length - rules.freeMulligans) rules.handSize))
      return acc.set p (acc p ++ [round])
    return { s with dealt, declarations := [] }

def Mulligans.startGame? [DecidableEq α] (s : Mulligans) (format : MatchFormat α)
    (decks : PerPlayer (RegisteredDeck α)) (actions : PerPlayer (List (Ref × OpeningAbility)) := .both [])
    (book : Rulebook α := .empty) (stickers : PerPlayer StickerSetup := .both {})
    (vanguards : Option (PerPlayer (Face α)) := none) : Option (State α) := do
  if let some faces := vanguards then
    guard (OpeningRules.forVanguards? faces s.rules == some s.rules)
  guard (s.finished && s.sizes == ⟨decks.one.main.length, decks.two.main.length⟩)
  startRegisteredGame s.starting format decks s.dealt s.rules actions book stickers vanguards

/-- Keep the registered Vanguard faces with the interactive opening so that
finishing the mulligans installs exactly those cards in the command zone. -/
structure VanguardMulligans (α : Type) where
  rounds : Mulligans
  vanguards : PerPlayer (Face α)
  deriving DecidableEq, Repr

def Mulligans.beginVanguard? (starting : Player) (sizes : PerPlayer Nat) (initial : PerPlayer OpeningRound)
    (vanguards : PerPlayer (Face α)) (rules : PerPlayer OpeningRules := .both {}) : Option (VanguardMulligans α) := do
  return ⟨← begin? starting sizes initial (← OpeningRules.forVanguards? vanguards rules),vanguards⟩

def VanguardMulligans.step? (s : VanguardMulligans α) (move : OpeningMove) : Option (VanguardMulligans α) := do
  return {s with rounds := ← s.rounds.step? move}

def VanguardMulligans.startGame? [DecidableEq α] (s : VanguardMulligans α) (format : MatchFormat α)
    (decks : PerPlayer (RegisteredDeck α)) (actions : PerPlayer (List (Ref × OpeningAbility)) := .both [])
    (book : Rulebook α := .empty) (stickers : PerPlayer StickerSetup := .both {}) : Option (State α) :=
  s.rounds.startGame? format decks actions book stickers s.vanguards

end Qedh
