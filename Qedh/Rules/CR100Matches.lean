import Qedh.Rules.CR103Start

namespace Qedh

/-- CR 100.6a, 103.1. Between games, remember who chose the starting player
and the outcome. The chosen starting player may differ from the chooser. -/
structure GameResult where
  chooser : Player
  starting : Player
  outcome : Outcome
  deriving DecidableEq, Repr

structure DuelMatch (α : Type) where
  format : MatchFormat α
  decks : PerPlayer (RegisteredDeck α)
  firstChooser : Player
  tournament : Bool := false
  winsNeeded : Nat := 2
  positive : 0 < winsNeeded := by decide
  /-- Most recent game first. -/
  results : List GameResult := []
  openingRules : PerPlayer OpeningRules := .both {}
  vanguards : Option (PerPlayer (Face α)) := none
  stickerMaterials : PerPlayer (List Nat) := .both []
  deriving DecidableEq, Repr

def DuelMatch.chooser (m : DuelMatch α) : Player :=
  match m.results.head? with
  | none => m.firstChooser
  | some game => match game.outcome with
    | .winner p => p.opponent
    | .draw => game.chooser

def DuelMatch.winner? (m : DuelMatch α) : Option Player :=
  [Player.one, .two].find? fun p => m.winsNeeded ≤ m.results.countP (·.outcome == .winner p)

structure MatchGame (α : Type) where
  series : DuelMatch α
  starting : Player
  state : State α
  deriving DecidableEq, Repr

def DuelMatch.beginGame? [DecidableEq α] (m : DuelMatch α) (chooser first : Player)
    (decks : PerPlayer (RegisteredDeck α)) (openings : PerPlayer (List OpeningRound))
    (actions : PerPlayer (List (Ref × OpeningAbility)) := .both []) (book : Rulebook α := .empty)
    (sheetSelection : PerPlayer (List Nat) := .both []) : Option (MatchGame α) := do
  guard (m.winner?.isNone && chooser == m.chooser)
  if m.results.isEmpty then
    -- A first-game shuffle may reorder the registration, but cannot sideboard.
    guard ([Player.one, .two].all fun p =>
      decide (((m.decks p).main.Perm (decks p).main) ∧ ((m.decks p).sideboard.Perm (decks p).sideboard)))
  else
    guard ([Player.one, .two].all fun p => decide (CanSideboard (m.format.forPlayer p) (m.decks p) (decks p)))
  let setup := fun p => StickerSetup.mk (m.stickerMaterials p) (sheetSelection p)
  let state ← startRegisteredGame first m.format decks openings m.openingRules (actions := actions) (book := book) (stickers := ⟨setup .one,setup .two⟩) (vanguards := m.vanguards)
  return ⟨{ m with decks }, first, state⟩

/-- External tournament inputs under CR 104.3k and 104.4i. Each intentional
draw carries both seats' assent. A game loss is a judge's ruling. -/
inductive TournamentDecision
  | intentionalDraw (assent : PerPlayer Bool)
  | gameLoss (penalized : Player)
  deriving DecidableEq, Repr

def MatchGame.adjudicate? (g : MatchGame α) (decision : TournamentDecision) : Option (MatchGame α) := do
  guard (g.series.tournament && g.state.outcome.isNone)
  let outcome ← match decision with
    | .intentionalDraw assent => if assent.one && assent.two then some Outcome.draw else none
    | .gameLoss p => some (.winner p.opponent)
  return {g with state.outcome := some outcome}

def MatchGame.finish? (game : MatchGame α) : Option (DuelMatch α) := do
  let outcome ← game.state.outcome
  let m := game.series
  return { m with results := ⟨m.chooser, game.starting, outcome⟩ :: m.results }

end Qedh
