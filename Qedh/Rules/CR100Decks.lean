import Qedh.Rules.CR207TextBox
import Qedh.Rules.CR205TypeLine

namespace Qedh

structure RegisteredDeck (α : Type) where
  main : List (Face α)
  sideboard : List (Face α) := []
  deriving DecidableEq, Repr

def RegisteredDeck.cards (d : RegisteredDeck α) := d.main ++ d.sideboard

/-- CR 100.2a, 113.6, 201.3b. Deck construction reads printed characteristics. -/
def Face.copyLimit (face : Face α) : CopyLimit :=
  (face.abilities.findSome? fun | .deckLimit limit => some limit | _ => none).getD
    (if face.isBasicLand then .unlimited else .atMost 4)

def copiesAllowed (cards : List (Face α)) : Bool :=
  let names := cards.flatMap Face.rulesNames
  cards.all fun face => match face.copyLimit with
    | .unlimited => true
    | .atMost n => face.rulesNames.all fun name => names.count name ≤ n

/-- CR 108.2a, 309–315, 718.2. These cards cannot occupy a main-deck slot. -/
def Face.mainDeckEligible (f : Face α) : Bool :=
  f.typeLine.hasKindredCompanion &&
    !f.types.any [CardType.dungeon, .plane, .phenomenon, .vanguard, .scheme, .conspiracy].contains &&
    !f.subtypes.any [Subtype.classified .artifact "Attraction", .classified .artifact "Contraption"].contains

/-- A sideboard may hold an unused copy. A card actually registered in the
main deck must have all its required choices, including CR 207.5. -/
def RegisteredDeck.markingsReady (d : RegisteredDeck α) : Bool :=
  d.main.all (·.markingValid true) && d.sideboard.all (·.markingValid false)

/-- Limited permits supplemental cards in the sideboard. Its card definitions
still obey CR 308.1. Main-deck entries also pass the format's type restrictions. -/
def RegisteredDeck.limitedFacesReady (d : RegisteredDeck α) : Bool :=
  d.main.all Face.mainDeckEligible && d.sideboard.all (·.typeLine.hasKindredCompanion) && d.markingsReady

def Face.withoutColorMarks (f : Face α) : Face α := {f with circledColors := []}

/-- The pool and registration contain the same physical faces. For every
previously marked face, any number of copies supplied also occurs in the registration. -/
def PoolSupplies (pool registered : List (Face α)) : Prop :=
  (registered.map Face.withoutColorMarks).Perm (pool.map Face.withoutColorMarks) ∧
  ∀ f ∈ pool, f.circledColors ≠ [] → ∀ n, (List.replicate n f).Sublist pool →
    (List.replicate n f).Sublist registered

/-- CR 100.2b, 207.5. Match copies by their entire unmarked face. Every
already marked physical copy must retain its exact marks and multiplicity. -/
def poolSupplies [DecidableEq α] (pool proposed : List (Face α)) : Bool :=
  let marked := fun (f : Face α) => !f.circledColors.isEmpty
  if !pool.any marked && !proposed.any marked then decide (proposed.Perm pool)
  else
    decide ((proposed.map Face.withoutColorMarks).Perm (pool.map Face.withoutColorMarks)) &&
      (pool.filter marked).all fun f => pool.count f ≤ proposed.count f

private theorem blank_unmarked (fs : List (Face α)) (h : ∀ f ∈ fs, f.circledColors = []) :
    fs.map Face.withoutColorMarks = fs := by
  have same : fs.map Face.withoutColorMarks = fs.map id := by
    apply List.map_congr_left
    intro f mem
    have empty := h f mem
    cases f
    simp_all [Face.withoutColorMarks]
  simpa using same

theorem poolSupplies_iff [DecidableEq α] (pool used : List (Face α)) :
    poolSupplies pool used = true ↔ PoolSupplies pool used := by
  unfold poolSupplies PoolSupplies
  dsimp only
  split
  · rename_i unmarked
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at unmarked
    have p : ∀ f ∈ pool, f.circledColors = [] := by simpa using unmarked.1
    have u : ∀ f ∈ used, f.circledColors = [] := by simpa using unmarked.2
    rw [blank_unmarked _ u,blank_unmarked _ p]
    simp only [decide_eq_true_eq, iff_self_and]
    intro _ f mem neq
    exact False.elim (neq (p f mem))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.replicate_sublist_iff]
    constructor
    · intro ⟨perm,keep⟩
      exact ⟨perm,fun f mem neq _ le => Nat.le_trans le (keep f ⟨mem,neq⟩)⟩
    · intro ⟨perm,keep⟩
      exact ⟨perm,fun f ⟨mem,neq⟩ => keep f mem neq _ (Nat.le_refl _)⟩

instance [DecidableEq α] (pool used : List (Face α)) : Decidable (PoolSupplies pool used) :=
  decidable_of_iff _ (poolSupplies_iff pool used)

/-- CR 100.2a, 100.4a, 100.5. Only the main deck counts toward its minimum. -/
abbrev ConstructedRegistration (d : RegisteredDeck α) : Prop :=
  60 ≤ d.main.length ∧ d.sideboard.length ≤ 15 ∧ d.cards.all Face.mainDeckEligible = true ∧ copiesAllowed d.cards = true ∧ d.markingsReady = true

abbrev Constructed (deck : List (Face α)) : Prop := ConstructedRegistration ⟨deck, []⟩

/-- The limited pool includes the available product and any supplied basic lands.
A permutation accounts for individual copies even when their faces coincide. -/
inductive DeckFormat (α : Type)
  | constructed
  | constructedIn (allowed : ConstructedCardPool)
  | limited (pool : List (Face α))
  deriving DecidableEq, Repr

inductive MatchFormat (α : Type)
  | constructed
  | constructedIn (allowed : ConstructedCardPool)
  | limited (pools : PerPlayer (List (Face α)))
  deriving DecidableEq, Repr

def MatchFormat.forPlayer (p : Player) : MatchFormat α → DeckFormat α
  | .constructed => .constructed
  | .constructedIn cards => .constructedIn cards
  | .limited pools => .limited (pools p)

def RegisteredDeck.Valid (d : RegisteredDeck α) : DeckFormat α → Prop
  | .constructed => ConstructedRegistration d
  | .constructedIn pool => ConstructedRegistration d ∧ d.cards.all pool.admits = true
  | .limited pool => 40 ≤ d.main.length ∧ d.limitedFacesReady = true ∧ PoolSupplies pool d.cards

instance [DecidableEq α] (d : RegisteredDeck α) (f : DeckFormat α) : Decidable (d.Valid f) := by
  cases f <;> unfold RegisteredDeck.Valid <;> infer_instance

/-- CR 300.2b, 308.1. Every kindred card in either part of a valid registration
has a distinct companion type, in constructed and in limited. -/
theorem RegisteredDeck.kindred_companion {d : RegisteredDeck α} {format : DeckFormat α}
    (valid : d.Valid format) {face : Face α} (member : face ∈ d.cards) (kindred : CardType.kindred ∈ face.types) :
    ∃ t ∈ face.types, t ≠ CardType.kindred := by
  apply (face.typeLine.kindred_companion_iff kindred).mp
  have eligible (h : face.mainDeckEligible = true) : face.typeLine.hasKindredCompanion = true := by
    simp only [Face.mainDeckEligible, Bool.and_eq_true] at h
    exact h.1.1
  have constructed (h : ConstructedRegistration d) := eligible (List.all_eq_true.mp h.2.2.1 _ member)
  cases format with
  | constructed => exact constructed valid
  | constructedIn pool => exact constructed valid.1
  | limited pool =>
    have ready := valid.2.1
    simp only [RegisteredDeck.limitedFacesReady, Bool.and_eq_true, List.all_eq_true] at ready
    rcases List.mem_append.mp member with main | side
    · exact eligible (ready.1.1 _ main)
    · exact ready.1.2 _ side

/-- CR 100.4. Exchange any number of cards between games subject to the format
limits. Both decks describe registrations for the same player. -/
abbrev CanSideboard (f : DeckFormat α) (previous proposed : RegisteredDeck α) : Prop :=
  previous.Valid f ∧ proposed.Valid f ∧ PoolSupplies previous.cards proposed.cards

/-- CR 100.4c. Two-Headed Giant limited has a single shared sideboard. -/
structure SharedRegistration (α : Type) where
  decks : PerPlayer (List (Face α))
  sideboard : List (Face α)
  deriving DecidableEq, Repr

abbrev SharedRegistration.Valid (d : SharedRegistration α) (pool : List (Face α)) : Prop :=
  40 ≤ d.decks.one.length ∧ 40 ≤ d.decks.two.length ∧
  (RegisteredDeck.mk (d.decks.one ++ d.decks.two) d.sideboard).limitedFacesReady = true ∧
  PoolSupplies pool (d.decks.one ++ d.decks.two ++ d.sideboard)

/-- CR 100.4d. Each seat has its own allocation for the duration of the match. -/
abbrev TeamLimitedRegistration (decks : List (RegisteredDeck α)) (pool : List (Face α)) : Prop :=
  2 ≤ decks.length ∧ decks.all (fun d => 40 ≤ d.main.length && d.limitedFacesReady) = true ∧
    PoolSupplies pool (decks.flatMap RegisteredDeck.cards)

def TeamCanSideboard [DecidableEq α] (before after : List (RegisteredDeck α)) (pool : List (Face α)) : Bool :=
  decide (TeamLimitedRegistration before pool) && before.length == after.length &&
    (before.zip after).all fun (old, new) => decide (new.Valid (.limited old.cards))

end Qedh
