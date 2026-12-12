import Qedh.Rules.CR113Abilities
import Qedh.Rules.CR107NumberChoices

namespace Qedh

/-- CR 107.15a and 715.2b. A chapter declares its own lore threshold and body. -/
def Ability.chapter (number : Nat) (body : AbilityBody) : Ability α :=
  .text (.triggered (.chapter number) body)

/-- CR 107.15b and 715.2c. A shared line supplies independent abilities. -/
def Ability.chapters (numbers : List Nat) (body : AbilityBody) : List (Ability α) :=
  numbers.map (fun n => Ability.chapter n body)

def Face.isSaga (face : Face α) : Bool := face.subtypes.contains (.classified .enchantment "Saga")

def Object.chapterAbilities [DecidableEq α] (o : Object α) (book : Rulebook α) : List (Nat × AbilityText) :=
  o.values.face.abilities.filterMap fun ability =>
    match o.activeText? book ability .battlefield with
    | some (text@(.triggered (.chapter number) ..))
    | some (text@(.modalTriggered (.chapter number) ..)) => some (number,text)
    | _ => none

def Object.chapterNumbers [DecidableEq α] (o : Object α) (book : Rulebook α) : List Nat :=
  (o.chapterAbilities book).map Prod.fst

/-- CR 715.2d. Evaluate the greatest current chapter number, starting at zero. -/
def Object.finalChapter [DecidableEq α] (o : Object α) (book : Rulebook α) : Nat :=
  (o.chapterNumbers book).foldl max 0

/-- CR 715.2e. Identify the current abilities with the final chapter symbol. -/
def Object.finalChapterAbilities [DecidableEq α] (o : Object α) (book : Rulebook α) : List AbilityText :=
  let final := o.finalChapter book
  (o.chapterAbilities book).filterMap fun (n,text) => if n == final then some text else none

/-- CR 702.155b and 715.3b. The offer uses the prospective entrant's
chapter abilities. Multiple instances of read ahead share one offer. -/
def Object.readAheadOffer [DecidableEq α] (o : Object α) (book : Rulebook α) : Option NumberOffer := do
  guard (o.values.face.isSaga && o.values.face.keywords.contains .readAhead)
  let final := o.finalChapter book
  guard (final > 0)
  return .range 1 (some final)

def Object.acceptsStartingLore [DecidableEq α] (o : Object α) (book : Rulebook α) (choice : Option Nat) : Bool :=
  match o.readAheadOffer book, choice with
  | some offer, some n => offer.admits n
  | none, none => true
  | _, _ => false

/-- CR 715.2b and 702.155a. The threshold uses the complete placement.
Read ahead restricts the triggering chapter on the turn of entry. -/
def ChapterAdvance.crosses (advance : ChapterAdvance) (source : Object α) (number : Nat) : Bool :=
  advance.saga == source.ref && advance.before < number && number ≤ advance.after &&
    (!source.values.face.keywords.contains .readAhead ||
      source.card.enteredBattlefieldOn != some advance.turn || advance.after == number)

/-- CR 715.3a–b. Non-Sagas contribute no intrinsic lore. Read ahead uses
the chosen number and its duplicate instances contribute only once. -/
def Object.intrinsicLore (o : Object α) : Nat :=
  if !o.values.face.isSaga then 0
  else if o.values.face.keywords.contains .readAhead then o.card.startingLore.getD 0
  else 1

/-- CR 715.4. A copied chapter did not trigger. The originating occurrence
can still be waiting for a stack position. -/
def AbilityInstance.isUnfinishedChapterOf (a : AbilityInstance α) (r : Ref) : Bool :=
  a.source == r && !a.copied && a.delayed.isNone &&
    (match a.origin with | .trigger (.chapter _) .. => true | _ => false)

def State.sagaReadyToSacrifice [DecidableEq α] (s : State α) (o : Object α) (book : Rulebook α) : Bool :=
  if o.zone != .battlefield || !o.values.face.isSaga then false else
  let final := o.finalChapter book
  final > 0 && final ≤ o.card.counters.count .lore &&
    !s.waiting.any (·.isUnfinishedChapterOf o.ref) &&
    !s.stackAbilities.any (·.ability.isUnfinishedChapterOf o.ref)

end Qedh
