import Qedh

namespace Qedh.Tests.Inspection
open Cards

example [DecidableEq α] : DecidableEq (State α) := inferInstance
example [DecidableEq α] : DecidableEq (Rulebook α) := inferInstance

-- Rules and their raw instructions can be inspected before interpreting them.
example : book.lookup .growth = .spell
    { targetSlots := [.object (.both (.inZone .battlefield) (.hasType .creature))]
      instructions := [.modifyTargetUntilEndOfTurn (.atIndex 0) ⟨3, 3⟩] } := by decide
example : duringOwnSearch ≠ opponentsCastFromHand := by decide

private def target : Ref := ⟨0, 0⟩
private def bears : Card Text := { printed := grizzlyBears, owner := .two, place := .battlefield .two }
private def growth : Card Text := { printed := giantGrowth, owner := .one, place := .hand }
private def persistent : Effect Text :=
  { layer := .color, timestamp := 4, selector := .ref target, change := .setColors [.blue] }

private def initial : State Text := {
  cards := [bears, growth], effects := [persistent], step := .endStep, mana := ⟨[.colored .green], []⟩ }

private def castGrowth : Move :=
  .act .one (.cast ⟨1, 0⟩ [.object target]) { spent := [.colored .green] }

private def onStack : State Text := { initial with
  cards := [bears, { growth with
    place := .stack .one [.object target], generation := 1, objectTimestamp := 5, castingChoice := some (.byAction .ordinary),
    castRecord := some ⟨.one, .outsideSorceryTime, some (.hand .one)⟩,
    manaSpentToCast := [.colored .green],
    declaredCost := some {
      base := some {mana.exact := [.colored .green]}, adjustments := [], choices := {}
      total := {mana.exact := [.colored .green]}} }]
  mana := .both [], spellsCastThisTurn := ⟨1,0⟩, manaSpentCastingThisTurn := ⟨1,0⟩ }

private def resolvedEffect : Effect Text := {
  layer := .ptModify, timestamp := 6, duration := .untilEndOfTurn,
  selector := .ref target, change := .addStats ⟨3, 3⟩, resolvedFrom := onStack.stack.head? }

private def resolved : State Text := { initial with
  cards := [bears, { growth with
    place := .graveyard, generation := 2, objectTimestamp := 7 }]
  mana := .both [], spellsCastThisTurn := ⟨1,0⟩, manaSpentCastingThisTurn := ⟨1,0⟩, effects := [persistent, resolvedEffect] }

private def passes : List Move := [.act .one .pass, .act .two .pass]

-- Expected endpoints are built independently of the transition and resolution functions.
example : Transitions book initial castGrowth onStack := by decide
theorem growth_resolution : Plays book initial (castGrowth :: passes) resolved := by decide +kernel
example : ¬ Plays book initial (castGrowth :: passes) { resolved with effects := [persistent] } := by decide +kernel
example : resolved ≠ { resolved with life := ⟨20, 19⟩ } := by decide
example : resolved ≠ { resolved with effects := [persistent, { resolvedEffect with timestamp := 7 }] } :=
  by decide

-- A custom query reads the object reference and actual delta from the resulting state.
private def temporaryBoost (e : Effect α) : Option (Ref × Stats) :=
  match e.selector, e.change, e.duration with
  | .ref r, .addStats delta, .untilEndOfTurn => some (r, delta)
  | _, _, _ => none

example : (replay book initial (castGrowth :: passes)).map (fun s => s.effects.filterMap temporaryBoost) =
    some [(target, ⟨3, 3⟩)] := by decide +kernel
example : (replay book initial (castGrowth :: passes ++ passes)).map State.effects = some [persistent] :=
  by decide +kernel

-- This statement holds at every cleanup and for every ability vocabulary.
example [DecidableEq α] (s : State α) (e : Effect α) (temporary : e.duration = .untilEndOfTurn) :
    e ∉ (finishCleanup s).effects := by
  intro h
  have := (List.mem_filter.mp (finishCleanup_effects s _ h)).2
  simp [temporary] at this

-- This is the pre-declaration procedure. Check the entire ordered batch for
-- every board, including lethal damage and an indestructible zero-toughness creature.
private def previousDeath (o : Object α) : Option StateBasedAction := do
  guard (o.zone == .battlefield)
  let pt ← o.creatureStats
  if pt.toughness ≤ 0 then return .die o.ref .zeroToughness
  guard (pt.toughness ≤ (o.card.damage : Int) && !o.values.face.keywords.contains .indestructible)
  return .die o.ref .lethalDamage

private def previousToken (o : Object α) : Option StateBasedAction :=
  if o.card.isToken && o.zone != .battlefield then some (.ceaseToken o.ref) else none

private theorem deathCandidates (b : Board α) (o : Object α) :
    creatureDeathRules.filterMap (·.candidate b o) = (previousDeath o).toList := by
  by_cases hz : o.zone = .battlefield <;> cases hp : o.creatureStats with
  | none => simp [creatureDeathRules, cr704_5f, lethalMarkedDamage, ObjectSBARule.candidate,
      ObjectFilter.matches, previousDeath, hz, hp, guard]
  | some pt =>
    by_cases ht : pt.toughness ≤ 0 <;> by_cases hd : pt.toughness ≤ (o.card.damage : Int) <;>
      by_cases hk : Keyword.indestructible ∈ o.values.face.keywords <;>
      simp [creatureDeathRules, cr704_5f, lethalMarkedDamage, ObjectSBARule.candidate,
        ObjectFilter.matches, previousDeath, hz, hp, ht, hd, hk, guard, List.filterMap]

private theorem tokenCandidate (b : Board α) (o : Object α) :
    tokenOutsideBattlefield.candidate b o = previousToken o := by
  by_cases hz : o.zone = .battlefield <;> cases hk : o.card.isToken <;>
    simp [tokenOutsideBattlefield, ObjectSBARule.candidate, ObjectFilter.matches, previousToken, hz, hk]

private theorem collectOne (f : β → Option γ) (xs : List β) :
    (xs.flatMap fun x => (f x).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [List.filterMap, h, ih]

theorem objectBatchPreserved (b : Board α) :
    ObjectSBARule.collect tokenAndCreatureRules b = b.filterMap previousToken ++ b.filterMap previousDeath := by
  simp only [ObjectSBARule.collect, tokenAndCreatureRules, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, deathCandidates, collectOne]
  congr 1
  induction b with
  | nil => rfl
  | cons o os ih =>
    simp only [List.flatMap_cons, List.filterMap_cons, tokenCandidate, List.filterMap_nil]
    cases h : previousToken o <;> simp_all [List.filterMap_cons, tokenCandidate]

end Qedh.Tests.Inspection
