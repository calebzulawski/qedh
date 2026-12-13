import Qedh.Game

namespace Qedh.Tests.Evasion

private def creature (controller : Player) (keywords : List Keyword) (colors : List Color)
    (power : Int) (artifact : Bool := false) : Card Unit :=
  let types := if artifact then [CardType.artifact, .creature] else [.creature]
  let printed : Face Unit :=
    {name := "Creature", types, colors, stats := some ⟨power, 5⟩, abilities := keywords.map Ability.keyword}
  {printed, owner := controller, place := .battlefield controller}

private def permits (attacker blocker : Card Unit) : Bool :=
  let s : State Unit := {
    cards := [attacker, blocker], step := .blockers,
    window := .turnAction, attackers := [⟨0, 0⟩]}
  isLegal .empty s .two (.block [⟨⟨1, 0⟩, ⟨0, 0⟩⟩])

theorem defender_and_haste :
    let stats := fun keywords => {creature .one keywords [] 2 with controlledSinceTurnBegan := some .one}
    let fresh := fun keywords => creature .one keywords [] 2
    let canAttackWith := fun c => canAttack ({cards := [c]} : State Unit).board .one ⟨0, 0⟩
    let canUseSymbols := fun c : Card Unit => (c.baseObject 0).canUseCreatureSymbols .one
    canAttackWith (stats []) && !canAttackWith (stats [.defender, .defender]) &&
      !canAttackWith (fresh []) && canAttackWith (fresh [.haste, .haste]) &&
      !canUseSymbols (fresh []) && canUseSymbols (fresh [.haste, .haste]) := by decide

theorem keyword_categories :
    let keywords : List Keyword := [.defender, .haste, .reach, .firstStrike, .doubleStrike, .flash, .indestructible]
    keywords.map (fun k => (Ability.keyword k : Ability Unit).category .empty) =
      List.replicate keywords.length .staticAbility := by decide

theorem flying_and_reach :
    let flier := creature .one [.flying, .flying] [] 2
    let ground := creature .one [] [] 2
    let airborne := creature .two [.flying] [] 2
    let reach := creature .two [.reach, .reach] [] 2
    let ordinary := creature .two [] [] 2
    permits flier airborne && permits flier reach && !permits flier ordinary &&
      permits ground airborne && permits ground ordinary := by decide

/-- Intimidate reads shared color. Fear specifically reads black.
A colorless artifact creature can block either. -/
theorem intimidate_and_fear :
    let intimidate := creature .one [.intimidate, .intimidate] [.red, .blue] 2
    let fear := creature .one [.fear, .fear] [.red] 2
    let regular := fun colors => creature .two [] colors 2
    let artifact := creature .two [] [] 2 true
    permits intimidate (regular [.blue]) && !permits intimidate (regular [.black]) &&
      !permits intimidate (regular []) && permits intimidate artifact &&
      permits fear (regular [.black]) && !permits fear (regular [.red]) && permits fear artifact := by decide

theorem horsemanship :
    let rider := creature .one [.horsemanship, .horsemanship] [] 2
    let ground := creature .one [] [] 2
    let mountedBlocker := creature .two [.horsemanship] [] 2
    let ordinaryBlocker := creature .two [.reach] [] 2
    permits rider mountedBlocker && !permits rider ordinaryBlocker &&
      permits ground mountedBlocker := by decide

/-- All evasion constraints apply to the same declaration. Skulk compares
signed power and accepts the equality case. -/
theorem skulk_with_flying :
    let sneaky := creature .one [.skulk, .skulk, .flying] [] (-1)
    let flier := fun power => creature .two [.flying] [] power
    let reach := creature .two [.reach] [] (-1)
    let ordinary := creature .two [] [] (-2)
    permits sneaky (flier (-1)) && !permits sneaky (flier 0) && permits sneaky reach &&
      !permits sneaky ordinary &&
      permits (creature .one [] [] 0) (flier 1) := by decide

end Qedh.Tests.Evasion
