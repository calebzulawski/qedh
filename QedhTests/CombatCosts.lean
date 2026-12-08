import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.CombatCosts
open Cards

private def r (i : Nat) : Ref := ⟨i,0⟩
private def green := Mana.colored .green
private def inPlay (p : Player) (f : Face Text) : Card Text :=
  {printed := f, owner := p, place := .battlefield p, controlledSinceTurnBegan := some p}
private def bear (p : Player) (abilities : List (Ability Text) := []) :=
  inPlay p {grizzlyBears with abilities}
private def tax (scope : CombatCostScope) (mana : Nat := 1) (life : Nat := 0)
    (condition : ObjectFilter := .any) : Ability Text :=
  .combatCost {scope, price := {mana := {generic := mana}, life}, whileSource := condition}
private def attack (cards : List (Card Text)) : State Text := {cards, step := .attackers, window := .turnAction}
private def walk := inPlay .two {name := "Walker", types := [.planeswalker], startingLoyalty := 4}
theorem vigilance_category [DecidableEq α] (book : Rulebook α) :
    (Ability.keyword .vigilance).category book = .staticAbility := rfl

private def mustAttack := Ability.combatRequirement (α := Text) (.attack .thisObject)
private def mustBlock := Ability.combatRequirement (α := Text) (.block .thisObject)
private def attacks (rs : List Ref) := CombatDeclaration.attackers (rs.map fun x => ⟨x,.player .two⟩)

/-- A player with enough mana may still decline a tax, for either or both
creatures. A free planeswalker defender must be attacked if it is the only
way to obey a creature's attack requirement without paying. -/
theorem may_decline_independently :
    let prison := bear .two [tax (.attack .any (.player .controller))]
    let s := attack [bear .one [mustAttack], bear .one [mustAttack], prison, inPlay .one forest]
    let withWalker := {s with cards := s.cards ++ [walk]}
    isLegal book s .one (.attack []) = true ∧ isLegal book s .one (.attack [r 0]) = true ∧
    isLegal book s .one (.attack [r 0,r 1]) = false ∧ isLegal book withWalker .one (.attack []) = false ∧
    (play? book withWalker (.act .one (.attackDefenders [⟨r 0,.object (r 4)⟩,⟨r 1,.object (r 4)⟩]))).isSome = true :=
  by decide

/-- CR 508.1f/h/i. The attacking creature is already tapped when looking
for mana sources. Vigilance makes its own mana ability available. -/
theorem attacker_mana_after_tapping : (do
    let price := tax (.attack .thisObject)
    let elf := bear .one [price,.tapForMana green]
    let s := attack [elf]
    guard (!isLegal book s .one (.attack [r 0]))
    let vig := attack [bear .one [price,.tapForMana green,.keyword .vigilance]]
    let m ← Play.prepareCombat? book vig .one (attacks [r 0])
    let t ← play? book vig m
    return (t.attackers,t.cards.map (·.tapped),t.mana .one)) = some ([r 0],[true],[]) := by decide

/-- The proposed attack itself can make a cost appear or disappear. The
maximum-requirement comparison considers the cost of actually taking each
alternative. A creature with no other source of mana can always stay home
if attacking with it would turn its own tax on. -/
theorem requirements_use_actual_price :
    let demand := fun cond => attack [bear .one [mustAttack, tax (.attack .thisObject) 1 0 cond]]
    let turnsOn := demand .tapped
    let turnsOff := demand (.neg .tapped)
    isLegal book turnsOn .one (.attack []) = true ∧ isLegal book turnsOn .one (.attack [r 0]) = false ∧
    isLegal book turnsOff .one (.attack []) = false ∧ isLegal book turnsOff .one (.attack [r 0]) = true := by decide

/-- CR 508.1h/j. Funding the attack turns off the tax source. The cost still
needs both units. A partial payment has no successor. -/
theorem locked_attack_price : (do
    let src := bear .one [tax (.attack .any) 2 0 (.neg .tapped),.tapForMana green]
    let s := attack [bear .one,src,inPlay .one forest]
    let d := attacks [r 0]
    let cost := (d.prepare s).total
    let payment : Payment := {taps := [(r 1,green),(r 2,green)],spent := [green,green]}
    guard ((play? book s (.act .one (.attack [r 0]) {taps := [(r 1,green)], spent := [green]})).isNone)
    let t ← play? book s (.act .one (.attack [r 0]) payment)
    return (cost.mana.generic,(d.charges t.board).isEmpty,t.cards.map (·.tapped))) = some (2,true,[true,true,true]) :=
  by decide

private def blocking : State Text :=
  {cards := [bear .one,bear .one,bear .two [mustBlock,.blockAllowance .anyNumber,
      tax (.block .thisObject), tax (.blockAgainst .thisObject .any) 0 1,.tapForMana green]],
   step := .blockers, window := .turnAction, attackers := [r 0,r 1]}

/-- CR 509.1c–f. One creature blocks two attackers. It pays its per-blocker
cost once and the per-pair cost twice. It can tap itself to make the mana. -/
theorem multi_block_payment : (do
    let pairs := [Block.mk (r 2) (r 0),Block.mk (r 2) (r 1)]
    let d := CombatDeclaration.blockers pairs
    let cost := (d.prepare blocking).total
    guard (isLegal book blocking .two (.block []))
    guard ((play? book blocking (.act .two (.block pairs))).isNone)
    let move ← Play.prepareCombat? book blocking .two d
    let t ← play? book blocking move
    return (cost.mana.generic,cost.life,t.blocks,t.life .two,t.cards.map (·.tapped))) =
    some (1,2,[⟨r 2,r 0⟩,⟨r 2,r 1⟩],18,[false,false,true]) := by decide

/-- An untaxed blocker must still block. A life-only cost gives the player
no opportunity to activate mana abilities during the declaration. -/
theorem free_block_and_life_only : (do
    let s := {blocking with cards := [bear .one,bear .one,
      bear .two [mustBlock, tax (.block .thisObject) 0 2,.tapForMana green],bear .two [mustBlock]]}
    let free := Block.mk (r 3) (r 0)
    let paid := Block.mk (r 2) (r 1)
    guard (!isLegal book s .two (.block []) && isLegal book s .two (.block [free]))
    guard ((play? book s (.act .two (.block [free,paid]) {taps := [(r 2,green)]})).isNone)
    let poor := {s with life := s.life.set .two 1}
    guard (!isLegal book poor .two (.block [free,paid]))
    let t ← play? book s (.act .two (.block [free,paid]))
    return (t.life .two,t.blocks.length,t.mana .two)) = some (18,2,[]) := by decide

end Qedh.Tests.CombatCosts
