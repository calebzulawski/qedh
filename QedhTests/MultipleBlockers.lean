import QedhTests.XMage.Snapshot

namespace Qedh.Tests.MultipleBlockers
open Cards

private def r (i : Nat) : Ref := ⟨i,0⟩
private def creature (p : Player) (power toughness : Int) (abilities : List (Ability Text) := []) : Card Text :=
  {printed := {grizzlyBears with stats := some ⟨power,toughness⟩, abilities}, owner := p,
   place := .battlefield p, controlledSinceTurnBegan := some p}

private def field (abilities : List (Ability Text)) : State Text :=
  {cards := [creature .one 1 1, creature .one 3 3 [.keyword .trample], creature .two 2 2 abilities],
   step := .blockers, window := .turnAction, attackers := [r 0,r 1]}

private def pairs : List Block := [⟨r 2,r 0⟩,⟨r 2,r 1⟩]

/-- A single duty to block is fulfilled once. Independent duties to block
each of two attackers require both pairs when the blocker can do so. -/
theorem multi_block_requirements :
    let duty := Ability.combatRequirement (α := Text) (.block .thisObject)
    let must := Ability.combatRequirement (α := Text) (.beBlocked .thisObject)
    let s := field [.blockAllowance .anyNumber, duty]
    let compelled := {s with cards := [creature .one 1 1 [must],creature .one 3 3 [must],
      creature .two 2 2 [.blockAllowance .anyNumber, duty]]}
    isLegal book s .two (.block (pairs.take 1)) ∧ isLegal book s .two (.block pairs) ∧
    !isLegal book s .two (.block []) ∧ !isLegal book compelled .two (.block (pairs.take 1)) ∧
    isLegal book compelled .two (.block pairs.reverse) := by decide

theorem capacities :
    let block := fun abilities (bs : List Block) => isLegal book (field abilities) .two (.block bs)
    block [] (pairs.take 1) ∧ !block [] pairs ∧ block [.blockAllowance (.additional 1)] pairs ∧
    block [.blockAllowance .anyNumber,.combatRestriction (.maximumBlockers 1)] pairs ∧
    !block [.blockAllowance .anyNumber,.combatRestriction (.minimumBlockers 2)] pairs ∧
    !block [.blockAllowance .anyNumber] (pairs ++ pairs) ∧
    let base := field [.blockAllowance (.additional 1)]
    let blank := {base with effects := [{layer := .ability, timestamp := 1, change := .setAbilities []}]}
    !isLegal book blank .two (.block pairs) ∧
    ({grizzlyBears with abilities := [.blockAllowance (.additional 1),.blockAllowance (.additional 2)]} : Face Text).blockCapacity = some 4 ∧
    ({grizzlyBears with abilities := [.blockAllowance .anyNumber,.blockAllowance (.additional 2)]} : Face Text).blockCapacity = none := by decide

/-- CR 702.19b, first printed example. A 2/2 blocks a 1/1 and a 3/3
with trample. One damage from each attacker is enough to assign lethal. -/
private def damageStep : Option (State Text) := replay book (field [.blockAllowance (.additional 1)])
  [.act .two (.block pairs), .act .one .pass, .act .two .pass]
private def announced : List Hit := [⟨r 0,.object (r 2),1⟩,⟨r 1,.object (r 2),1⟩,⟨r 1,.player .two,2⟩]
private def divided : List Hit := [⟨r 2,.object (r 0),1⟩,⟨r 2,.object (r 1),1⟩]
private def waiting := damageStep.bind fun s => play? book s (.act .one (.damage announced))

theorem shared_trample : (do
    let s ← damageStep
    guard (s.step == .damage && (play? book s (.act .one (.damage [⟨r 0,.object (r 2),1⟩,⟨r 1,.player .two,3⟩]))).isNone)
    let t ← waiting
    return t.window == .assignBlockerDamage announced && t.life == s.life && t.cards == s.cards &&
      t.waiting == s.waiting && Play.decision t book == .damage .two && (forcedDamage? t).isNone &&
      (play? book t (.act .one .pass)).isNone && (play? book t (.act .two .pass)).isNone &&
      (play? book t (.act .one (.damage divided))).isNone && (play? book t (.stateBased [])).isNone) = some true := by decide

theorem choose_defending_damage : (do
    let s ← waiting
    let give := fun hits => play? book s (.act .two (.damage hits))
    guard ((give []).isNone && (give (divided.take 1)).isNone && (give (divided ++ divided)).isNone &&
      (give [⟨r 2,.player .one,2⟩]).isNone && (give [⟨r 0,.object (r 1),2⟩]).isNone &&
      (give [⟨r 2,.object (r 1),2⟩]).isSome && (give [⟨r 2,.object (r 0),2⟩]).isSome)
    let t ← give divided
    return t.life.two == 18 && t.cards.map Card.damage == [1,1,2] && t.window == .priority .one &&
      (pending t).length == 2 && (play? book t (.act .one .pass)).isNone) = some true := by decide

theorem strike_and_departure :
    let base := field [.keyword .doubleStrike, .blockAllowance .anyNumber]
    let first := {base with blocks := pairs, firstStrikers := [r 2], step := .firstDamage}
    let second := {first with step := .damage}
    let gone := {first with removedCreatures := [r 1]}
    let alone := {first with removedCreatures := [r 0,r 1]}
    let zero := {first with cards := [creature .one 1 1, creature .one 3 3, creature .two 0 2]}
    firstStrikeGroup base = [] ∧ firstStrikeGroup first = [r 2] ∧ forcedAttackerDamage? first = some [] ∧
    forcedBlockerDamage? first first.board = none ∧ forcedBlockerDamage? second second.board = none ∧
    forcedBlockerDamage? gone gone.board = some [⟨r 2,.object (r 0),2⟩] ∧
    forcedBlockerDamage? alone alone.board = some [] ∧ forcedBlockerDamage? zero zero.board = some [] := by decide

/-- The first step records its participants. The second uses that record
and checks who has double strike then, even if the ability has since changed. -/
theorem changing_strike_abilities :
    let early := creature .one 1 4 [.keyword .firstStrike, .keyword .firstStrike]
    let double := creature .one 2 4 [.keyword .doubleStrike, .keyword .doubleStrike]
    let ordinary := creature .one 3 4
    let ready : State Text := {
      cards := [early, double, ordinary], step := .blockers, attackers := [r 0, r 1, r 2]}
    let first := advanceStep ready book
    let second := advanceStep first book
    let edit := fun (s : State Text) i ks => s.edit (r i) fun c => {c with printed.abilities := ks.map Ability.keyword}
    let gainedFirst := edit second 2 [.firstStrike]
    let stripped := edit (edit second 0 []) 1 []
    let promoted := edit second 0 [.doubleStrike]
    first.step = .firstDamage ∧ first.firstStrikers = [r 0, r 1] ∧
      forcedDamage? first = some [⟨r 0, .player .two, 1⟩, ⟨r 1, .player .two, 2⟩] ∧
      second.step = .damage ∧ forcedDamage? gainedFirst =
        some [⟨r 1, .player .two, 2⟩, ⟨r 2, .player .two, 3⟩] ∧
      forcedDamage? stripped = some [⟨r 2, .player .two, 3⟩] ∧
      forcedDamage? promoted =
        some [⟨r 0, .player .two, 1⟩, ⟨r 1, .player .two, 2⟩, ⟨r 2, .player .two, 3⟩] ∧
      (advanceStep second book).step = .endCombat := by decide

#guard (do
  let t ← waiting
  let loaded ← (XMage.roundTripState t).toOption
  return loaded == t && play? book loaded (.act .two (.damage divided)) == play? book t (.act .two (.damage divided))) == some true

end Qedh.Tests.MultipleBlockers
