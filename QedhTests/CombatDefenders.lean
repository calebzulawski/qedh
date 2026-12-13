import Qedh.Play
import QedhTests.XMage

namespace Qedh.Tests.CombatDefenders
open Cards Oracle.Builtin

private def r (i : Nat) (generation := 0) : Ref := ⟨i,generation⟩
private def field (f : Face Text) (p : Player) : Card Text :=
  {printed := f, owner := p, place := .battlefield p, controlledSinceTurnBegan := some p}
private def siege : Card Text :=
  {field cardInvasionOfBelenon .one with protector := some .two, counters := List.replicate 5 .defense}
private def walker : Card Text :=
  {field {name := "Walker", types := [.planeswalker], startingLoyalty := 4} .two with counters := List.replicate 4 .loyalty}
private def start : State Text :=
  {cards := [field {grizzlyBears with abilities := [.keyword .shroud]} .one, field grizzlyBears .one,
      siege, walker, {printed := windshaperPlanetar, owner := .two, place := .hand}],
   step := .attackers, window := .turnAction, mana := ⟨[],List.replicate 5 (.colored .white)⟩}

private def passes (p : Player) : List Move := [.act p .pass,.act p.opponent .pass]
private def castAngel (s : State Text) : Option (State Text) := do
  let priority ← play? book s (.act .one .pass)
  let cast ← Play.prepareCast? book priority .two (r 4)
  replay book priority (cast :: passes .two)

private def original : List Attack := [⟨r 0,.player .two⟩, ⟨r 1,.object (r 2)⟩]
private def offer : Option (State Text) := do
  let declared ← play? book start (.act .one (.attackDefenders original))
  let entered ← castAngel declared
  let [trigger] := entered.waiting | none
  replay book entered (.stackTriggers .two [.plain trigger.id []] :: passes .one)

theorem planetar_cast_outside_attackers : (do
    let entered ← castAngel {start with step := .upkeep, window := .priority .one}
    return entered.waiting.isEmpty && (entered.board.lookup (r 4 2)).any (·.zone == .battlefield)) = some true := by decide

/-- The opponent can choose for both attacking creatures, even the one with shroud.
One creature attacks an opposing planeswalker, the other a Siege its controller owns. -/
private def planetarCombat : Option (PerPlayer Int × Option Nat × Option Nat) := do
    let s ← offer
    let options := [Target.player .two,.object (r 2),.object (r 3)]
    guard (Play.decision s book == .reselectDefenders .two [(r 0,options),(r 1,options)] true)
    let answer : List Attack := [⟨r 0,.object (r 3)⟩,⟨r 1,.object (r 2)⟩]
    guard ((play? book s (.reselectDefenders .one answer)).isNone &&
      (play? book s (.reselectDefenders .two [⟨r 0,.player .one⟩])).isNone &&
      (play? book s (.reselectDefenders .two [⟨r 0,.object (r 1)⟩])).isNone &&
      (play? book s (.reselectDefenders .two [⟨r 0,.player .two⟩,⟨r 0,.object (r 2)⟩])).isNone)
    let untouched ← play? book s (.reselectDefenders .two [])
    guard (untouched.isAttackingPlayer .one .two && untouched.hasAttackedPlayer .one .two)
    let t ← play? book s (.reselectDefenders .two [⟨r 0,.object (r 3)⟩])
    guard ((play? book s (.reselectDefenders .two answer.reverse)) == some t)
    guard (t.stack.isEmpty && t.waiting.isEmpty && t.attackHistory == [⟨1,.one,original,[]⟩] &&
      t.hasAttackedPlayer .one .two && !t.isAttackingPlayer .one .two && t.attackingCreatures == [r 0,r 1])
    let blockers ← replay book t (passes .one)
    let damage ← replay book blockers (.act .two (.block []) :: passes .one)
    let hits ← forcedDamage? damage
    let dealt ← play? book damage (.act .one (.damage hits))
    return (dealt.life, (dealt.cards[2]?.map (·.counters.count .defense)),
      (dealt.cards[3]?.map (·.counters.count .loyalty)))

#guard planetarCombat == some (⟨20,20⟩,some 3,some 2)

/-- Declaring against this player would cost mana. A tapped creature with defender
can be redirected to the player during combat without paying or declaring again. -/
theorem reselect_ignores_declaration : (do
    let prison := field {grizzlyBears with abilities := [.combatCost {
      scope := .attack .any (.player .controller), price := {mana := {generic := 2}}}]} .two
    let raw := {start with cards := [field grizzlyBears .one, prison, siege], mana := .both []}
    let attack ← play? book raw (.act .one (.attackDefenders [⟨r 0,.object (r 2)⟩]))
    let changed := attack.edit (r 0) fun c => {c with printed.abilities := [.keyword .defender]}
    let blocked := {changed with blocks := [⟨r 1,r 0⟩]}
    guard (!canAttack blocked.board .one (r 0) && (blocked.reselectDefenders? [r 0] []).isNone)
    let t ← blocked.reselectDefenders? [r 0] [⟨r 0,.player .two⟩]
    return t.blocks == blocked.blocks && t.cards == blocked.cards && t.mana == blocked.mana &&
      t.isAttackingPlayer .one .two && !t.hasAttackedPlayer .one .two) = some true := by decide

/-- CR 506.6. Attacking a Siege does not affect the declaration against the
player. Redirecting the second attacker changes only the current count. -/
theorem attack_player_alone : (do
    let declared ← play? book start (.act .one (.attackDefenders original))
    let history ← declared.attackHistory.head?
    let redirected ← declared.reselectDefenders? [r 1] [⟨r 1,.player .two⟩]
    let removed := redirected.observeTransition (redirected.moveToTop (r 0) .graveyard)
    return history.attacksPlayerAlone (r 0) .two && !history.attacksPlayerAlone (r 1) .two &&
      declared.isAttackingPlayerAlone (r 0) .two && !redirected.isAttackingPlayerAlone (r 0) .two &&
      removed.isAttackingPlayerAlone (r 1) .two && removed.attackHistory == [history]) = some true := by decide

theorem redirected_damage : (do
    let s := {start with step := .damage, attackers := [r 0]}
    let siegeAttack ← s.reselectDefenders? [r 0] [⟨r 0,.object (r 2)⟩]
    let walkerAttack ← s.reselectDefenders? [r 0] [⟨r 0,.object (r 3)⟩]
    let lost := walkerAttack.observeTransition (walkerAttack.moveToTop (r 3) .exile)
    let permits := fun (st : State Text) hits => attackerDamageOK st st.board (r 0) hits
    return permits s [⟨r 0,.player .two,2⟩] &&
      permits siegeAttack [⟨r 0,.object (r 2),2⟩] && !permits siegeAttack [⟨r 0,.player .two,2⟩] &&
      permits walkerAttack [⟨r 0,.object (r 3),2⟩] && permits lost [] &&
      !permits lost [⟨r 0,.player .two,2⟩]) = some true := by decide

/-- The same defending-player operand works against a Siege or planeswalker
and after the attacking object leaves. A new incarnation cannot inherit its history. -/
theorem defending_player_history : (do
    let s ← play? book start (.act .one (.attackDefenders [⟨r 0,.object (r 2)⟩,⟨r 1,.object (r 3)⟩]))
    let source ← s.board.lookup (r 0)
    let read := fun (t : State Text) (obj : Ref) =>
      SinglePlayer.resolve t (.spell source) (⟨[],rfl⟩ : TargetBindings []) (.defendingPlayerOf (.specific obj))
    let left := s.observeTransition (s.moveToTop (r 0) .graveyard)
    let empty := s.observeTransition (s.moveToTop (r 3) .exile)
    let later := empty.observeTransition (empty.moveToTop (r 1) .graveyard)
    let endCombat := advanceStep {s with step := .endCombat} book
    let turn := enterUntap endCombat .two 2
    return read s (r 0) == some .two && read s (r 1) == some .two && read left (r 0) == some .two &&
      (read left (r 0 1)).isNone && (read empty (r 1)).isNone && (read later (r 1)).isNone &&
      endCombat.attackingCreatures.isEmpty && read endCombat (r 0) == some .two &&
      endCombat.attackHistory == s.attackHistory && turn.attackHistory == s.attackHistory) = some true := by decide

/-- Distinct afflict occurrences both survive their source leaving before resolution.
Becoming blocked by two creatures produces only one occurrence of each ability. -/
theorem afflict_instances : (do
    let khenra := {grizzlyBears with abilities := [.keyword (.afflict 1), .keyword (.afflict 2)]}
    let s : State Text := {start with cards := [field khenra .one,field grizzlyBears .two,
      field grizzlyBears .two,siege]}
    let declared ← play? book s (.act .one (.attackDefenders [⟨r 0,.object (r 3)⟩]))
    let ready ← replay book declared (passes .one)
    let blocked ← play? book ready (.act .two (.block [⟨r 1,r 0⟩,⟨r 2,r 0⟩]))
    guard (blocked.waiting.length == 2)
    let stacked ← play? book blocked (.stackTriggers .one (blocked.waiting.map fun a => .plain a.id []))
    let gone := stacked.observeTransition (stacked.moveToTop (r 0) .exile)
    let done ← replay book gone (passes .one ++ passes .one)
    return done.life) = some ⟨20,17⟩ := by decide +kernel

theorem afflict_definition [DecidableEq α] (rules : Rulebook α) (n : Nat) :
    let ability : Ability α := .keyword (.afflict n)
    ability.category rules = .triggered ∧ ability.text? rules = some (.triggered
      (.blocking {kinds := [.becomesBlocked], creature := .thisObject})
      {instructions := [.changeLife (.one (.defendingPlayerOf .source)) (-(n : Int))]}) := ⟨rfl,rfl⟩

theorem self_in_range [DecidableEq ι] (seats : Seating ι) (p : ι) (radius : Nat) (member : p ∈ seats.players) :
    p ∈ seats.rangeOfInfluence p radius := by
  have found (xs : List ι) (h : p ∈ xs) : xs[xs.idxOf p]? = some p := by
    induction xs with
    | nil => simp at h
    | cons x xs ih =>
      by_cases same : x = p
      · subst x; simp
      · have tail : p ∈ xs := by simpa [Ne.symm same] using h
        simpa [List.idxOf_cons, cond_eq_if, beq_iff_eq, same] using ih tail
  simp only [Seating.rangeOfInfluence, member, if_true, List.mem_filterMap]
  exact ⟨(p,seats.players.idxOf p),List.mk_mem_zipIdx_iff_getElem?.mpr (found _ member),by simp⟩

-- Old snapshots retain the current declaration, but cannot describe earlier
-- combats. A present empty history in a new snapshot is preserved exactly.
#guard (do
  let s ← offer
  let roundTrip ← (XMage.roundTripState s).toOption
  guard (roundTrip == s && (play? book roundTrip (.reselectDefenders .two [])).isSome)
  let obj ← (Lean.toJson s).getObj?.toOption
  let fields := obj.toList.filter (fun (k,_) => k != "attackHistory" && k != "lastDefendingPlayers")
  let legacy ← (XMage.decodeState (Lean.Json.mkObj fields)).toOption
  return legacy.attackHistory == [⟨1,.one,original,[]⟩] && legacy.defendingPlayerFor? (r 0) == some .two) == some true

private def seats : Seating Nat :=
  ⟨⟨0,some 0⟩,⟨1,none⟩,[⟨2,some 0⟩,⟨3,none⟩,⟨4,none⟩],by decide⟩

theorem multiplayer_reselection :
    seats.rangeOfInfluence 0 0 = [0] ∧ seats.rangeOfInfluence 0 1 = [0,1,4] ∧
    seats.rangeOfInfluence 3 1 = [2,3,4] ∧ seats.rangeOfInfluence 0 2 = [0,1,2,3,4] ∧
    seats.reselectionSeats 0 none (some (seats.rangeOfInfluence 0 1)) = [1,4] ∧
    seats.reselectionSeats 0 (some 1) (some (seats.rangeOfInfluence 0 1)) = [1] ∧
    seats.reselectionSeats 0 (some 3) (some (seats.rangeOfInfluence 0 1)) = [] ∧
    seats.reselectionSeats 0 (some 2) = [] := by decide

end Qedh.Tests.CombatDefenders
