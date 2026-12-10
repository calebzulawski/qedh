import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.PowerToughness
open Cards

private def r (i : Nat) (gen := 0) : Ref := ⟨i,gen⟩
private def card (f : Face Text) (place := Place.battlefield .one) (owner := Player.one) : Card Text :=
  {printed := f,owner,place}
private def effect (layer : Layer) (time : Nat) (change : Modification Text) : Effect Text :=
  {layer,timestamp := time,selector := .ref (r 0),change}
private def pt (s : State Text) (ref : Ref) := (s.board.lookup ref).bind Object.powerToughness
private def value (s : State Text) (axis : StatAxis) (view : StatView) :=
  (s.board.lookup (r 0)).bind (·.stat? axis view)

theorem printed_boxes :
    let f := {grizzlyBears with stats := some ⟨2,3⟩}
    let p : CardPrinting Text := {oracle := f, fields := [⟨.powerToughness,"2/3",.lowerRight⟩]}
    f.printedPTBox? = some "2/3" ∧ p.printedPTFields = ["2/3"] ∧
      tarmogoyf.printedPTBox? = some "*/1+*" ∧
      lostOrderOfJarkeld.printedPTBox? = some "1+*/1+*" ∧ primalClay.printedPTBox? = some "*/*" ∧
      forest.printedPTBox? = none ∧ ((card f).baseObject 0).creatureStats = some ⟨2,3⟩ := by decide

theorem count_types :
    let both := {forest with types := [.artifact,.land]}
    let s : State Text := {cards := [card tarmogoyf,card both .graveyard,card forest .graveyard .two,
      card grizzlyBears .graveyard .two, {card giantGrowth .graveyard with kind := .token},card giantGrowth .hand]}
    pt s (r 0) = some ⟨3,4⟩ ∧ tarmogoyf.outsideGameStats? .two s.board = some ⟨3,4⟩ ∧
      pt (s.moveToTop (r 5) .graveyard) (r 0) = some ⟨4,5⟩ := by decide

theorem lost_order : (do
    let s : State Text := {cards := [card lostOrderOfJarkeld .hand,card grizzlyBears (.battlefield .two) .two]}
    guard (pt s (r 0) == some ⟨1,1⟩ && lostOrderOfJarkeld.outsideGameStats? .one s.board == some ⟨1,1⟩)
    let entered ← enterBattlefield? book s (r 0) .one
    let ref := r 0 1
    guard (pt entered ref == some ⟨2,2⟩ && entered.cards[0]?.any (·.chosenPlayer == some .two))
    let control : Effect Text := {layer := .control,timestamp := 9,selector := .ref ref,change := .setController .two}
    let stolen := {entered with effects := [control]}
    guard (pt stolen ref == some ⟨3,3⟩)
    let back := stolen.moveToTop ref .hand
    return pt back (r 0 2) == some ⟨1,1⟩ && back.cards[0]?.any (·.chosenPlayer.isNone)) = some true := by decide

theorem all_layers :
    let s : State Text := {cards := [{card tarmogoyf with counters := [.plusOne]},card forest .graveyard],effects := [
      effect .ptSwitch 1 .switchStats, effect .ptModify 2 (.addStats ⟨2,-2⟩),effect .ptSet 9 (.setStat .power 4)]}
    value s .power .base = some 4 ∧ value s .toughness .base = some 2 ∧
      pt s (r 0) = some ⟨1,7⟩ ∧
      pt {s with effects := effect .ptSwitch 11 .switchStats :: s.effects} (r 0) = some ⟨7,1⟩ ∧
      (s.board.lookup (r 0)).any ((ObjectFilter.statAtMost .toughness .base 2).matches s.board) ∧
      !(s.board.lookup (r 0)).any ((ObjectFilter.statAtMost .toughness .current 2).matches s.board) := by decide

theorem setting_sublayers (r : Ref) (d : StatDefinition) (time : Nat) :
    (StatSetting.definition (α := Text) r d none).layer = .ptDefine ∧
    (StatSetting.definition (α := Text) r d (some time)).layer = .ptSet ∧
    (StatSetting.definition (α := Text) r d (some time)).timestamp = time := ⟨rfl,rfl,rfl⟩

theorem granted_definition :
    let d := StatDefinition.both (.constant 6)
    let grant := effect .ability 9 (.grantAbilities [.defineStats d])
    let setter := effect .ptSet 5 (.setStats ⟨2,2⟩)
    let s : State Text := {cards := [card tarmogoyf], effects := [grant,setter]}
    pt s (r 0) = some ⟨6,6⟩ ∧
      pt {s with effects := [grant,{setter with timestamp := 10}]} (r 0) = some ⟨2,2⟩ ∧
      pt {s with cards := [card tarmogoyf .hand],effects := [grant]} (r 0) = some ⟨0,1⟩ ∧
      pt {s with effects := [effect .ability 10 (.setAbilities [])]} (r 0) = some ⟨0,1⟩ := by decide

private def vehicle : Face Text :=
  {name := "Vehicle", types := [.artifact], subtypes := [.classified .artifact "Vehicle"],stats := some ⟨3,4⟩}

theorem inactive_vehicle :
    let bonus := effect .ptModify 1 (.addStats ⟨1,1⟩)
    let animate := effect .typeLine 2 (.typeLine [.addTypes [.creature]])
    let s : State Text := {cards := [card vehicle],effects := [bonus]}
    (s.board.lookup (r 0)).any (fun o => !ObjectFilter.hasStats.matches s.board o) ∧
      pt s (r 0) = none ∧ pt {s with cards := [card vehicle .hand],effects := []} (r 0) = some ⟨3,4⟩ ∧
      pt {s with effects := [bonus,animate]} (r 0) = some ⟨4,5⟩ ∧
      pt {s with cards := [card forest .hand]} (r 0) = none := by decide

theorem undefined_axes :
    let missing := {grizzlyBears with stats := none}
    let s : State Text := {cards := [card missing]}
    pt s (r 0) = some ⟨0,0⟩ ∧
      pt {s with effects := [effect .ptSet 1 (.setStat .toughness 3)]} (r 0) = some ⟨0,3⟩ ∧
      pt {s with effects := [effect .ptSet 1 (.setStat .power (-2))]} (r 0) = some ⟨-2,0⟩ := by decide

private def clayQuestion : Option (State Text) :=
  replay book {cards := [card primalClay (.stack .one [])]} [.act .one .pass,.act .two .pass]

theorem choose_form : (do
    let s ← clayQuestion
    guard ((s.board.inZone .battlefield).isEmpty && pt s (r 0) == some ⟨0,0⟩)
    guard ((play? book s (.chooseEntryForm .two 2)).isNone && (play? book s (.chooseEntryForm .one 3)).isNone)
    let next ← play? book s (.chooseEntryForm .one 2)
    let ref := r 0 1
    let f ← next.copiableFace? ref
    guard (f.stats == some ⟨1,6⟩ && f.keywords.contains .defender && f.subtypes.contains (.classified .creature "Wall"))
    guard (pt {cards := [card f .hand]} (r 0) == some ⟨0,0⟩ && f.outsideGameStats? .one next.board == some ⟨0,0⟩)
    let modified : Effect Text := {layer := .ptSet,timestamp := 7,selector := .ref ref,change := .setStats ⟨9,9⟩}
    guard (({next with effects := [modified]}).copiableFace? ref == some f)
    let bounced := next.moveToTop ref .hand
    guard (pt bounced (r 0 2) == some ⟨0,0⟩)
    let again ← enterBattlefield? book bounced (r 0 2) .one (forms := [1])
    let other ← again.copiableFace? (r 0 3)
    return other.stats == some ⟨2,2⟩ && other.keywords.contains .flying && !other.keywords.contains .defender) = some true := by decide

private def extraForms : Bool := (do
  let s ← clayQuestion
  let saved ← (Lean.fromJson? (α := State Text) (Lean.toJson s)).toOption
  guard (saved == s)
  let base : State Text := {cards := [card primalClay (.stack .one [])],window := .resolving}
  let some origin := base.stack.head? | none
  let pending := createTokenFaces book base [.two] primalClay 2 (some origin)
  guard (pending.cards.length == 1)
  let q ← play? book pending (.chooseEntryForm .two 2)
  guard (q.cards.length == 1)
  let committed ← play? book q (.chooseEntryForm .two 1)
  return pt committed (r 1) == some ⟨1,6⟩ && pt committed (r 2) == some ⟨2,2⟩) == some true

#guard extraForms

private def definitionSnapshots : Bool := (do
  let formula := StatDefinition.both (.constant 2)
  let oldStats := Lean.Json.mkObj [("defineStats", Lean.Json.mkObj
    [("formula", Lean.toJson formula), ("grantedAt", .null)])]
  let oldBearer := Lean.Json.mkObj [("bearerGrants", Lean.Json.mkObj
    [("host", Lean.toJson ObjectFilter.any), ("granted", oldStats)])]
  let restored ← (Lean.fromJson? (α := Ability Text) oldBearer).toOption
  guard (restored == .bearerGrants .any (.defineStats formula))
  let oldRule := Lean.Json.mkObj [("selector", Lean.toJson ObjectFilter.any),
    ("change", Lean.toJson (TemporaryChange.keyword .flying)), ("controllers", Lean.toJson RelativePlayers.everyone)]
  let rule ← (Lean.fromJson? (α := ContinuousRule) oldRule).toOption
  guard (rule == {selector := .any, change := .keyword .flying})
  let face := {grizzlyBears with abilities := [Ability.keyword .devoid, .defines (.colors .all),
    .continuous {rule with sourceScope := .only [.graveyard], recipientScope := .except [.hand]}]}
  let s : State Text := {cards := [card face .graveyard]}
  return (← (XMage.roundTripState s).toOption) == s) == some true

#guard definitionSnapshots

end Qedh.Tests.PowerToughness
