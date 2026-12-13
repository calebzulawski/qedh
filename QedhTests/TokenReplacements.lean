import QedhTests.XMage

namespace Qedh.Tests.TokenReplacements
open Cards

/-- Discovering the same effects in a different order cannot change which
occurrences the affected player may select. This holds for all five classes. -/
theorem choice_independent_of_enumeration {before after : List ρ} (order : before.Perm after)
    (applies : ρ → Bool) (kind : ρ → ReplacementClass) (x : ρ) :
    x ∈ replacementOptions before applies kind ↔ x ∈ replacementOptions after applies kind := by
  simp only [replacementOptions_iff, order.mem_iff]

private def field (f : Face Text) (p := Player.one) : Card Text :=
  {printed := f, owner := p, place := .battlefield p}
private def r (n : Nat) : Ref := ⟨n,0⟩
private def idAt (n : Nat) : ReplacementRuleId := ⟨r n,0,0⟩
private def bear : TokenSpec := {subtypes := [.classified .creature "Bear"], stats := some ⟨2,2⟩}
private def tokens (s : State Text) := (s.board.inZone .battlefield).filter (·.card.isToken)
private def ruleSource (rule : TokenReplacement) : Face Text :=
  {name := "Replacement", types := [.enchantment], abilities := [.text (.staticRules {tokenReplacements := [rule]})]}

/-- A choice can make a previously inapplicable rule applicable or remove its
only match. -/
theorem recompute_after_substitution : (do
    let angel := Subtype.classified .creature "Angel"
    let onlyAngels := ruleSource {matching := .hasSubtype angel, change := .copies 2}
    let s : State Text := {cards := [field onlyAngels,field Oracle.Builtin.cardDivineVisitation]}
    let done := createTokens book s [.one] bear 1
    let angels := tokens done
    guard (angels.length == 2 && angels.all (fun o => o.values.face.keywords.contains .vigilance &&
      o.values.face.keywords.contains .flying && o.powerToughness == some ⟨4,4⟩))
    let onlyBears := ruleSource {matching := .hasSubtype (.classified .creature "Bear"), change := .copies 2}
    let waiting := createTokens book {s with cards := [field onlyBears,field Oracle.Builtin.cardDivineVisitation]} [.one] bear 1
    let doubled ← play? book waiting (.chooseTokenReplacement .one (idAt 0))
    let changed ← play? book waiting (.chooseTokenReplacement .one (idAt 1))
    return ((tokens doubled).length,(tokens changed).length)) = some (2,1) := by decide +kernel

private def bothPlayers : State Text :=
  let doubler := ruleSource {affects := .everyone, matching := .hasSubtype (.classified .creature "Bear"), change := .copies 2}
  let different := ruleSource {affects := .everyone, matching := .any, change := .substitute [
    {subtypes := [.classified .creature "Bird"], stats := some ⟨1,1⟩, keywords := [.flying]}]}
  {cards := [field doubler,field different], active := .two, window := .priority .two}

/-- Both players choose for their portion of the event, starting with the
active player. Nothing enters until both decisions have been made. -/
theorem simultaneous_choices : (do
    let first := createTokens book bothPlayers [.one,.two] bear 1
    guard (Play.decision first book == .chooseTokenReplacement .two [idAt 0,idAt 1])
    guard ((play? book first (.chooseTokenReplacement .one (idAt 0))).isNone &&
      (play? book first (.act .two .pass)).isNone && (play? book first (.chooseTokenReplacement .two (idAt 7))).isNone)
    let second ← play? book first (.chooseTokenReplacement .two (idAt 0))
    guard (second.cards == first.cards && second.waiting.isEmpty &&
      Play.decision second book == .chooseTokenReplacement .one [idAt 0,idAt 1])
    let done ← play? book second (.chooseTokenReplacement .one (idAt 1))
    return ((tokens done).map (·.card.owner),done.window,done.tokenChoice.isNone)) =
      some ([.two,.two,.one],.priority .two,true) := by decide +kernel

private def nested : State Text :=
  let shape : Face Text := {grizzlyBears with name := "Shape", abilities := [
    .chooseEntryForm {stats := ⟨2,2⟩} {stats := ⟨1,1⟩,keywords := [.flying]}]}
  let spell : Face Text := {name := "Create copies",types := [.instant], abilities := [.text (.spell
    (AbilityBody.withTarget creatureSlot fun t => [.createTokenCopy .controller t 1,.changeLife .controller 1]))]}
  {cards := [field Oracle.Builtin.cardAnointedProcession,field Oracle.Builtin.cardAnointedProcession,field shape,
    {printed := spell,owner := .one,place := .stack .one [.object (r 2)]}]}

/-- Creation is the outer event. Four proposed copies each get an independent
as-entry form, then the rest of the original spell executes exactly once. -/
theorem before_entry_choices : (do
    let waiting ← replay book nested [.act .one .pass,.act .two .pass]
    guard (Play.decision waiting book == .chooseTokenReplacement .one [idAt 0,idAt 1] &&
      waiting.life.one == 20 && (tokens waiting).isEmpty)
    let entry ← play? book waiting (.chooseTokenReplacement .one (idAt 1))
    let almost ← replay book entry [.chooseEntryForm .one 1,.chooseEntryForm .one 0,.chooseEntryForm .one 1]
    guard ((tokens almost).isEmpty && almost.life.one == 20)
    let done ← play? book almost (.chooseEntryForm .one 0)
    return ((tokens done).map (·.values.face.keywords.contains .flying),done.life.one,
      (← done.cards[3]?).place)) = some ([true,false,true,false],21,.graveyard) := by decide +kernel

theorem creation_precedes_continuous_changes : (do
    let animation : Face Text := {name := "Animation", types := [.enchantment], abilities := [.continuous {
      selector := .hasType .artifact, change := .typeLine [.addTypes [.creature]], additional := [.setStats ⟨2,2⟩]}]}
    let enterTapped : Effect Text := {
      layer := .ability, selector := .hasType .creature, timestamp := 1,
      change := .grantAbilities [.text (.staticRules {entersTappedIf := [.always]})]}
    let s : State Text := {cards := [field Oracle.Builtin.cardDivineVisitation,field animation], effects := [enterTapped]}
    let artifact : TokenSpec := {types := [.artifact]}
    let [o] := tokens (createTokens book s [.one] artifact 1) | none
    return (o.card.printed.types, o.values.face.types.contains .creature, o.powerToughness,
      o.values.face.keywords.contains .flying, o.card.tapped)) =
        some ([.artifact],true,some ⟨2,2⟩,false,true) := by decide +kernel

private def entryTiming (together : Bool) : Option (Bool × List CounterKind × List (Option Ref)) := do
  let animation : Face Text := {name := "Animation",types := [.enchantment],abilities := [.continuous {
    selector := .hasType .artifact, change := .typeLine [.addTypes [.creature]]}]}
  let artifact : Face Text := {name := "Artifact",types := [.artifact]}
  let watcher : Face Text := {name := "Watcher",types := [.enchantment],abilities := [
    .text (.triggered (.enters (.hasType .creature)) {})]}
  let grant : Effect Text := {layer := .ability, selector := .hasType .creature, timestamp := 1, change := .grantAbilities [
    .text (.staticRules {entersTappedIf := [.always], entersWith := [⟨.plusOne,1,.controller⟩]})]}
  let s : State Text := {cards := [field watcher],effects := [grant]}
  let done := if together then createTokenGroup book s [.one] [animation,artifact]
    else createTokenFaces book (createTokenFaces book s [.one] animation 1) [.one] artifact 1
  let artifact ← done.cards[2]?
  return (artifact.tapped,artifact.counters,done.waiting.map (·.origin.subject?))

/-- CR 614.12. An incoming permanent can animate an artifact in time for
entry triggers. It must already be present to change the artifact's entry
replacements. The same instruction run in two batches distinguishes these. -/
theorem concurrent_and_prior_sources :
    entryTiming true = some (false,[],[some (r 2)]) ∧
    entryTiming false = some (true,[.plusOne],[some (r 2)]) := by decide +kernel

#guard (do
  let waiting ← replay book nested [.act .one .pass,.act .two .pass]
  let loaded ← (XMage.decodeState (Lean.toJson waiting)).toOption
  guard (waiting == loaded)
  let entry ← play? book loaded (.chooseTokenReplacement .one (idAt 0))
  return (← (XMage.decodeState (Lean.toJson entry)).toOption) == entry) == some true

end Qedh.Tests.TokenReplacements
