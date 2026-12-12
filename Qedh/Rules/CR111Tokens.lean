import Qedh.Rules.CR603Events
import Qedh.Rules.CR616Replacements
import Qedh.Rules.CR702Ward

namespace Qedh

/-- CR 111.3–4, 111.9. The name is fixed at creation, independently of
subsequent type changes. Copied tokens instead retain the copied name. -/
def TokenSpec.face (spec : TokenSpec) : Face α :=
  { name := spec.name.getD (String.intercalate " " (spec.subtypes.map Subtype.englishName ++ ["Token"]))
    types := spec.types, subtypes := spec.subtypes, supertypes := spec.supertypes,
    colors := spec.colors, stats := spec.stats, abilities := spec.keywords.map Ability.keyword }

/-- CR 111.10. Predefined tokens carry their own copiable face. -/
def PredefinedToken.face : PredefinedToken → Face α
  | .food => {
    name := "Food Token", types := [.artifact], subtypes := [.classified .artifact "Food"]
    abilities := [.text (.activated
      {mana.generic := 2, tapSource := true, zoneCosts := [.source .sacrifice]}
      {instructions := [.changeLife .controller 3]})] }
  | .shard => {
    name := "Shard Token", types := [.enchantment], subtypes := [.classified .enchantment "Shard"]
    abilities := [.text (.activated {mana.generic := 2, zoneCosts := [.source .sacrifice]}
      {instructions := [.scry .controller (.constant 1), .drawCards .controller 1]})] }
  | .clue => {
    name := "Clue Token", types := [.artifact], subtypes := [.classified .artifact "Clue"]
    abilities := [.text (.activated {mana.generic := 2, zoneCosts := [.source .sacrifice]}
      {instructions := [.drawCards .controller 1]})] }
  | .blood => {
    name := "Blood Token", types := [.artifact], subtypes := [.classified .artifact "Blood"]
    abilities := [.text (.activated
      {mana.generic := 1, tapSource := true, zoneCosts := [.choose .discard .any, .source .sacrifice]}
      {instructions := [.drawCards .controller 1]})] }
  | .mutagen => {
    name := "Mutagen Token", types := [.artifact], subtypes := [.classified .artifact "Mutagen"]
    abilities := [.text (.activated
      {mana.generic := 1, tapSource := true, zoneCosts := [.source .sacrifice]}
      (AbilityBody.withTarget (.object (ObjectDescription.permanent.select (.hasType .creature)))
        fun creature => [.putCounters (.target creature) .plusOne 1]) .asSorcery)] }
  | .walker => ({name := some "Walker", subtypes := [.classified .creature "Zombie"], colors := [.black],
                 stats := some ⟨2,2⟩} : TokenSpec).face
  | .heartwood =>
    let face : Face α := ({types := [.artifact], subtypes := [.classified .artifact "Heartwood"], colors := [.red,.green]} : TokenSpec).face
    {face with abilities := [.tapForMana (.colored .red) [.colored .green]]}
  | .royalRole => {
    name := "Royal"
    types := [.enchantment]
    subtypes := [.classified .enchantment "Aura", .classified .enchantment "Role"]
    abilities := [.enchant (.object (.hasType .creature)),
      .bearerBonus (.hasType .creature) ⟨1, 1⟩,
      .bearerGrants (.hasType .creature) (.ward (.resources {mana.generic := 1}))] }
  | .map => {
    name := "Map"
    types := [.artifact]
    subtypes := [.classified .artifact "Map"]
    abilities := [.text (.activated
      {mana.generic := 1, tapSource := true, zoneCosts := [.source .sacrifice]}
      (AbilityBody.withTarget (.controlledObject .controller (.both (.inZone .battlefield) (.hasType .creature)))
        fun creature => [.explore (.target creature)]) .asSorcery)] }

/-- CR 111.11. The vocabulary supplies the Oracle faces for named-card
instructions. Their mana cost, abilities, and other characteristics are retained. -/
def TokenDefinition.face? (book : Rulebook α) : TokenDefinition → Option (Face α)
  | .predefined token => some token.face
  | .oracleCard name => if name.isEmpty then none else
      book.oracleCards.find? fun face => face.rulesName == name || face.name == name

private def allowedTokens [DecidableEq α] (book : Rulebook α) (s : State α)
    (base before : Board α) (attachment : EntryAttachment) : Nat → List (Card α) → List (Card α)
  | _, [] => []
  | slot, token :: candidates =>
    let prospective := s.deriveBoard (base ++ [token.baseObject slot])
    if (prospective.lookup ⟨slot, 0⟩).any (fun o => attachment != .choose || o.values.face.isAura ||
        !o.entryFormOptions.isEmpty || !(o.entryColorLinks book).isEmpty ||
        !entryForbidden book before prospective none o) then
      token :: allowedTokens book s base before attachment (slot+1) candidates
    else allowedTokens book s base before attachment slot candidates

/-- Commit every token and its as-entry choices before observing the first entry event. -/
def finishTokenEntry [DecidableEq α] (book : Rulebook α) (s : State α) (tokens : List (Card α))
    (pairs : List Block := []) (attacks : List Attack := []) : State α :=
  let combat := if pairs.isEmpty then s.toCombatState else s.addBlockingEntrants pairs
  let combat := attacks.foldl (fun c a => c.addAttackingEntrant a.attacker a.defender) combat
  let entered := {s with cards := s.cards ++ tokens, toCombatState := combat}
  let refs := (List.range tokens.length).map fun i => Ref.mk (s.cards.length+i) 0
  let next := finishEntry book s entered refs
  let next := if pairs.isEmpty then next else recordBlockingEntry book s next pairs
  let board := next.board
  recordEventBatchOn book board next ((refs.zip tokens).map fun (r, token) => .tokenCreated token.owner r)

/-- Collect an independent assignment per entrant. All mandatory choices are
made before committing any token or observing any entry trigger. -/
private def assignEntrants (optionsFor : Ref → List choice) (assign : Ref → choice → assignment)
    (commit : List assignment → State α)
    (ask : Ref → List choice → List assignment → List Ref → State α)
    (selected : List assignment) : List Ref → State α
  | [] => commit selected
  | r :: rest => match optionsFor r with
    | [] => assignEntrants optionsFor assign commit ask selected rest
    | [only] => assignEntrants optionsFor assign commit ask (selected ++ [assign r only]) rest
    | options => ask r options selected rest

def chooseTokenBlocks [DecidableEq α] (book : Rulebook α) (s : State α) (tokens : List (Card α))
    (origin : Option (StackObject α)) (board : Board α) (request : EntryBlock) :=
  assignEntrants (fun r => s.entryBlockOptions board r request) Block.mk
    (fun pairs => finishTokenEntry book s tokens pairs) fun r options selected rest =>
      match origin with
      | none => s
      | some top => {s with resolutionPrompt := some ⟨s.active.opponent,
          .entryAttacker r options (.tokens tokens selected rest), top, []⟩}

def chooseTokenAttacks [DecidableEq α] (book : Rulebook α) (s : State α) (tokens : List (Card α))
    (origin : Option (StackObject α)) (board : Board α) (request : EntryAttack) :=
  assignEntrants (fun r => s.entryAttackOptions board r request) Attack.mk
    (fun attacks => finishTokenEntry book s tokens (attacks := attacks)) fun r options selected rest =>
      match origin with
      | none => s
      | some top => {s with resolutionPrompt := some ⟨s.active,
          .entryDefender options r (.entry (.tokens tokens selected rest)), top, []⟩}

private def finishTokenChoices [DecidableEq α] (book : Rulebook α) (s : State α) (tokens : List (Card α))
    (origin : Option (StackObject α)) (plan : TokenEntryPlan) : State α :=
  let board := ({s with cards := s.cards ++ tokens}).board
  let refs := (List.range tokens.length).map fun i => Ref.mk (s.cards.length+i) 0
  match plan.combat with
  | .ordinary => finishTokenEntry book s tokens
  | .blocking request => chooseTokenBlocks book s tokens origin board request [] refs
  | .attacking request => chooseTokenAttacks book s tokens origin board request [] refs

/-- CR 613.7m. Controllers order simultaneous attachment timestamps in APNAP order, before any entrant is observed. -/
def orderTokenAttachments [DecidableEq α] (book : Rulebook α) (s : State α) (tokens : List (Card α))
    (origin : Option (StackObject α)) (plan : TokenEntryPlan) (ordered : List Nat) : List (Player × List Nat) → State α
  | [] =>
    let stamped := if ordered.isEmpty then tokens else
      let first := s.nextEffectTimestamp
      ordered.zipIdx.foldl (fun cs (i,n) => cs.modify i fun c => {c with attachmentTimestamp := first+n}) tokens
    finishTokenChoices book s stamped origin plan
  | (p,indices) :: later => match indices with
    | [] | [_] => orderTokenAttachments book s tokens origin plan (ordered ++ indices) later
    | _ => match origin with
      | none => s
      | some top => {s with resolutionPrompt := some ⟨p,.attachmentOrder tokens ordered indices later plan,top,[]⟩}

/-- Recheck the actual pre-entry characteristics after applying the proposed form and attachment. -/
def acceptToken [DecidableEq α] (book : Rulebook α) (s : State α) (accepted : List (Card α)) (candidate : Card α) : List (Card α) := Id.run do
  let slot := s.cards.length + accepted.length
  let board := s.deriveBoard (s.baseBoard ++ [candidate.baseObject slot])
  if (board.lookup ⟨slot,0⟩).any (entryForbidden book s.board board none) then return accepted
  return accepted ++ [candidate]

/-- Validate against objects already present. A token with no possible host is never allocated a slot. Choices on one token remain separate from every other token. -/
def chooseTokenAttachments [DecidableEq α] (book : Rulebook α) (s : State α) (origin : Option (StackObject α))
    (plan : TokenEntryPlan) (accepted : List (Card α)) : List (Card α) → State α
  | [] =>
    if !accepted.any (·.attachment.isSome) then finishTokenChoices book s accepted origin plan else
      let board := ({s with cards := s.cards ++ accepted}).board
      let groups := [s.active,s.active.opponent].map fun p => (p, (List.range accepted.length).filter fun i =>
        (board.lookup ⟨s.cards.length+i,0⟩).any (fun o => o.card.attachment.isSome && o.controllerOrOwner == p))
      orderTokenAttachments book s accepted origin plan [] groups
  | c :: rest => Id.run do
    let slot := s.cards.length + accepted.length
    let prospective := s.deriveBoard (s.baseBoard ++ [c.baseObject slot])
    let some o := prospective.lookup ⟨slot,0⟩ | return chooseTokenAttachments book s origin plan accepted rest
    match o.entryAttachment s.board plan.attachment s.playerProtections with
    | .ready link => return chooseTokenAttachments book s origin plan (acceptToken book s accepted {c with attachment := link}) rest
    | .impossible => return chooseTokenAttachments book s origin plan accepted rest
    | .select options =>
      let some top := origin | return s
      return {s with resolutionPrompt := some ⟨o.controllerOrOwner,.attachmentChoice options (.tokens accepted c rest plan),top,[]⟩}

def tokenNameQuestion (book : Rulebook α) (proposed : List (Card α)) (current : TokenNameRequest)
    (remaining : List TokenNameRequest) (plan : TokenEntryPlan := {}) : ResolutionQuestion α :=
  .cardName current.criterion (book.cardNameChoices current.criterion) (.tokens proposed current.index remaining plan current.link)

/-- Stage simultaneous tokens and gather every form and name choice before any
entry event is observable. No option requires selecting a default for another player. -/
def stageTokenEntry [DecidableEq α] (book : Rulebook α) (s : State α) (tokens : List (Card α))
    (origin : Option (StackObject α)) (plan : TokenEntryPlan := {}) : State α := Id.run do
  let base := s.baseBoard
  let entrants := tokens.zipIdx.filterMap fun (card,i) => do
    let slot := s.cards.length + i
    let o ← (s.deriveBoard (base ++ [card.baseObject slot])).lookup ⟨slot,0⟩
    return (i,o)
  for (i,o) in entrants do
    if let some options := o.entryFormOptions[o.card.entryForms.length]? then
      let some top := origin | return s
      let question := ResolutionQuestion.entryForm options (.tokens tokens i plan)
      return {s with resolutionPrompt := some ⟨o.controllerOrOwner,question,top,[]⟩}
  for p in duelSeating.apnap s.active do
    for (i,o) in entrants do
      if o.controllerOrOwner == p && o.card.startingLore.isNone then
        if let some offer := o.readAheadOffer book then
          let some top := origin | return s
          return {s with resolutionPrompt := some ⟨p,.entryNumber offer (.tokens tokens i plan),top,[]⟩}
  for p in duelSeating.apnap s.active do
    for (i,o) in entrants do
      if o.controllerOrOwner == p then
        if let some link := (o.entryColorLinks book)[o.card.chosenColors.length]? then
          let some top := origin | return s
          return {s with resolutionPrompt := some ⟨p,.color ColorChoice.colors (.tokens tokens i link plan),top,[]⟩}
  let choices := entrants.flatMap fun (i,o) =>
    (o.entryNameRules book).map fun (link,c) => TokenNameRequest.mk i o.controllerOrOwner c link
  let first :: rest := choices | return chooseTokenAttachments book s origin plan [] tokens
  let some top := origin | return s
  return {s with resolutionPrompt := some ⟨first.chooser,tokenNameQuestion book tokens first rest plan,top,[]⟩}

def TokenReplacement.rewrite (rule : TokenReplacement) (faces : List (Face α)) : List (Face α) :=
  faces.flatMap fun f =>
    if !rule.matching.accepts f then [f] else match rule.change with
    | .copies n => List.replicate n f
    | .substitute specs => specs.map TokenSpec.face

def TokenCreationGroup.options (g : TokenCreationGroup α) : List TokenOccurrence :=
  replacementOptions g.remaining (fun e => g.faces.any e.rule.matching.accepts) (fun _ => .ordinary)

def TokenCreationGroup.applyRule (g : TokenCreationGroup α) (selected : TokenOccurrence) : TokenCreationGroup α :=
  let substituted := match selected.rule.change with
    | .substitute _ => g.faces.any selected.rule.matching.accepts
    | .copies _ => false
  {g with
    faces := selected.rule.rewrite g.faces
    remaining := g.remaining.erase selected
    copiedRoom := if substituted then none else g.copiedRoom
    copiedInset := if substituted then none else g.copiedInset}

theorem TokenCreationGroup.used_unavailable (g : TokenCreationGroup α) (selected : TokenOccurrence)
    (distinct : g.remaining.Nodup) : selected ∉ (g.applyRule selected).options := by
  intro member
  exact distinct.not_mem_erase ((replacementOptions_iff ..).mp member).1

/-- Every replacement consumes exactly one occurrence. Recompute applicability
on its output, including tokens newly introduced by a substitution. -/
private def TokenCreationGroup.forceWithin : (fuel : Nat) → (g : TokenCreationGroup α) →
    g.remaining.length ≤ fuel → TokenCreationGroup α
  | 0, g, _ => g
  | fuel+1, g, bound =>
    match h : g.options with
    | [only] => forceWithin fuel (g.applyRule only) (by
      have mem : only ∈ g.options := by simp [h]
      have inside := (replacementOptions_iff ..).mp mem
      change (g.remaining.erase only).length ≤ fuel
      have := List.length_erase_of_mem inside.1
      have := List.length_pos_of_mem inside.1
      omega)
    | _ => g

def TokenCreationGroup.forced (g : TokenCreationGroup α) : TokenCreationGroup α :=
  forceWithin g.remaining.length g (Nat.le_refl _)

def State.tokenReplacements [DecidableEq α] (s : State α) (book : Rulebook α) (p : Player) : List TokenOccurrence :=
  s.board.flatMap fun o => o.values.face.abilities.zipIdx.flatMap fun (a,i) => Id.run do
    let some (.staticRules rules) := o.activeText? book a | return []
    return rules.tokenReplacements.zipIdx.filterMap fun (r,j) =>
      if r.affects.includes o.controllerOrOwner p then some ⟨⟨o.ref,i,j⟩,r⟩ else none

/-- CR 616.1, 616.1g. Collect every creator's decisions before starting the
contained entry events. Even a source-free position can suspend for a choice. -/
def prepareTokenCreation [DecidableEq α] (book : Rulebook α) (s : State α)
    (origin : Option (StackObject α)) (plan : TokenEntryPlan) (ready : List (Card α)) :
    List (TokenCreationGroup α) → State α
  | [] =>
    let tokens := allowedTokens book s s.baseBoard s.board plan.attachment s.cards.length ready
    stageTokenEntry book s tokens origin plan
  | g :: later => Id.run do
    let group := g.forced
    if !group.options.isEmpty then
      let prompt := origin.map fun top => ResolutionPrompt.mk group.creator .tokenCreation top []
      return {s with
        resolutionPrompt := prompt, window := .resolving,
        tokenChoice := some ⟨group,later,ready,plan,s.window⟩}
    let cs := group.faces.filterMap fun face =>
      if face.types.any [CardType.instant,.sorcery].contains then none else
        let token : Card α := {
          printed := face, owner := group.creator, place := .battlefield group.creator,
          kind := .token, tapped := plan.tapped, arrivalLinks := plan.arrivalLink.toList, objectTimestamp := s.nextEffectTimestamp,
          inset := group.copiedInset }
        some (group.copiedRoom.elim token (·.install token))
    return prepareTokenCreation book s origin plan (ready ++ cs) later

private def createEligibleTokens [DecidableEq α] (book : Rulebook α) (s : State α) (players : List Player)
    (faces : List (Face α)) (origin : Option (StackObject α) := none)
    (plan : TokenEntryPlan := {}) (room : Option (RoomFaces α) := none) (inset : Option (InsetFace α) := none) : State α :=
  let creators := [s.active,s.active.opponent].filter players.contains
  let groups := creators.map fun p => TokenCreationGroup.mk p faces (s.tokenReplacements book p) room inset
  prepareTokenCreation book s origin plan [] groups

def createTokenGroup [DecidableEq α] (book : Rulebook α) (s : State α) (players : List Player)
    (faces : List (Face α)) (origin : Option (StackObject α) := none) : State α :=
  let eligible := faces.filter fun f => !f.types.any [CardType.instant, .sorcery].contains
  createEligibleTokens book s players eligible origin

def createTokenFaces [DecidableEq α] (book : Rulebook α) (s : State α) (players : List Player)
    (face : Face α) (count : Nat) (origin : Option (StackObject α) := none) (attachment : Option EntryAttachment := none) (arrivalLink : Option LinkKey := none) (combat : TokenCombatEntry := .ordinary) (tapped := false)
    (room : Option (RoomFaces α) := none) (inset : Option (InsetFace α) := none) : State α :=
  if face.types.any [CardType.instant, .sorcery].contains then s
  else createEligibleTokens book s players (List.replicate count face) origin
    {attachment := attachment.getD .choose, arrivalLink, combat, tapped} room inset

def createBlockingTokens [DecidableEq α] (book : Rulebook α) (s : State α) (players : List Player)
    (spec : TokenSpec) (count : Nat) (origin : StackObject α) (request : EntryBlock) : State α :=
  createTokenFaces book s players spec.face count (some origin) (combat := .blocking request)

def createTokens [DecidableEq α] (book : Rulebook α) (s : State α) (players : List Player)
    (spec : TokenSpec) (count : Nat) (origin : Option (StackObject α) := none) (arrivalLink : Option LinkKey := none) : State α :=
  createTokenFaces book s players spec.face count origin (arrivalLink := arrivalLink)

end Qedh
