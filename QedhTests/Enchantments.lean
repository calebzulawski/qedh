import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Enchantments
open Cards

private def r (slot : Nat) (generation := 0) := Ref.mk slot generation
private def card (f : Face Text) (place : Place) (owner := Player.one) : Card Text := {printed := f,place,owner}
private def resolve (s : State Text) (rules := book) := replay rules s [.act .one .pass,.act .two .pass]
private def atHost (s : State Text) (slot : Nat) := (s.cards[slot]?).bind fun c => c.attachment.map Attachment.target
private def castAura (s : State Text) (ref : Ref) (target : Target) := do
  let move ← Play.prepareCast? book s .one ref [target]
  play? book s move
private def field (f : Face Text) := card f (.battlefield .one)
private def white := Mana.colored .white
private def twoBears (f := grizzlyBears) : State Text :=
  {cards := [card holyStrength .hand,field f,card grizzlyBears (.battlefield .two) .two],mana := ⟨[white],[]⟩}

set_option maxHeartbeats 800000 in
/-- A cast requires a legal target. Resolution rechecks it, then observes the enchanted creature on entry. -/
theorem cast_and_resolve : (do
    let s := twoBears
    guard (!isLegal book s .one (.cast (r 0) []) && !isLegal book s .one (.cast (r 0) [.player .one]) &&
      !isLegal book {s with step := .beginCombat} .one (.cast (r 0) [.object (r 1)]))
    let stack ← castAura s (r 0) (.object (r 2))
    guard (atHost stack 0 == none && stack.stack.map StackObject.targets == [[.object (r 2)]])
    let done ← resolve stack
    let aura ← done.board.lookup (r 0 2)
    let host ← done.board.lookup (r 2)
    guard (aura.values.controller == some .one && host.values.controller == some .two && host.powerToughness == some ⟨3,4⟩)
    let bounce := done.moveToTop (r 2) .hand
    guard (pending bounce book == [.die aura.ref .illegalAura])
    let dead ← play? book bounce (.stateBased [])
    let fizzled ← resolve (stack.moveToTop (r 2) .hand)
    return ((dead.cards[0]?).map Card.place,(fizzled.cards[0]?).map Card.place,atHost done 0)) =
    some (some .graveyard,some .graveyard,some (.object (r 2))) := by decide +kernel

private def effectSource (body : AbilityBody) := field {forest with abilities := [.text (.activated {} body)]}
private def restore (host : Option (AttachmentRecipient []) := none) : AbilityBody :=
  {instructions := [.putOnBattlefield (.specific (r 0)) .controller host,.damagePlayer .controller 1]}
private def reanimate (s : State Text) (source : Ref) (rules := book) := do
  let stack ← play? rules s (.act .one (.activate source 0 []))
  resolve stack rules

theorem direct_entry_and_choices : (do
    let hidden := {grizzlyBears with abilities := [.keyword .shroud]}
    guard (!isLegal book (twoBears hidden) .one (.cast (r 0) [.object (r 1)]))
    let s : State Text := {cards := [card holyStrength .graveyard,field hidden,field grizzlyBears,effectSource (restore none)]}
    let waiting ← reanimate s (r 3)
    guard (Play.decision waiting book == .chooseAttachment .one [.object (r 1),.object (r 2)] &&
      (waiting.cards[0]?).any (·.place == .graveyard) && waiting.life.one == 20 && waiting.stack.length == 1)
    guard ((play? book waiting (.chooseAttachment .two (.object (r 1)))).isNone &&
      (play? book waiting (.chooseAttachment .one (.player .one))).isNone)
    let done ← play? book waiting (.chooseAttachment .one (.object (r 1)))
    return (atHost done 0,done.life.one,done.stack.length)) = some (some (.object (r 1)),19,0) := by decide +kernel

theorem failed_designation : (do
    let host : AttachmentRecipient [] := .object (.specific (r 9))
    let attempt := fun f => reanimate {cards := [card f .graveyard,field grizzlyBears,effectSource (restore (some host))]} (r 2)
    let aura ← attempt holyStrength
    let gear ← attempt ghostfireBlade
    let other ← attempt grizzlyBears
    let noHost ← reanimate {cards := [card holyStrength .graveyard,effectSource (restore none)]} (r 1)
    let hit := fun (s : State Text) => ((s.cards[0]?).map Card.place, atHost s 0, s.life.one)
    return [aura,gear,other,noHost].map hit) = some [(some .graveyard,none,19),(some (.battlefield .one),none,19),
      (some (.battlefield .one),none,19),(some .graveyard,none,19)] := by decide +kernel

theorem players_and_nonpermanents : (do
    let curse := {holyStrength with abilities := [.enchant (.player .opponents),.text (.activated {} {instructions := [.damagePlayer .enchantedPlayer 2]})]}
    let s : State Text := {cards := [card curse .hand, field grizzlyBears],mana := ⟨[white],[]⟩}
    guard (!isLegal book s .one (.cast (r 0) [.player .one]) && !isLegal book s .one (.cast (r 0) [.object (r 1)]))
    let cursed ← resolve (← castAura s (r 0) (.player .two))
    let stack ← play? book cursed (.act .one (.activate (r 0 2) 1 []))
    let done ← resolve stack
    guard (atHost done 0 == some (.player .two) && done.life.two == 18 && (pending done book).isEmpty)
    let grave := {holyStrength with abilities := [.enchant (.object (.inZone (.graveyard .two))),.enchant (.object (.hasType .instant))]}
    let s : State Text := {cards := [card grave .hand,card giantGrowth .graveyard .two,card grizzlyBears .graveyard .two],mana := ⟨[white],[]⟩}
    guard (!isLegal book s .one (.cast (r 0) [.object (r 2)]))
    let done ← resolve (← castAura s (r 0) (.object (r 1)))
    return (atHost done 0,pending (done.moveToTop (r 1) .hand) book)) = some (some (.object (r 1)),[.die (r 0 2) .illegalAura]) := by decide +kernel

theorem token_roles : (do
    let role := {holyStrength with name := "Role witness",subtypes := holyStrength.subtypes ++ [.classified .enchantment "Role"]}
    let b := {book with oracleCards := role :: book.oracleCards}
    let body : AbilityBody := {instructions := [.createAttachedTokens .controller (.oracleCard role.name) 2 (.object (.specific (r 1)))]}
    let s : State Text := {cards := [effectSource body,field grizzlyBears]}
    let result ← replay b s [.act .one (.activate (r 0) 0 []),.act .one .pass,.act .two .pass]
    guard (Play.decision result b == .orderEntryAttachments .one [0,1] && result.cards.length == 2)
    guard ((play? b result (.orderEntryAttachments .one [0,0])).isNone)
    let a ← play? b result (.orderEntryAttachments .one [1,0])
    let b' ← play? b result (.orderEntryAttachments .one [0,1])
    guard (pending a b == [.die (r 3) .olderRole] && pending b' b == [.die (r 2) .olderRole])
    let shared := a.edit (r 3) fun c => {c with place := .battlefield .two}
    return (atHost a 2,atHost a 3,pending shared b)) = some (some (.object (r 1)),some (.object (r 1)),[]) := by decide +kernel

theorem no_aura_token : (do
    let create := fun what => effectSource {instructions := [.createAttachedTokens .controller (.oracleCard what) 1 (.object (.specific (r 17)))]}
    let rules := {book with oracleCards := [holyStrength, ghostfireBlade]}
    let attempt := fun name => reanimate {cards := [create name]} (r 0) rules
    let noAura ← attempt holyStrength.name
    let gear ← attempt ghostfireBlade.name
    return (noAura.cards.length,gear.cards.length,atHost gear 1)) = some (1,2,none) := by decide +kernel

/-- An attached permanent's controller selects a single host, even when an opponent controls the resolving instruction. -/
theorem choose_single_host : (do
    let gear := {ghostfireBlade with abilities := []}
    let hosts := [AttachmentRecipient.object (.specific (r 1)),.object (.specific (r 2)),.object (.specific (r 9))]
    let body : AbilityBody := {instructions := [.attachOneOf (.specific (r 0)) hosts]}
    let s : State Text := {cards := [card gear (.battlefield .two) .two,field grizzlyBears,field alphaMyr,effectSource body]}
    let waiting ← reanimate s (r 3)
    guard (Play.decision waiting book == .chooseAttachment .two [.object (r 1),.object (r 2)])
    let done ← play? book waiting (.chooseAttachment .two (.object (r 1)))
    return (atHost done 0,done.stack.length)) = some (some (.object (r 1)),0) := by decide +kernel

/-- The Aura goes to its owner's graveyard in a second SBA round when it becomes a creature. -/
theorem aura_creature_and_self : (do
    let attached ← resolve (← castAura twoBears (r 0) (.object (r 1)))
    let ref := r 0 2
    let animate : Effect Text := {layer := .typeLine,selector := .ref ref,timestamp := 1,change := .typeLine [.addTypes [.creature]]}
    let stats : Effect Text := {layer := .ptSet,selector := .ref ref,timestamp := 2,change := .setStats ⟨3,3⟩}
    let creature := {attached with effects := [animate,stats]}
    guard (pending creature book == [.unattach ref])
    let loose ← play? book creature (.stateBased [])
    guard (pending loose book == [.die ref .illegalAura])
    let dead ← play? book loose (.stateBased [])
    let self := attached.edit ref fun c => {c with attachment := some ⟨.object ref,false⟩}
    return ((dead.cards[0]?).map Card.place,pending self book)) = some (some .graveyard,[.die (r 0 2) .illegalAura]) := by decide +kernel

/-- Declared static restrictions can apply to objects or players. An unsuccessful move preserves the old attachment and timestamp. -/
theorem restrictions_and_identity : (do
    let ward := {forest with abilities := [.forbidsAttachment (.hasType .enchantment) (.player .opponents)]}
    let denied := {grizzlyBears with abilities := [.rejectsAttachment (.hasType .enchantment)]}
    let curse := {holyStrength with abilities := [.enchant (.player .everyone)]}
    let s : State Text := {cards := [card holyStrength .graveyard,field grizzlyBears,field denied,field ward,card curse .graveyard]}
    let attached ← enterBattlefield? book s (r 0) .one (attachment := .specified (some (.object (r 1))))
    let both ← enterBattlefield? book attached (r 4) .one (attachment := .specified (some (.player .one)))
    return both.attachPermanent book (r 0 1) (.object (r 2)) == both && both.attachPermanent book (r 4 1) (.player .two) == both &&
      atHost both 0 == some (.object (r 1)) && atHost both 4 == some (.player .one)) = some true := by decide +kernel

theorem aura_spell_copy : (do
    let stack ← castAura twoBears (r 0) (.object (r 2))
    let copy ← copyStackObject? book stack (.spell (r 0 1)) .two
    let both ← resolve (← resolve copy)
    return (both.cards.map Card.kind,atHost both 0,atHost both 3,(both.board.lookup (r 2)).bind Object.powerToughness)) =
      some ([.card,.card,.card,.token],some (.object (r 2)),some (.object (r 2)),some ⟨4,6⟩) := by decide +kernel

/-- Two occurrences of enchant each impose their condition on one and the same recipient. -/
theorem enchant_intersection (a b : EnchantQuality) (p : Player) (source : Option Ref) (board : Board α) (t : AttachmentTarget) :
    EnchantQuality.allows [a,b] p source board t =
      (EnchantQuality.allows [a] p source board t && EnchantQuality.allows [b] p source board t) := by
  cases t with
  | player => simp [EnchantQuality.allows]
  | object r => cases h : board.lookup r <;> simp [EnchantQuality.allows,h]

theorem forbidden_attach_noop [DecidableEq α] (s : State α) (book : Rulebook α) (source : Ref) (o : Object α)
    (t : AttachmentTarget) (asCreature : Bool) (found : s.board.lookup source = some o)
    (cannot : o.canAttach s.board t asCreature s.playerProtections = false) : s.attachPermanent book source t asCreature = s := by
  simp [State.attachPermanent,found,cannot]

/-- A departing source keeps its link for an instruction that reads the enchanted player on resolution. -/
theorem remembered_recipient : (do
    let curse := {holyStrength with abilities := [.enchant (.player .everyone),.text (.activated {zoneCosts := [.source .sacrifice]}
      {instructions := [.damagePlayer .enchantedPlayer 2]})]}
    let s : State Text := {cards := [card curse .graveyard]}
    let onPlayer ← enterBattlefield? book s (r 0) .one (attachment := .specified (some (.player .two)))
    let stack ← play? book onPlayer (.act .one (.activate (r 0 1) 1 []))
    let entry ← stack.stackAbilities.head?
    let departed ← entry.ability.lastKnownSource
    guard (departed.card.attachment.map Attachment.target == some (.player .two) && (atHost stack 0).isNone)
    let done ← resolve stack
    return (done.life.one,done.life.two)) = some (20,18) := by decide +kernel

theorem prohibited_entry_form : (do
    let noFlyers := field {forest with abilities := [.text (.staticRules {prohibitions := [.enter {entrant := .hasKeyword .flying}]})]}
    let shape := {grizzlyBears with name := "Form witness", abilities := [.chooseEntryForm {stats := ⟨2,2⟩} {stats := ⟨1,1⟩,keywords := [.flying]}]}
    let s : State Text := {cards := [card shape (.stack .one),noFlyers]}
    let waiting ← resolve s
    let forbidden ← play? book waiting (.chooseEntryForm .one 1)
    let allowed ← play? book waiting (.chooseEntryForm .one 0)
    let b := {book with oracleCards := shape :: book.oracleCards}
    let create := effectSource {instructions := [.createNamedTokens .controller (.oracleCard shape.name) 1]}
    let tokens : State Text := {cards := [create,noFlyers]}
    let waiting ← replay b tokens [.act .one (.activate (r 0) 0 []),.act .one .pass,.act .two .pass]
    let rejected ← play? b waiting (.chooseEntryForm .one 1)
    let created ← play? b waiting (.chooseEntryForm .one 0)
    return ((forbidden.cards[0]?).map Card.place,(allowed.cards[0]?).map Card.place,rejected.cards.length,created.cards.length)) =
      some (some .graveyard,some (.battlefield .one),2,3) := by decide +kernel

#guard (do
  let s : State Text := {cards := [card holyStrength .graveyard,field grizzlyBears,field grizzlyBears,effectSource (restore none)]}
  let prompt ← reanimate s (r 3)
  let saved ← (Lean.fromJson? (α := State Text) (Lean.toJson prompt)).toOption
  return saved == prompt) == some true

-- Pending token choices from before attachment requests were added have an implicit choice of host.
#guard (do
  let old := Lean.Json.mkObj [("tokens", Lean.Json.mkObj [("proposed",.arr #[]),("index",2)])]
  let form ← (Lean.fromJson? (α := EntryFormUse Text) old).toOption
  let args ← (old.getObjVal? "tokens").toOption
  let name ← (Lean.fromJson? (α := CardNameUse Text) (old.setObjVal! "tokens" (args.setObjVal! "remaining" (.arr #[])))).toOption
  return form == .tokens [] 2 && name == .tokens [] 2 []) == some true

end Qedh.Tests.Enchantments
