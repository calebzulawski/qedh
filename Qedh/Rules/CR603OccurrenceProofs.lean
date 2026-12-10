import Qedh.Rules.CR509Blockers

namespace Qedh

/-- CR 107.3m. An entry replacement and a trigger observing the source's
own entry both use the cost X of the spell that became that permanent.
A card arriving from any other zone supplies zero to both. -/
theorem Card.entry_cost_x (c : Card α) (p : Player) (slot : Nat) :
    let entrant := (c.enter (.battlefield p)).baseObject slot
    let x := if c.place.zone c.owner == .stack then c.announcedX else 0
    ObjectQuantity.announcedX.eval entrant = x ∧
      (GameEvent.enteredBattlefield entrant.ref).entryX entrant = x := by
  simp only [ObjectQuantity.eval, GameEvent.entryX, beq_self_eq_true, if_true]
  change (c.enter (.battlefield p)).announcedX = _ ∧ (c.enter (.battlefield p)).announcedX = _
  delta Card.enter
  cases c.place <;> try exact ⟨rfl,rfl⟩
  case copyOrigin zone _ => cases zone <;> exact ⟨rfl,rfl⟩

/-- An Aura can constrain any trigger by its enchanted player. Each
matched occurrence carries the player used by the resolving ability. -/
theorem Trigger.enchanted_player_occurrence (board : Board α) (aura : Object α)
    (condition : Trigger) (event occurrence : GameEvent) (sources : Board α)
    (step : Option TurnStep) (abilities : List (StackedAbility α)) (controller attached : Player)
    (host : aura.card.attachment.map Attachment.target = some (.player attached)) :
    occurrence ∈ (attachedPlayerEvent condition).occurrences board aura event sources step abilities controller ↔
      occurrence ∈ condition.occurrences board aura event sources step abilities controller ∧
      occurrence.player? = some attached := by
  have select (observed : List GameEvent) :
      occurrence ∈ (match aura.card.attachment.map Attachment.target with
        | some (.player p) => observed.filter fun (e : GameEvent) => e.player? == some p
        | _ => []) ↔ occurrence ∈ observed ∧ occurrence.player? = some attached := by
    rw [host]
    exact List.mem_filter.trans (and_congr_right fun _ => beq_iff_eq)
  cases event <;> exact select _

private theorem count_unmatched [DecidableEq β] (event : β) (left right : List β) :
    (left.foldl List.erase right).count event = right.count event - left.count event := by
  induction left generalizing right with
  | nil => simp
  | cons head tail ih =>
    simp only [List.foldl_cons, ih]
    by_cases same : head = event
    · subst head; simp; omega
    · simp [List.count_cons_of_ne same, List.count_erase_of_ne (Ne.symm same)]

private theorem count_alternatives [DecidableEq β] (event : β) (left right : List β) :
    (left ++ left.foldl List.erase right).count event = max (left.count event) (right.count event) := by
  rw [List.count_append, count_unmatched]
  omega

/-- CR 603.2c. If both alternatives observe the same occurrence, it triggers
once. If an event contains repeated occurrences, each retains its multiplicity. -/
theorem Trigger.either_occurrence_count (board : Board α) (observer : Object α)
    (first second : Trigger) (event occurrence : GameEvent) (sources : Board α)
    (step : Option TurnStep) (abilities : List (StackedAbility α)) (controller : Player) :
    let observed := fun (t : Trigger) => t.occurrences board observer event sources step abilities controller
    (observed (.either first second)).count occurrence =
      max ((observed first).count occurrence) ((observed second).count occurrence) := by
  cases event <;> exact count_alternatives occurrence _ _

private theorem nodup_eraseDups [DecidableEq α] (xs : List α) : xs.eraseDups.Nodup := by
  suffices ∀ seen : List α, seen.Nodup → (List.eraseDupsBy.loop (· == ·) xs seen).Nodup by
    simpa [List.eraseDups, List.eraseDupsBy] using this [] (by simp)
  induction xs with
  | nil =>
    intro seen distinct
    exact List.pairwise_reverse.mpr (distinct.imp (fun h => Ne.symm h))
  | cons x xs ih =>
    intro seen distinct
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih seen distinct
    · rename_i fresh
      apply ih (x :: seen)
      simp at fresh
      exact List.nodup_cons.mpr ⟨fun h => fresh x h rfl, distinct⟩

theorem mem_groupsBy_iff [DecidableEq κ] (items : List α) (key : α → κ) (group : List α) :
    group ∈ groupsBy items key ↔
      ∃ k ∈ items.map key, items.filter (fun x => key x == k) = group := by
  simp only [groupsBy, List.mem_map, mem_eraseDups]

/-- Each observed key contributes exactly one group containing all and only
its records, in input order. Repeated records within that group are preserved. -/
theorem groupsBy_count [DecidableEq α] [DecidableEq κ] (items : List α) (key : α → κ) (k : κ) :
    (groupsBy items key).count (items.filter (fun x => key x == k)) =
      if k ∈ items.map key then 1 else 0 := by
  have countKeys : (groupsBy items key).count (items.filter (fun x => key x == k)) =
      (items.map key).eraseDups.count k := by
    simp only [groupsBy, List.count_eq_countP, List.countP_map]
    apply List.countP_congr
    intro j present
    simp only [Function.comp_apply, beq_iff_eq]
    constructor
    · intro same
      obtain ⟨x, member, rfl⟩ := List.mem_map.mp ((mem_eraseDups j _).mp present)
      have belongs : x ∈ items.filter (fun a => key a == key x) := by simp [member]
      rw [same] at belongs
      exact eq_of_beq (List.mem_filter.mp belongs).2
    · rintro rfl
      rfl
  simp only [countKeys, (nodup_eraseDups _).count, mem_eraseDups]

private theorem count_map_injective [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β)
    (inj : Function.Injective f) (xs : List α) (x : α) : (xs.map f).count (f x) = xs.count x := by
  simp only [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro other _
  simp [Function.comp_apply, inj.eq_iff]

/-- CR 508.3a. For every board and attack pattern, each matching declaration
produces one singleton occurrence. The declared defender is part of its identity. -/
theorem AttackTrigger.per_creature_count (pattern : AttackTrigger) (board : Board α) (observer : Object α)
    (controller actor : Player) (attacks : List Attack) (a : Attack) :
    (({pattern with grouping := .perCreature} : AttackTrigger).events board observer actor attacks controller).count
      (.attackersDeclared actor [a]) =
    if !pattern.player.includes controller actor || (pattern.alone && attacks.length != 1) then 0
    else (pattern.matchingAttacks board observer controller attacks).count a := by
  unfold events
  split
  · simp
  · rw [count_map_injective (GameEvent.attackersDeclared actor) (by intro x y h; cases h; rfl)]
    exact count_map_injective (fun x : Attack => [x]) (by intro x y h; simpa using h) _ _

/-- CR 508.3b. A defender gets one occurrence for its entire matching
declaration, however many creatures attacked it or attacked other defenders. -/
theorem AttackTrigger.per_defender_count (pattern : AttackTrigger) (board : Board α) (observer : Object α)
    (controller actor : Player) (attacks : List Attack) (defender : Target) :
    let selected := pattern.matchingAttacks board observer controller attacks
    let group := selected.filter (fun a => a.defender == defender)
    (({pattern with grouping := .perDefender} : AttackTrigger).events board observer actor attacks controller).count
      (.attackersDeclared actor group) =
    if !pattern.player.includes controller actor || (pattern.alone && attacks.length != 1) then 0
    else if defender ∈ selected.map Attack.defender then 1 else 0 := by
  dsimp only
  unfold events
  split
  · simp
  · rw [count_map_injective (GameEvent.attackersDeclared actor) (by intro x y h; cases h; rfl)]
    exact groupsBy_count _ Attack.defender defender

/-- CR 509.3a. A declared blocker produces one role event however many
attackers it blocks. An undeclared blocker produces none. -/
theorem CombatState.declared_blocker_count (prior : CombatState) (attackers : List (Ref × Option Target))
    (pairs : List Block) (r : Ref) :
    (prior.declarationEvents attackers pairs).count (.blocks r) =
      if r ∈ pairs.map Block.blocker then 1 else 0 := by
  unfold declarationEvents
  rw [List.count_filter (by rfl)]
  unfold blockDeclarationEvents
  rw [List.count_append, List.count_append,
    count_map_injective BlockEvent.blocks (by intro x y h; cases h; rfl)]
  rw [List.count_eq_zero_of_not_mem (l := attackers.map _) (by
    rintro member
    obtain ⟨⟨a, d⟩, _, h⟩ := List.mem_map.mp member
    dsimp only at h
    split at h <;> cases h)]
  rw [List.count_eq_zero_of_not_mem (l := pairs.flatMap _) (by simp)]
  simp only [Nat.add_zero, (nodup_eraseDups _).count, mem_eraseDups]

end Qedh
