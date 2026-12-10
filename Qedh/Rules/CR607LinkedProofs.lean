import Qedh.Rules.CR608Instructions

namespace Qedh

/-- CR 607.2d. A second choice for this link is visible to this link alone. -/
theorem Card.namesFor_rememberName (c : Card α) (writer reader : AbilityLink) (name : String) :
    (c.rememberName (some writer) name).namesFor (some reader) =
      c.namesFor (some reader) ++ (if writer = reader then [name] else []) := by
  by_cases h : writer = reader <;> simp [Card.rememberName,Card.namesFor,h]

/-- CR 607.2e–f, 607.1c. The same ability can write a value and read it back.
Any other reader with the same key gets exactly the same branch. -/
theorem Instruction.read_after_note [DecidableEq α] (book : Rulebook α) (s : State α)
    (writer reader : StackObject α) (key : LinkKey) (v : LinkedValue) (i j : Nat)
    (hw : writer.linkKey? i = some key) (hr : reader.linkKey? j = some key)
    (env : TargetBindings slots) (body : Instruction slots) :
    let next := (Instruction.noteValue v i).apply book s writer env
    (Instruction.ifLastNoted v body j).apply book next reader env = body.apply book next reader env := by
  simp [Instruction.apply, hw, hr, State.valuesForLink_after_note]

theorem Instruction.undefined_choice_does_nothing [DecidableEq α] (book : Rulebook α) (s : State α)
    (origin : StackObject α) (i : Nat) (env : TargetBindings slots) (v : LinkedValue) (body : Instruction slots)
    (undefinedChoice : s.valuesForLink (origin.linkKey? i) = []) :
    (Instruction.ifLastNoted v body i).apply book s origin env = s := by
  simp [Instruction.apply,undefinedChoice]

/-- CR 607.3. Copying an ability keeps its link even if the copy has a different controller. -/
theorem State.putAbilityCopy_link (s : State α) (a : AbilityInstance α) (p : Player) (ts : List Target) :
    ((s.putAbilityCopy a p ts).stackAbilities.head?).map (fun e => (e.ability.source,e.ability.link)) =
      some (a.source,a.link) := by
  simp only [putAbilityCopy,State.watchAbility,State.watchDurations]
  split <;> rfl

/-- CR 607.5. The two parts of a single grant receive the same namespace.
An independent acquisition at a different time receives another one. -/
theorem Ability.acquired_links (link : AbilityLink) (a b : AbilityText) (t u : Nat) :
    ((Ability.linked (α := α) link a).asGranted (some t)).Linked
      ((Ability.linked link b).asGranted (some u)) ↔ t = u := by
  simp [Ability.Linked,Ability.asGranted,Ability.link?]

end Qedh
