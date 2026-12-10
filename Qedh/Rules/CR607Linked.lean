import Qedh.Rules.CR405Stack

namespace Qedh

/-- CR 607.1. Membership in a declared group can be inspected without
interpreting the rule text. The caller supplies the object bearing the abilities. -/
def Ability.Linked (a b : Ability α) : Prop := a.link?.isSome ∧ a.link? = b.link?

instance (a b : Ability α) : Decidable (a.Linked b) := inferInstanceAs (Decidable (_ ∧ _))

theorem Ability.linked_declarations (link : AbilityLink) (first second : AbilityText) :
    (Ability.linked (α := α) link first).Linked (.linked link second) := ⟨rfl,rfl⟩

/-- CR 607.1, 607.4–5. Stack copies share their creator's link. Independent
activations of the same ability use the same channel. A new permanent or
a separately acquired pair uses a different key. -/
def StackObject.linkKey? (origin : StackObject α) (channel : Nat) : Option LinkKey :=
  match origin with
  | .ability entry => entry.ability.link.map fun link => ⟨entry.ability.source,link,channel⟩
  | .spell _ => none

/-- Each pair has an independent history. Newest first supports rules referring
to either the last choice or all the information noted for the pair. -/
def State.noteForLink (s : State α) (key : Option LinkKey) (value : LinkedValue) : State α :=
  match key with
  | none => s
  | some k => {s with linkedInformation := (k,value) :: s.linkedInformation}

def State.valuesForLink (s : State α) (key : Option LinkKey) : List LinkedValue :=
  match key with
  | none => []
  | some k => s.linkedInformation.filterMap fun (writer,value) => if writer == k then some value else none

theorem State.valuesForLink_after_note (s : State α) (writer reader : LinkKey) (v : LinkedValue) :
    (s.noteForLink (some writer) v).valuesForLink (some reader) =
      (if writer = reader then [v] else []) ++ s.valuesForLink (some reader) := by
  by_cases h : writer = reader <;> simp [noteForLink,valuesForLink,h]

/-- A player chooses one of two words. Other abilities inspect the stored word
without inspecting the branch of the program that produced it. -/
def Instruction.chooseWord (who : SinglePlayer slots) (first second : String) (channel : Nat := 0) :
    Instruction slots :=
  .chooseBetween who (.noteValue (.word first) channel) (.noteValue (.word second) channel)

def Card.linkArrival (c : Card α) (key : LinkKey) (zone : ZoneKind) : Card α :=
  if (c.place.zone c.owner).kind == zone && (zone != .exile || c.kind == .card) &&
      !c.arrivalLinks.contains key then {c with arrivalLinks := key :: c.arrivalLinks} else c

theorem Card.linkArrival_mem (c : Card α) (key : LinkKey) (zone : ZoneKind) (reader : LinkKey) :
    reader ∈ (c.linkArrival key zone).arrivalLinks ↔
      reader ∈ c.arrivalLinks ∨ (reader = key ∧ (c.place.zone c.owner).kind = zone ∧
        (zone ≠ .exile ∨ c.kind = .card)) := by
  simp only [linkArrival]
  split <;> rename_i h
  · simp_all [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.mem_cons, or_comm]
  · simp_all [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]

/-- CR 607.2a. Only a move's actual result can receive the link, and only in
the specified zone. The source need no longer be present when the move resolves. -/
def State.rememberArrival (s : State α) (key : Option LinkKey) (result : Option Ref) (zone : ZoneKind) : State α := Id.run do
  let some key := key | return s
  let some r := result | return s
  return s.edit r (·.linkArrival key zone)

/-- CR 406.6, 607.2a, 607.3. Read every currently matching incarnation. -/
def Board.linkedObjects (b : Board α) (key : Option LinkKey) (zone : ZoneKind) : List Ref :=
  match key with
  | none => []
  | some k => (b.filter fun o => o.zone.kind == zone && o.card.arrivalLinks.contains k).map Object.ref

theorem Board.mem_linkedObjects {b : Board α} {k : LinkKey} {z : ZoneKind} {r : Ref} :
    r ∈ b.linkedObjects (some k) z ↔
      ∃ o ∈ b, o.ref = r ∧ o.zone.kind = z ∧ k ∈ o.card.arrivalLinks := by
  simp only [linkedObjects,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro ⟨o,⟨hb,hz,hk⟩,hr⟩
    exact ⟨o,hb,hr,hz,hk⟩
  · rintro ⟨o,hb,hr,hz,hk⟩
    exact ⟨o,⟨hb,hz,hk⟩,hr⟩

theorem Card.new_incarnation_clears_arrival_links (c : Card α) (destination : Place) :
    (c.enter destination).arrivalLinks = [] := rfl

theorem LinkKey.same_pair_iff (s t : Ref) (a b : AbilityLink) (i j : Nat) :
    LinkKey.mk s a i = ⟨t,b,j⟩ ↔ s = t ∧ a = b ∧ i = j := by simp

/-- A typed result binder connects the two instructions. An exile replacement
that sends the object elsewhere supplies no exiled card to the other ability. -/
def Instruction.exileForLink (object : ObjectOperand slots) (channel : Nat := 0) : Instruction slots :=
  .withResult (.exile object) (.rememberArrival .boundObject .exile channel)

end Qedh
