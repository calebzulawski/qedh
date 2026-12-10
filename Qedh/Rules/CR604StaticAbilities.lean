import Qedh.Rules.CR205TypeLine

namespace Qedh

/-- CR 604.3a. The declaration's type enforces the characteristic, the single
affected object and the absence of a condition. A layer-six grant is ordinary. -/
def Ability.characteristicDefinition? (a : Ability α) : Option CharacteristicDefinition := do
  let (d,none) ← a.definition? | none
  return d

def Ability.definitionAt (a : Ability α) (location : AbilityLocation) :
    Option (CharacteristicDefinition × Option Nat) := do
  let (d,time) ← a.definition?
  guard (time.isNone || location == .zone .battlefield)
  return (d,time)

theorem Ability.characteristicDefinition_everywhere {a : Ability α} {d : CharacteristicDefinition}
    (defined : a.characteristicDefinition? = some d) (location : AbilityLocation) :
    a.definitionAt location = some (d,none) := by
  cases h : a.definition? with
  | none => simp [characteristicDefinition?,h] at defined
  | some p =>
    obtain ⟨value,time⟩ := p
    cases time <;> simp_all [characteristicDefinition?,definitionAt,guard]

def SubtypeFamily.members (family : SubtypeFamily) := family.names.map (.classified family · : String → Subtype)

def CharacteristicDefinition.earlyEffect? : CharacteristicDefinition → Option (Layer × Modification α)
  | .keyword .changeling => some (.typeLine,.typeLine [.setSubtypes .creature SubtypeFamily.creature.members])
  | .keyword .devoid => some (.color,.setColors [])
  | .stats _ => none
  | .colors (.exactly cs) => some (.color, .setColors cs)
  | .colors (.including cs) => some (.color, .addColors cs)
  | .colors .all => some (.color, .setColors Color.all)
  | .subtypes f value =>
    let change := match value with
      | .all => TypeLineChange.setSubtypes f f.members
      | .exactly ts => .setSubtypes f ts
      | .including ts => .addSubtypes (ts.filter (·.family? == some f))
    some (.typeLine,.typeLine [change])

def Ability.definesEarlyCharacteristic (a : Ability α) : Bool :=
  match a.definition? with
  | some (.stats _,_) | none => false
  | _ => true

/-- Discover definitions on the current face at the layer where they apply.
A true CDA operates in every zone. An ordinary granted definition needs a permanent. -/
def Object.characteristicEffect? (o : Object α) (a : Ability α) (layer : Layer) : Option (Effect α) := do
  let (d,time) ← a.definitionAt (.zone o.zone.kind)
  let (l,change) ← d.earlyEffect?
  guard (l == layer)
  return {layer, change, selector := .ref o.ref, characteristicDefining := time.isNone,
          timestamp := time.getD o.card.objectTimestamp}

def Board.characteristicEffects (b : Board α) (layer : Layer) : List (Effect α) :=
  if layer == .typeLine || layer == .color then
    b.flatMap fun o => o.values.face.abilities.filterMap (o.characteristicEffect? · layer)
  else []

/-- CR 604.7. The current board supplies both the source and its ability.
A saved departure cannot supply either premise. -/
theorem Board.characteristicEffect_source {b : Board α} {l : Layer} {e : Effect α}
    (h : e ∈ b.characteristicEffects l) :
    ∃ o ∈ b, ∃ a ∈ o.values.face.abilities, o.characteristicEffect? a l = some e := by
  unfold characteristicEffects at h
  split at h
  · simpa only [List.mem_flatMap,List.mem_filterMap] using h
  · simp_all

end Qedh
