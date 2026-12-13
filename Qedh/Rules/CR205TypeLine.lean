import Qedh.Model
import Qedh.Rules.CR308Kindred

namespace Qedh

def CardType.all : List CardType :=
  [.artifact,.battle,.conspiracy,.creature,.dungeon,.enchantment,.instant,.kindred,.land,
   .phenomenon,.plane,.planeswalker,.scheme,.sorcery,.vanguard]

def CardType.englishName : CardType → String
  | .artifact => "Artifact" | .battle => "Battle" | .conspiracy => "Conspiracy"
  | .creature => "Creature" | .dungeon => "Dungeon" | .enchantment => "Enchantment"
  | .instant => "Instant" | .kindred => "Kindred" | .land => "Land" | .phenomenon => "Phenomenon"
  | .plane => "Plane" | .planeswalker => "Planeswalker" | .scheme => "Scheme"
  | .sorcery => "Sorcery" | .vanguard => "Vanguard"

def Supertype.all : List Supertype := [.basic,.legendary,.ongoing,.snow,.world]

def Supertype.englishName : Supertype → String
  | .basic => "Basic" | .legendary => "Legendary" | .ongoing => "Ongoing" | .snow => "Snow" | .world => "World"

def Face.typeLine (f : Face α) : TypeLine := ⟨f.supertypes,f.types,f.subtypes⟩

def Face.withTypeLine (f : Face α) (line : TypeLine) : Face α :=
  {f with types := line.types, supertypes := line.supertypes, subtypes := line.subtypes}

def TypeLine.families (line : TypeLine) : List SubtypeFamily :=
  (line.types.filterMap CardType.subtypeFamily?).eraseDups

/-- CR 205.3c–e. A chosen spelling denotes exactly one member of an eligible
family. Two different families may use the same English word. -/
def TypeLine.subtype? (line : TypeLine) (text : String) : Option Subtype :=
  match line.families.filterMap (·.choose? text) with
  | [t] => some t | _ => none

private def TypeLine.readSubtypeWords (line : TypeLine) : List String → Option (List Subtype)
  | [] => some []
  | [w] => do return [← line.subtype? w]
  | a :: b :: rest => do
    if let some pair := line.subtype? (a ++ " " ++ b) then
      return pair :: (← line.readSubtypeWords rest)
    return (← line.subtype? a) :: (← line.readSubtypeWords (b :: rest))

private def fields (s : String) (separator : Char) : List String :=
  let prepend := fun (c : Char) (parts : List (List Char)) =>
    if c == separator then [] :: parts else match parts with
    | [] => [[c]]
    | head :: rest => (c :: head) :: rest
  (s.toList.foldr prepend [[]]).map String.mk

private def words (s : String) := (fields s ' ').filter (!·.isEmpty)

private def TypeLine.readEnglish? (readType : String → Option CardType) (text : String) : Option TypeLine := do
  let front :: back := fields text '—' | none
  let ws := words front
  let super? := fun word => Supertype.all.find? (·.englishName == word)
  let supers := ws.takeWhile (fun w => (super? w).isSome)
  let types ← (ws.drop supers.length).mapM readType
  guard (!types.isEmpty)
  let line : TypeLine := {supertypes := supers.filterMap super?, types}
  guard line.hasKindredCompanion
  match back with
  | [] => return line
  | [s] =>
    let ws := words s
    guard (!ws.isEmpty)
    let subs ← if types.contains .plane then do
      pure [← SubtypeFamily.plane.choose? (String.intercalate " " ws)]
    else line.readSubtypeWords ws
    return {line with subtypes := subs}
  | _ => none

private def CardType.fromEnglish? (word : String) := CardType.all.find? (·.englishName == word)

/-- Parse an English Oracle type line. Creature phrases use recognized
boundaries. The entire right half of a plane's line is one planar subtype. -/
def TypeLine.parse? := TypeLine.readEnglish? CardType.fromEnglish?

/-- CR 308.3. Accept the former printed type word “Tribal” in a type
position. The caller retains the original printed inscription separately. -/
def TypeLine.parsePrinted? := TypeLine.readEnglish? fun word =>
  if word == "Tribal" then some .kindred else CardType.fromEnglish? word

def TypeLine.hasFamily (l : TypeLine) (f : SubtypeFamily) := l.types.any (·.subtypeFamily? == some f)

/-- The CR 205.3 vocabulary lists each family member once in source order. -/
def SubtypeFamily.members (family : SubtypeFamily) := family.names.map (.classified family · : String → Subtype)

private def TypeLine.gainable (l : TypeLine) (t : Subtype) : Bool :=
  t.family?.any fun f => l.hasFamily f && f.names.contains t.englishName

private def TypeLine.replaceTypes (l : TypeLine) (ts : List CardType) : TypeLine :=
  let next := {l with types := ts.eraseDups}
  {next with subtypes := l.subtypes.filter (fun t => t.family?.any next.hasFamily)}

private def TypeLine.replaceSubtypes (l : TypeLine) (f : SubtypeFamily) (ts : List Subtype) : TypeLine :=
  {l with subtypes := (l.subtypes.filter (·.family? != some f)) ++ ts}

/-- One layer-four operation. Losing a card type drops only those subtypes
whose family no longer has a corresponding card type. -/
def TypeLineChange.apply (change : TypeLineChange) (l : TypeLine) : TypeLine :=
  match change with
  | .setTypes ts => l.replaceTypes (ts ++ l.types.filter fun t => t == .instant || t == .sorcery)
  | .removeTypes ts => l.replaceTypes (l.types.filter (!ts.contains ·))
  | .addTypes ts => {l with types := (l.types ++ ts).eraseDups}
  | .setSubtypes f ts =>
    if !l.hasFamily f then l else
      l.replaceSubtypes f (ts.filter fun t => t.family? == some f && l.gainable t).eraseDups
  | .setAllSubtypes f =>
    if l.hasFamily f then l.replaceSubtypes f f.members else l
  | .addSubtypes ts => {l with subtypes := (l.subtypes ++ ts.filter l.gainable).eraseDups}
  | .removeSubtypes ts => {l with subtypes := l.subtypes.filter (!ts.contains ·)}
  | .addSupertypes ts => {l with supertypes := (l.supertypes ++ ts).eraseDups}
  | .removeSupertypes ts => {l with supertypes := l.supertypes.filter (!ts.contains ·)}

/-- Subtype grants read the card-type families available at this point in
layer four. Retain those operands for CR 613.8a, including an empty grant. -/
def TypeLine.subtypeOperands : TypeLine → List TypeLineChange → List (List Subtype)
  | _, [] => []
  | line, change :: rest =>
    let later := subtypeOperands (change.apply line) rest
    match change with
    | .addSubtypes ts => ts.filter line.gainable :: later
    | .setSubtypes f ts =>
      if line.hasFamily f then (ts.filter fun t => t.family? == some f && line.gainable t) :: later else later
    | .setAllSubtypes f => if line.hasFamily f then f.members :: later else later
    | _ => later

/-- CR 205.1b. "Becomes an artifact creature" retains prior types. Specified
creature types replace only that family. -/
def TypeLineChange.artifactCreature (creatureTypes : List Subtype := []) : List TypeLineChange :=
  [.addTypes [.artifact,.creature]] ++
    (if creatureTypes.isEmpty then [] else [.setSubtypes .creature creatureTypes])

def Face.changeTypeLine (f : Face α) (change : TypeLineChange) : Face α :=
  let next := f.withTypeLine (change.apply f.typeLine)
  let setsBasicLandType := match change with
    | .setSubtypes .land ts => ts.any (·.basicMana.isSome)
    | .setAllSubtypes .land => true
    | _ => false
  if setsBasicLandType && f.types.contains .land then {next with abilities := []} else next

/-- CR 205.4e. Check the spell as announced and the controller's current
battlefield. A qualifying legendary permanent can have other types too. -/
def Board.allowsLegendarySpell (b : Board α) (p : Player) (f : Face α) : Bool :=
  !f.supertypes.contains .legendary || !(f.types.any [CardType.instant,.sorcery].contains) ||
    b.any fun o => o.zone == .battlefield && o.values.controller == some p &&
      o.values.face.supertypes.contains .legendary &&
      o.values.face.types.any [CardType.creature,.planeswalker].contains

def Object.isSnowPermanent (o : Object α) : Bool :=
  o.zone == .battlefield && o.values.face.supertypes.contains .snow

theorem TypeLineChange.supertypes_independent (l : TypeLine) (ts : List CardType) :
    ((TypeLineChange.setTypes ts).apply l).supertypes = l.supertypes := rfl

theorem TypeLineChange.removeSubtype_types (l : TypeLine) (ts : List Subtype) :
    ((TypeLineChange.removeSubtypes ts).apply l).types = l.types := rfl

theorem SubtypeFamily.choose_iff (f : SubtypeFamily) (s : String) (t : Subtype) :
    f.choose? s = some t ↔ Subtype.canonicalSpelling s ∈ f.names ∧ .classified f (Subtype.canonicalSpelling s) = t := by
  by_cases h : Subtype.canonicalSpelling s ∈ f.names <;> simp [SubtypeFamily.choose?, h]

end Qedh
