import Qedh.Rules.CR206Expansion

namespace Qedh

/-- CR 207.2–4. All constructors represent material on the printed card.
Only an ability in the rules text contributes an ability to the Oracle face. -/
inductive TextAnnotation
  | reminder (body : String) (ownLine : Bool := false)
  | flavorText (body : String)
  | abilityWord (word : String)
  | flavorWord (words : String)
  | backgroundIcon (image : String)
  | chaosIcon
  deriving DecidableEq, Repr

inductive TextPosition | besideAbility | separateLine | belowRules | beforeAbility | background
  deriving DecidableEq, Repr

def TextAnnotation.position : TextAnnotation → TextPosition
  | .reminder _ false => .besideAbility | .reminder _ true => .separateLine
  | .flavorText _ => .belowRules | .backgroundIcon _ => .background
  | .abilityWord _ | .flavorWord _ | .chaosIcon => .beforeAbility

def TextAnnotation.italic : TextAnnotation → Bool
  | .backgroundIcon _ | .chaosIcon => false | _ => true

def TextAnnotation.text? : TextAnnotation → Option String
  | .reminder body _ => some ("(" ++ body ++ ")")
  | .flavorText s | .abilityWord s | .flavorWord s => some s
  | .backgroundIcon _ | .chaosIcon => none

/-- The pinned ability-word inventory is closed. Flavor words can be authored freely. -/
def TextAnnotation.abilityWord? (s : String) : Option TextAnnotation :=
  let key := EnglishName.canonicalSpelling s
  if PrintingVocabulary.abilityWords.contains key then some (.abilityWord key) else none

inductive TextBoxPart (α : Type)
  | rules (ability : Ability α) (manaSymbols : List ManaSymbol := [])
  | annotation (mark : TextAnnotation)
  deriving DecidableEq, Repr

def TextBoxPart.ability? : TextBoxPart α → Option (Ability α)
  | .rules a _ => some a | .annotation _ => none

/-- CR 207.4. The icon precedes a distinct triggered ability. -/
def TextBoxPart.chaosAbility (body : AbilityBody) : List (TextBoxPart α) :=
  [.annotation .chaosIcon, .rules (.text (.triggered .chaosEnsues body))]

def TextBoxPart.symbols : TextBoxPart α → List ManaSymbol
  | .rules _ mana => mana | .annotation _ => []

/-- Author a semantic face from English Oracle material. A translated or
obsolete physical text box can be stored independently on its printing. -/
def Face.withTextBox (f : Face α) (parts : List (TextBoxPart α)) : Face α :=
  {f with abilities := parts.filterMap TextBoxPart.ability?, rulesManaSymbols := parts.flatMap TextBoxPart.symbols}

theorem Face.ignore_annotation (f : Face α) (before after : List (TextBoxPart α)) (note : TextAnnotation) :
    f.withTextBox (before ++ .annotation note :: after) = f.withTextBox (before ++ after) := by
  simp [withTextBox, TextBoxPart.ability?, TextBoxPart.symbols]

def CardPrinting.printedTextBoxes (p : CardPrinting α) := p.textAt .textBox .lowerHalf

def Face.colorsToCircle? (f : Face α) : Option Nat :=
  f.abilities.findSome? fun | .circleColors n => some n | _ => none

def Face.markingValid (f : Face α) (inMain : Bool) : Bool :=
  match f.colorsToCircle? with
  | none => f.circledColors.isEmpty
  | some n => (!inMain && f.circledColors.isEmpty) ||
      (f.circledColors == Color.normalize f.circledColors && f.circledColors.length == n)

/-- CR 207.5. Mark this physical copy while constructing the deck. Previously
circled symbols remain fixed. Input order does not change the printed result. -/
def Face.circleColors? (f : Face α) (colors : List Color) : Option (Face α) :=
  let canonical := Color.normalize colors
  if f.colorsToCircle? == some colors.length && canonical.length == colors.length &&
      (f.circledColors.isEmpty || f.circledColors == canonical) then
    some {f with circledColors := canonical}
  else none

theorem Face.circleColors_iff (f g : Face α) (cs : List Color) :
    f.circleColors? cs = some g ↔ f.colorsToCircle? = some cs.length ∧
      (Color.normalize cs).length = cs.length ∧
      (f.circledColors = [] ∨ f.circledColors = Color.normalize cs) ∧
      {f with circledColors := Color.normalize cs} = g := by
  unfold circleColors?
  dsimp only
  split <;> simp_all [Bool.or_eq_true] <;> grind

theorem Face.circledColors_distinct (f g : Face α) (cs : List Color)
    (h : f.circleColors? cs = some g) :
    g.circledColors.Nodup ∧ g.circledColors.length = cs.length := by
  obtain ⟨_, length, _, rfl⟩ := (Face.circleColors_iff ..).mp h
  have unique : Color.all.Nodup := by decide
  exact ⟨List.Pairwise.filter _ unique, length⟩

def Face.printedRulesMana (f : Face α) : List ManaSymbol :=
  f.rulesManaSymbols ++ f.circledColors.map (fun c => .single (.unit (.colored c)))

/-- CR 903.4. Identity of one supplied Oracle face, before in-game effects. -/
def Face.printedColorIdentity (f : Face α) :=
  Color.normalize (f.definedQualities.colors ++ f.baseColors ++ f.printedRulesMana.flatMap ManaSymbol.colors)

theorem Face.marking_preserves_card_color (f : Face α) (colors : List Color) :
    ({f with circledColors := colors}).baseColors = f.baseColors := rfl

end Qedh
