import Qedh.Model
import Qedh.Rules.CR213PrintingInfo

namespace Qedh

inductive CardPart
  | name | manaCost | illustration | colorIndicator | typeLine | expansionSymbol | textBox
  | powerToughness | loyalty | defense | handModifier | lifeModifier | illustrationCredit | legalText | collectorNumber
  | rarityMark | promotion | printingVersion | setAndLanguage
  deriving DecidableEq, Repr

inductive Characteristic
  | name | manaCost | color | colorIndicator | cardType | subtype | supertype | rulesText | abilities
  | power | toughness | loyalty | defense | handModifier | lifeModifier
  deriving DecidableEq, Repr

/-- CR 200.2 and 109.3. A box can contain both rules text and other printing.
Color itself can come from several sources and is distinct from a color indicator. -/
def CardPart.characteristics : CardPart → List Characteristic
  | .name => [.name] | .manaCost => [.manaCost] | .colorIndicator => [.colorIndicator]
  | .typeLine => [.supertype,.cardType,.subtype] | .textBox => [.rulesText,.abilities]
  | .powerToughness => [.power,.toughness] | .loyalty => [.loyalty] | .defense => [.defense]
  | .lifeModifier => [.lifeModifier] | .handModifier => [.handModifier]
  | .illustration | .expansionSymbol | .illustrationCredit | .legalText | .collectorNumber
  | .rarityMark | .promotion | .printingVersion | .setAndLanguage => []

inductive PrintLocation | upperLeft | secondaryTitle | lowerLeft | lowerRight | upperRight | leftOfIllustration | upperHalf | belowIllustration | belowRightOfIllustration | lowerHalf | leftOfTypeLineBelowArt | belowTextBox | bottom | bottomRight | other
  deriving DecidableEq, Repr

/-- Entries are occurrences in reading order, including repeated parts. -/
structure PrintedField where
  part : CardPart
  text : String
  location : PrintLocation := .other
  deriving DecidableEq, Repr

def FooterInscription.field : FooterInscription → PrintedField
  | .collector c => ⟨.collectorNumber,c.text,.belowTextBox⟩
  | .rarity r => ⟨.rarityMark,String.singleton r.letter,.belowTextBox⟩
  | .promotion label => ⟨.promotion,label,.belowTextBox⟩
  | .version id => ⟨.printingVersion,id.setCode ++ " " ++ id.collectorNumber,.lowerLeft⟩
  | .codes c => ⟨.setAndLanguage,c.text,.belowTextBox⟩
  | .artist mark name => ⟨.illustrationCredit,(match mark with
      | .paintbrush => "🖌 " | .abbreviation => "Illus. ") ++ name,.belowTextBox⟩
  | .legal position tm rights => ⟨.legalText,String.intercalate " " ([tm,rights].filter (!·.isEmpty)),
      match position with | .bottom => .bottom | .bottomRight => .bottomRight⟩

theorem FooterInscription.no_characteristic (entry : FooterInscription) :
    entry.field.part.characteristics = [] := by cases entry <;> rfl

/-- The physical face refers to its authoritative English characteristics.
The optional indicator identifies the original printing under CR 201.3c. -/
structure CardPrinting (α : Type) where
  oracle : Face α
  fields : List PrintedField
  interchangeableWith : Option PrintingId := none
  expansion : Option SetPrinting := none
  footer : PrintingFooter := {}
  deriving DecidableEq, Repr

def CardPrinting.printedFields (p : CardPrinting α) : List PrintedField :=
  p.fields ++ ((p.footer.inscriptions p.interchangeableWith).map FooterInscription.field)

def CardPrinting.textAt (print : CardPrinting α) (part : CardPart) (location : PrintLocation) :=
  (print.printedFields.filter fun f => f.part == part && f.location == location).map PrintedField.text

/-- CR 205.1. The printed line below the art can differ from the English Oracle line. -/
def CardPrinting.printedTypeLines (p : CardPrinting α) := p.textAt .typeLine .belowIllustration

/-- CR 202.1. The Future Sight alternative frame puts the cost beside the art. -/
def CardPrinting.manaCostFields (p : CardPrinting α) : List PrintedField :=
  p.fields.filter fun f => f.part == .manaCost &&
    (f.location == .upperRight || f.location == .leftOfIllustration)

/-- CR 203.1. Physical decoration supplies no characteristics to the game object. -/
def CardPrinting.card (p : CardPrinting α) (owner : Player) (place : Place) : Card α :=
  {printed := p.oracle, owner, place}

theorem CardPrinting.change_footer_card (p : CardPrinting α) (footer : PrintingFooter) (version : Option PrintingId)
    (who : Player) (z : Place) : ({p with footer, interchangeableWith := version}).card who z = p.card who z := rfl

theorem CardPrinting.same_oracle_card (a b : CardPrinting α) (h : a.oracle = b.oracle) (p : Player) (z : Place) :
    a.card p z = b.card p z := by simp [card, h]

/-- CR 204.1. A circular indicator beside the type line carries these colors. -/
structure PrintedIndicator where
  colors : List Color
  deriving DecidableEq, Repr

def PrintedIndicator.location (_ : PrintedIndicator) := PrintLocation.leftOfTypeLineBelowArt

def Face.printedIndicator? (f : Face α) : Option PrintedIndicator :=
  if f.colorIndicator.isEmpty then none else some ⟨Color.normalize f.colorIndicator⟩

/-- A promotional face can show an alternate title above the localized Oracle
title in its secondary bar. Both are printing data (CR 201.1 and 201.6). -/
def CardPrinting.printedTitle? (print : CardPrinting α) : Option String :=
  (print.textAt .name .secondaryTitle).head? <|> (print.textAt .name .upperLeft).head?

def CardPrinting.interchangeableIndicator? (print : CardPrinting α) : Option (PrintLocation × PrintingId) :=
  print.interchangeableWith.map fun id => (.lowerLeft,id)

/-- CR 200.3. A token or copy has the applicable parts from its characteristics;
the physical fields of an original card never supply decoration to that object. -/
def Face.characteristicParts (f : Face α) : List CardPart :=
  let present : List (CardPart × Bool) := [
    (.name,!f.rulesNames.isEmpty), (.manaCost,f.cost.isSome), (.colorIndicator,!f.colorIndicator.isEmpty),
    (.typeLine,!f.types.isEmpty || !f.supertypes.isEmpty || !f.subtypes.isEmpty),
    (.textBox,!f.abilities.isEmpty), (.powerToughness,f.stats.isSome || !f.starred.isEmpty),
    (.loyalty,f.types.contains .planeswalker),
    (.defense,f.types.contains .battle),
    (.handModifier,f.handModifier.isSome), (.lifeModifier,f.lifeModifier.isSome)]
  (present.filter Prod.snd).map Prod.fst

def CardPrinting.expansionSymbol? (p : CardPrinting α) := p.expansion.bind SetPrinting.symbol?

def CardPrinting.parts (p : CardPrinting α) : List CardPart :=
  let parts := p.printedFields.map PrintedField.part
  if p.expansionSymbol?.isSome && !parts.contains .expansionSymbol then parts ++ [.expansionSymbol] else parts

def Object.cardParts (o : Object α) (printing : CardPrinting α) : List CardPart :=
  if o.card.kind == .card then printing.parts else o.values.face.characteristicParts

theorem noncard_parts_independent (o : Object α) (a b : CardPrinting α) (h : o.card.kind ≠ .card) :
    o.cardParts a = o.cardParts b := by simp [Object.cardParts, h]

theorem noncard_part_is_characteristic (o : Object α) (p : CardPrinting α) (h : o.card.kind ≠ .card)
    {part : CardPart} (mem : part ∈ o.cardParts p) : part.characteristics ≠ [] := by
  simp only [Object.cardParts, beq_iff_eq, if_neg h, Face.characteristicParts, List.mem_map,
    List.mem_filter] at mem
  obtain ⟨x,⟨inList,_⟩,rfl⟩ := mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
  rcases inList with h | h | h | h | h | h | h | h | h | h <;> subst x <;> simp [CardPart.characteristics]

end Qedh
