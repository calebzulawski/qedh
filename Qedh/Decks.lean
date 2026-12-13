import Qedh.Cards
import Qedh.Rules.CR103Start

namespace Qedh.Decks
open Cards

def creature (name : String) (color : Color) (generic symbols : Nat)
    (power toughness : Int) (subtypes : List String) (keywords : List Keyword := []) : Face Text where
  name
  types := [.creature]
  colors := [color]
  cost := some { generic, exact := List.replicate symbols (.colored color) }
  stats := some ⟨power, toughness⟩
  subtypes := subtypes.map (.classified .creature ·)
  abilities := keywords.map Ability.keyword

abbrev plains := Oracle.Builtin.cardPlains

def greenSpells : List (Face Text) := [
  grizzlyBears, giantGrowth,
  Oracle.Builtin.cardRuneclawBear, Oracle.Builtin.cardKalonianTusker,
  Oracle.Builtin.cardCentaurCourser, Oracle.Builtin.cardGiantSpider,
  Oracle.Builtin.cardAlpineGrizzly, Oracle.Builtin.cardCrawWurm]

def whiteSpells : List (Face Text) := [
  Oracle.Builtin.cardSavannahLions, Oracle.Builtin.cardSuntailHawk,
  Oracle.Builtin.cardEliteVanguard, Oracle.Builtin.cardGlorySeeker,
  Oracle.Builtin.cardSilvercoatLion, Oracle.Builtin.cardSteadfastGuard,
  Oracle.Builtin.cardArmoredWarhorse, Oracle.Builtin.cardSiegeMastodon]

def deck (land : Face Text) (spells : List (Face Text)) :=
  List.replicate 28 land ++ spells.flatMap (List.replicate 4)

def green := deck forest greenSpells
def white := deck plains whiteSpells

theorem deck_sizes : green.length = 60 ∧ white.length = 60 := by decide
theorem decks_constructed : Constructed green ∧ Constructed white := by decide

end Qedh.Decks
