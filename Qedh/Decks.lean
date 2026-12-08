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

def plains : Face Text := { forest with name := "Plains", subtypes := [.plains] }

def greenSpells : List (Face Text) := [
  grizzlyBears, giantGrowth,
  creature "Runeclaw Bear" .green 1 1 2 2 ["Bear"],
  creature "Kalonian Tusker" .green 0 2 3 3 ["Beast"],
  creature "Centaur Courser" .green 2 1 3 3 ["Centaur", "Warrior"],
  creature "Giant Spider" .green 3 1 2 4 ["Spider"] [.reach],
  creature "Alpine Grizzly" .green 2 1 4 2 ["Bear"],
  creature "Craw Wurm" .green 4 2 6 4 ["Wurm"]]

def whiteSpells : List (Face Text) := [
  creature "Savannah Lions" .white 0 1 2 1 ["Cat"],
  creature "Suntail Hawk" .white 0 1 1 1 ["Bird"] [.flying],
  creature "Elite Vanguard" .white 0 1 2 1 ["Human", "Soldier"],
  creature "Glory Seeker" .white 1 1 2 2 ["Human", "Soldier"],
  creature "Silvercoat Lion" .white 1 1 2 2 ["Cat"],
  creature "Steadfast Guard" .white 0 2 2 2 ["Human", "Rebel"] [.vigilance],
  creature "Armored Warhorse" .white 0 2 2 3 ["Horse"],
  creature "Siege Mastodon" .white 4 1 3 5 ["Elephant"]]

def deck (land : Face Text) (spells : List (Face Text)) :=
  List.replicate 28 land ++ spells.flatMap (List.replicate 4)

def green := deck forest greenSpells
def white := deck plains whiteSpells

theorem deck_sizes : green.length = 60 ∧ white.length = 60 := by decide
theorem decks_constructed : Constructed green ∧ Constructed white := by decide

end Qedh.Decks
