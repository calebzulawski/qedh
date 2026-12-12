import Qedh.Types

namespace Qedh

def Color.all : List Color := [.white, .blue, .black, .red, .green]

def ColorChoice.colors : List ColorChoice := Color.all.map .color

/-- Store distinct colors in WUBRG order. This also canonicalizes repeated symbols. -/
def Color.normalize (xs : List Color) := Color.all.filter xs.contains

inductive ColorClass | colorless | monocolored | multicolored
  deriving DecidableEq, Repr

def Color.classify (xs : List Color) : ColorClass :=
  match Color.normalize xs with
  | [] => .colorless
  | [_] => .monocolored
  | _ => .multicolored

/-- CR 105.5. Each unordered pair appears once. -/
def Color.pairs : List (Color × Color) :=
  Color.all.flatMap fun a => (Color.all.filter (fun b => a.ctorIdx < b.ctorIdx)).map (a, ·)

theorem Color.ten_pairs : Color.pairs.length = 10 ∧ Color.pairs.Nodup := by decide

theorem Color.mem_normalize (c : Color) (xs : List Color) : c ∈ normalize xs ↔ c ∈ xs := by
  have h : c ∈ Color.all := by cases c <;> decide
  simp [normalize, h]

def Cost.colors (cost : Cost) : List Color :=
  Color.normalize (cost.exact.filterMap fun | .colored c => some c | .colorless => none)

end Qedh
