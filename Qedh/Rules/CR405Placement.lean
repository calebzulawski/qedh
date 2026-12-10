import Qedh.Rules.CR102Players

namespace Qedh.StackPlacement

/-- CR 405.3. One controller chooses the order of all their occurrences,
bottom first. Each occurrence has a distinct identity, even for copies. -/
def validOrder [DecidableEq ι] (pending chosen : List ι) : Bool :=
  decide (chosen.Perm pending ∧ pending.Nodup)

@[simp] theorem validOrder_iff [DecidableEq ι] (pending chosen : List ι) :
    validOrder pending chosen = true ↔ chosen.Perm pending ∧ pending.Nodup :=
  decide_eq_true_iff

/-- CR 405.3. Both players' choices determine the successive placements of
a simultaneous group. The first player in turn order puts their objects on
first. Callers can use stack IDs for a mixture of spells and abilities. -/
def simultaneous? [DecidableEq ι] (active : Player) (pending : List (Player × ι))
    (chosen : PerPlayer (List ι)) : Option (List ι) := do
  let owned := fun p => (pending.filter (·.1 == p)).map Prod.snd
  guard ((pending.map Prod.snd).Nodup)
  guard (validOrder (owned active) (chosen active))
  guard (validOrder (owned active.opponent) (chosen active.opponent))
  return (duelSeating.apnap active).flatMap (fun p => chosen p)

theorem simultaneous_iff [DecidableEq ι] (active : Player) (pending : List (Player × ι))
    (chosen : PerPlayer (List ι)) (order : List ι) :
    simultaneous? active pending chosen = some order ↔
      (pending.map Prod.snd).Nodup ∧ (∀ p, let owned := (pending.filter (·.1 == p)).map Prod.snd
            (chosen p).Perm owned ∧ owned.Nodup) ∧ order = chosen active ++ chosen active.opponent := by
  have both (P : Player → Prop) : (∀ p, P p) ↔ P active ∧ P active.opponent := by
    cases active <;> constructor
    all_goals first | exact fun h => ⟨h _, h _⟩ | rintro ⟨a,b⟩ p; cases p <;> assumption
  rw [both]
  simp only [simultaneous?, duel_order, List.flatMap_cons, List.flatMap_nil, List.append_nil, guard, validOrder, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [failure, eq_comm]

end Qedh.StackPlacement
