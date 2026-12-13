import Qedh.Model
import Qedh.List

namespace Qedh

/-- CR 700.8. These four creature types supply the slots of a party. -/
def partyRoles : List Subtype :=
  ["Cleric", "Rogue", "Warrior", "Wizard"].map (Subtype.classified .creature)

namespace Party

/-- CR 700.8b. Each entry describes one creature. Taking it fills one
remaining role that the creature can fill. Skipping it leaves the roles intact. -/
inductive Fills : List Subtype → List (List Subtype) → List Subtype → Prop
  | empty (roles) : Fills roles [] roles
  | skip : Fills roles creatures left → Fills roles (types :: creatures) left
  | take : Fills roles creatures left → role ∈ left → role ∈ types →
      Fills roles (types :: creatures) (left.erase role)

/-- Keep just the distinct lists of unfilled roles. With the four party
roles there are at most sixteen different lists, independent of board size. -/
def remainders (roles : List Subtype) : List (List Subtype) → List (List Subtype)
  | [] => [roles]
  | types :: creatures =>
    let rest := remainders roles creatures
    (rest ++ rest.flatMap fun left => (left.filter types.contains).map left.erase).eraseDups

theorem mem_remainders_iff (roles : List Subtype) (creatures : List (List Subtype)) (left : List Subtype) :
    left ∈ remainders roles creatures ↔ Fills roles creatures left := by
  induction creatures generalizing left with
  | nil =>
    constructor
    · intro h
      have : left = roles := by simpa [remainders] using h
      subst left
      exact .empty roles
    · intro h
      cases h
      simp [remainders]
  | cons types creatures ih =>
    simp only [remainders, mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.contains_iff_mem, ih]
    constructor
    · rintro (skip | ⟨other, filled, role, ⟨unused, fits⟩, rfl⟩)
      · exact .skip skip
      · exact .take filled unused fits
    · intro filled
      cases filled with
      | skip prior => exact Or.inl prior
      | take prior unused fits => exact Or.inr ⟨_, prior, _, ⟨unused, fits⟩, rfl⟩

def size (roles : List Subtype) (creatures : List (List Subtype)) : Nat :=
  roles.length - (((remainders roles creatures).map List.length).min?).getD roles.length

/-- The computed size is attained by some assignment and is at least as
large as the number of roles filled by every legal assignment. -/
theorem size_spec (roles : List Subtype) (creatures : List (List Subtype)) :
    (∃ left, Fills roles creatures left ∧ size roles creatures = roles.length - left.length) ∧
    (∀ left, Fills roles creatures left → roles.length - left.length ≤ size roles creatures) := by
  have skipAll : Fills roles creatures roles := by
    induction creatures with
    | nil => exact .empty roles
    | cons _ _ prior => exact .skip prior
  have member := (mem_remainders_iff _ _ _).mpr skipAll
  let lengths := (remainders roles creatures).map List.length
  have nonempty : lengths.min?.isSome := List.isSome_min?_of_mem (List.mem_map_of_mem member)
  obtain ⟨least, minimum⟩ := Option.isSome_iff_exists.mp nonempty
  obtain ⟨left, valid, length⟩ := List.mem_map.mp (List.min?_mem minimum)
  have count : size roles creatures = roles.length - least := by
    change roles.length - lengths.min?.getD roles.length = roles.length - least
    simp only [minimum, Option.getD_some]
  refine ⟨⟨left, (mem_remainders_iff _ _ _).mp valid, by rw [count, length]⟩, ?_⟩
  intro other fills
  rw [count]
  apply Nat.sub_le_sub_left
  exact (List.min?_eq_some_iff.mp minimum).2 _ (List.mem_map_of_mem ((mem_remainders_iff _ _ _).mpr fills))

end Party

/-- CR 700.8–8b. Read the player’s current creatures, then maximize the
number of filled roles without asking for an assignment. -/
def Board.partySize (board : Board α) (player : Player) : Nat :=
  let creatures := board.filter fun object =>
    object.zone == .battlefield && object.values.controller == some player &&
      object.values.face.types.contains .creature
  Party.size partyRoles (creatures.map (·.values.face.subtypes))

theorem Board.partySize_le_four (board : Board α) (player : Player) : board.partySize player ≤ 4 :=
  Nat.sub_le ..

/-- CR 700.8c. A full party fills all four roles. -/
def Board.hasFullParty (board : Board α) (player : Player) : Bool :=
  board.partySize player == 4

theorem Board.hasFullParty_iff (board : Board α) (player : Player) :
    board.hasFullParty player = true ↔ board.partySize player = 4 := by
  simp [hasFullParty]

end Qedh
