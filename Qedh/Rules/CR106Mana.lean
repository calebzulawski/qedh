import Qedh.World

namespace Qedh

def ManaComponent.output : ManaComponent → List Mana
  | .unit m => [m]
  | .generic n => List.replicate n .colorless

/-- CR 106.5, 106.8–11. Each inner list is one possible addition to a pool.
An undefined type contributes zero units. These are production rules. -/
def manaOutputs (symbol : Option ManaSymbol) (x := 0) : List (List Mana) :=
  match symbol with
  | none => [[]]
  | some (.single part) => [part.output]
  | some (.hybrid l r) => [l.output, r.output].eraseDups
  | some (.phyrexian c) => [[.colored c]]
  | some (.hybridPhyrexian a b) => [[.colored a], [.colored b]].eraseDups
  | some .snow => [[.colorless]]
  | some .variable => [List.replicate x .colorless]


/-- A derivation chooses zero or one output per independent tap ability source.
Each inner list describes the alternative outputs of ONE permanent. -/
inductive CanFund (cost : Cost) : List Mana → List (List Mana) → Prop where
  | pool {p} : Payable p cost → CanFund cost p []
  | skip {p choices rest} : CanFund cost p rest → CanFund cost p (choices :: rest)
  | tap {p choices rest} (m) : m ∈ choices → CanFund cost (m :: p) rest →
      CanFund cost p (choices :: rest)

@[simp] theorem CanFund.no_sources : CanFund cost p [] ↔ Payable p cost :=
  ⟨fun | .pool h => h, CanFund.pool⟩

theorem CanFund.mono {cost p sources} (h : CanFund cost p sources) {q} (more : p.Sublist q) :
    CanFund cost q sources := by
  induction h generalizing q with
  | pool paid =>
    exact .pool ⟨Nat.le_trans paid.1 more.length_le,
      fun m hm => Nat.le_trans (paid.2 m hm) (more.count_le m)⟩
  | skip _ ih => exact .skip (ih more)
  | tap m hm _ ih => exact .tap m hm (ih (more.cons₂ m))

/-- Independent sources with an available output only need branches for their
possible colors. A spare unit cannot invalidate a payment. In particular,
a row of basic Forests takes a single branch. -/
def canFund (cost : Cost) (pool : List Mana) : List (List Mana) → Bool
  | [] => decide (Payable pool cost)
  | [] :: rest => canFund cost pool rest
  | (m :: ms) :: rest => (m :: ms).any fun k => canFund cost (k :: pool) rest

theorem canFund_iff (cost : Cost) (pool : List Mana) (sources : List (List Mana)) :
    canFund cost pool sources = true ↔ CanFund cost pool sources := by
  induction sources generalizing pool with
  | nil =>
    simp only [canFund, decide_eq_true_eq]
    exact CanFund.no_sources.symm
  | cons choices rest ih =>
    cases choices with
    | nil =>
      rw [canFund, ih]
      constructor
      · exact CanFund.skip
      · intro h
        cases h with
        | skip h => exact h
        | tap _ hm _ => contradiction
    | cons m ms =>
      simp only [canFund, List.any_eq_true, ih]
      constructor
      · rintro ⟨k, member, h⟩
        exact .tap k member h
      · intro h
        cases h with
        | skip h => exact ⟨m, List.mem_cons_self, h.mono ((List.Sublist.refl _).cons m)⟩
        | tap k member h => exact ⟨k, member, h⟩

instance (c : Cost) (p : List Mana) (ss : List (List Mana)) : Decidable (CanFund c p ss) :=
  decidable_of_iff _ (canFund_iff c p ss)

end Qedh
