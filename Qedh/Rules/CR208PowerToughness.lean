import Qedh.Rules.CR200CardParts
import Qedh.Rules.CR604StaticAbilities

namespace Qedh

def Stats.set (s : Stats) (axis : StatAxis) (n : Int) : Stats :=
  match axis with | .power => {s with power := n} | .toughness => {s with toughness := n}

def Stats.swapped (s : Stats) : Stats := ⟨s.toughness,s.power⟩

/-- CR 208.2a, 604.3. An outside card has an owner but no zone or
object generation. Counting in-game objects never inserts that card into a zone. -/
structure CharacteristicContext (α : Type) where
  owner : Player
  object : Option (Object α) := none
  deriving DecidableEq, Repr

def Object.characteristicContext (o : Object α) : CharacteristicContext α := ⟨o.card.owner,some o⟩

def CharacteristicPlayer.resolve (source : CharacteristicContext α) : CharacteristicPlayer → Option Player
  | .owner => some source.owner
  | .controller => some ((source.object.bind (·.values.controller)).getD source.owner)
  | .chosen => source.object.bind (·.card.chosenPlayer)

def CharacteristicDomain.includes (source : CharacteristicContext α) (o : Object α) : CharacteristicDomain → Bool
  | .all => true
  | .controlledBy who => (who.resolve source).any fun p => o.values.controller == some p
  | .ownedBy who => (who.resolve source).any (· == o.card.owner)

/-- Read the board at the applicable layer. A missing chosen player contributes no matching objects. -/
def CharacteristicExpr.eval (board : Board α) (source : CharacteristicContext α) : CharacteristicExpr → Int
  | .constant n => n
  | .add a b => a.eval board source + b.eval board source
  | .multiply a b => a.eval board source * b.eval board source
  | .count zone domain condition measure =>
    let selected := board.filter fun o =>
      o.zone.kind == zone && domain.includes source o && condition.matches board o
    match measure with
    | .objects => selected.length
    | .distinctCardTypes => (selected.flatMap (·.values.face.types)).eraseDups.length

def StatDefinition.evaluate (d : StatDefinition) (board : Board α) (source : CharacteristicContext α) (prior : Stats) : Stats :=
  ⟨(d.power.map (·.eval board source)).getD prior.power,
   (d.toughness.map (·.eval board source)).getD prior.toughness⟩

theorem CharacteristicExpr.unknown_chosen (b : Board α) (o : Object α) (h : o.card.chosenPlayer = none)
    (zone : ZoneKind) (filter : ObjectFilter) :
    (CharacteristicExpr.count zone (.controlledBy .chosen) filter).eval b o.characteristicContext = 0 := by
  simp [CharacteristicExpr.eval,CharacteristicDomain.includes,CharacteristicPlayer.resolve,Object.characteristicContext,h]

def Face.hasEntryForm (f : Face α) : Bool :=
  f.abilities.any fun | .chooseEntryForm .. => true | _ => false

/-- CR 208.2b. A copied as-entry value can be present on the copiable face.
Start layer seven at zero off the battlefield before subsequent P/T effects. -/
def Object.startingPT (o : Object α) : Object α :=
  if o.zone != .battlefield && o.values.face.hasEntryForm && o.powerToughness.isSome then
    {o with values.face.stats := some ⟨0,0⟩}
  else o

theorem Object.startingPT_ref (o : Object α) : o.startingPT.ref = o.ref := by
  unfold startingPT
  split <;> rfl

def Face.outsideGameStats? (f : Face α) (owner : Player) (board : Board α) : Option Stats := do
  let initial ← if f.types.contains .creature || !f.starred.isEmpty then some (f.stats.getD ⟨0,0⟩) else f.stats
  let initial := if f.hasEntryForm then ⟨0,0⟩ else initial
  return f.abilities.foldl (fun pt a => match a.definitionAt .outsideGame with
    | some (.stats d,_) => d.evaluate board ⟨owner,none⟩ pt
    | _ => pt) initial

def CardPrinting.printedPTFields (p : CardPrinting α) := p.textAt .powerToughness .lowerRight

/-- Render the printed P/T box independently of later effects. -/
def Face.printedStat? (f : Face α) (axis : StatAxis) : Option String := do
  guard (f.stats.isSome || !f.starred.isEmpty)
  let value := (f.stats.getD ⟨0,0⟩).get axis
  if !f.starred.contains axis then return toString value
  return if value == 0 then "*" else if value > 0 then toString value ++ "+*" else "*−" ++ toString (-value)

def Face.printedPTBox? (f : Face α) : Option String := do
  return (← f.printedStat? .power) ++ "/" ++ (← f.printedStat? .toughness)

theorem Object.noncreature_permanent_pt (o : Object α) (zone : o.zone = .battlefield)
    (types : CardType.creature ∉ o.values.face.types) :
    o.powerToughness = none := by simp [Object.powerToughness,zone,types]

theorem Stats.swapped_twice (pt : Stats) : pt.swapped.swapped = pt := rfl

theorem Object.undefined_creature_stats (o : Object α) (h : CardType.creature ∈ o.values.face.types)
    (missing : o.values.face.stats = none) : o.creatureStats = some ⟨0,0⟩ := by
  simp [Object.creatureStats,h,missing]

end Qedh
