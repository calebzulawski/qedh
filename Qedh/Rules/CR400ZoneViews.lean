import Qedh.Rules.CR400Zones
import Qedh.Rules.CR109Objects

namespace Qedh

/-- The ordinary inspection of physical cards in a player-owned zone. A
hidden card contributes to its count without disclosing an identity or face.
An effect granting a look, search or reveal supplies its own permission. -/
inductive CardInspection (α : Type)
  | count (cards : Nat)
  | faces (cards : List (Ref × Face α))
  deriving DecidableEq, Repr

def CardInspection.size : CardInspection α → Nat
  | .count n => n
  | .faces cards => cards.length

/-- CR 401.3, 402.3, 404.2. Use the zone's top-first order as the canonical
presentation. Transient copies and tokens do not count as physical cards. -/
def Board.inspectCards (b : Board α) (viewer : Player) (zone : PrivateZone) (owner : Player) :
    CardInspection α :=
  let cards := (b.inZone (zone.ofPlayer owner)).filter (·.card.kind == .card)
  match zone with
  | .library => .count cards.length
  | .hand => if viewer == owner then .faces (cards.map fun o => (o.ref, o.values.face)) else .count cards.length
  | .graveyard => .faces (cards.map fun o => (o.ref, o.values.face))

/-- An owner may freely arrange their hand. In a graveyard an observer must
preserve the existing order. These are permitted views of the same state. -/
def Board.allowsInspection [DecidableEq α] (b : Board α) (viewer : Player) (zone : PrivateZone)
    (owner : Player) (proposed : CardInspection α) : Bool :=
  match zone, b.inspectCards viewer zone owner, proposed with
  | _, view, .count n => n == view.size
  | .hand, .faces expected, .faces shown => decide (shown.Perm expected)
  | _, expected, .faces shown => .faces shown == expected

/-- No proposed observation of an opponent's hand can disclose any face. -/
theorem Board.opponent_hand_iff [DecidableEq α] (b : Board α) (viewer owner : Player)
    (other : viewer ≠ owner) (proposed : CardInspection α) :
    b.allowsInspection viewer .hand owner proposed = true ↔ proposed = .count (b.handCards owner).length := by
  cases proposed <;> simp [allowsInspection, inspectCards, other, handCards, PrivateZone.ofPlayer, CardInspection.size]

theorem Board.own_hand_iff [DecidableEq α] (b : Board α) (p : Player) (proposed : List (Ref × Face α)) :
    b.allowsInspection p .hand p (.faces proposed) = true ↔
      proposed.Perm ((b.handCards p).map fun o => (o.ref, o.values.face)) := by
  simp [allowsInspection, inspectCards, handCards, PrivateZone.ofPlayer]

theorem Board.graveyard_inspection_iff [DecidableEq α] (b : Board α) (viewer owner : Player)
    (shown : List (Ref × Face α)) :
    b.allowsInspection viewer .graveyard owner (.faces shown) = true ↔
      .faces shown = b.inspectCards owner .graveyard owner := by
  simp [allowsInspection, inspectCards]

theorem Board.count_inspection_iff [DecidableEq α] (b : Board α) (viewer owner : Player) (zone : PrivateZone) (n : Nat) :
    b.allowsInspection viewer zone owner (.count n) = true ↔
      n = ((b.inZone (zone.ofPlayer owner)).filter (·.card.kind == .card)).length := by
  cases zone <;> by_cases h : viewer = owner <;>
    simp [allowsInspection, inspectCards, CardInspection.size, h]

/-- The graveyard and library orders use the same physical positions. -/
theorem Board.zone_position_order (b : Board α) (z : Zone) :
    (b.inZone z).Pairwise (fun a c => a.card.position ≤ c.card.position) :=
  orderedBy_positions (fun o : Object α => o.card.position) _

/-- CR 403.3. Zone membership alone decides which objects are permanents,
even for tokens or objects whose derived type line has become empty. -/
theorem Board.mem_inZone_iff (b : Board α) (z : Zone) (o : Object α) :
    o ∈ b.inZone z ↔ o ∈ b ∧ o.zone = z := by
  unfold inZone
  rw [(orderedBy_perm _ _).mem_iff]
  simp

/-- CR 403.2. An unqualified permanent description scopes every property
in it to the battlefield, regardless of that property's own matches. -/
theorem ObjectDescription.permanent_matches (properties : ObjectFilter) (b : Board α) (o : Object α) :
    (ObjectDescription.permanent.select properties).matches b o = true ↔
      o.zone = .battlefield ∧ properties.matches b o = true := by
  simp [ObjectDescription.select, ObjectFilter.matches]

theorem Board.permanent_iff (b : Board α) (o : Object α) :
    o ∈ b.inZone .battlefield ↔ o ∈ b ∧
      ((ObjectDescription.permanent.select .any).matches b o = true) := by
  simp [mem_inZone_iff, ObjectDescription.select, ObjectFilter.matches]

end Qedh
